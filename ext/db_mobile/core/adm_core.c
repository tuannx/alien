/*
 * AlienDB Mobile Native C11 Core: Shell, thread-safe serve-loop DB thread,
 * section 8 memory/slot admission, section 9 trap drain, full bounded engine
 * create & open recovery protocols, and AlienTouch bridge hint validation.
 */
#if !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "adm_core.h"
#include "adm_apple_hooks.h"
#include "adm_leaf_s.h"

#if (defined(__GNUC__) || defined(__clang__)) && defined(__ELF__)
__asm__(".hidden adm_s_stk_get\n.hidden adm_s_pack32\n.hidden adm_s_copy_at\n"
        ".hidden adm_s_put_mv_int\n.hidden adm_s_put_mv_span\n.hidden adm_s_skip_cstr64_list\n"
        ".hidden adm_s_cstr_eq\n.hidden adm_s_fnv1a\n.hidden adm_s_rd_i64_into\n"
        ".hidden adm_s_rd_bool_into\n.hidden adm_s_rd_list_cnt\n.hidden adm_s_mv_skip_one\n"
        ".hidden adm_s_parse_open_select_seg\n.hidden adm_s_parse_open_select_logs\n"
        ".hidden adm_s_p32\n.hidden adm_s_p64");
#endif

#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#define ADM_ABI_ERR_VEC_STUB          (-15)

#ifndef ADM_NO_NATIVE_ENGINE
extern int32_t alien_lib_init(void);
extern int32_t alien_lib_thread_detach(void);
extern int32_t alien_lib_shutdown(void);
extern const char *alien_last_error(void);
extern int64_t adm_profile_level(void);
extern int64_t adm_serve_loop(void *ctx);
extern int64_t adm_open_r1(void);
extern int64_t adm_step_r1(int64_t h, void *req_ptr, int64_t req_len);
extern int64_t adm_read_r1(int64_t h, void *dst_ptr, int64_t cap);
extern int64_t adm_exec_into_r1(int64_t h, void *req_ptr, int64_t req_len, void *dst_ptr, int64_t cap);
extern int64_t adm_get_r1(int64_t h, int64_t tid, int64_t pk, void *dst_ptr, int64_t cap);
extern int64_t adm_range_r1(int64_t h, int64_t tid, int64_t lo, int64_t hi, int64_t lim, void *dst_ptr, int64_t cap);
extern int64_t adm_load_ext_r1(int64_t h, const void *name_ptr, int64_t name_len, int64_t slot_tok, void *dst_ptr, int64_t cap);
extern int64_t adm_ckpt_attach_ext_r1(int64_t h, const void *name_ptr, int64_t name_len, int64_t slot_tok, void *dst_ptr, int64_t cap);
extern int64_t adm_close_r1(int64_t h);
__attribute__((weak)) int64_t adm_vec_bind_incarnation_r1(int64_t h, int64_t inc_id) { (void)h; (void)inc_id; return ADM_ABI_ERR_VEC_STUB; }
__attribute__((weak)) int64_t adm_vec_reopen_ext_r1(int64_t h, const void *m, int64_t ml, int64_t t, void *d, int64_t c) { (void)h; (void)m; (void)ml; (void)t; (void)d; (void)c; return ADM_ABI_ERR_VEC_STUB; }
__attribute__((weak)) int64_t adm_vec_reopen_heap_r1(int64_t h, const void *m, int64_t ml, const void *r, int64_t rl, void *d, int64_t c) { (void)h; (void)m; (void)ml; (void)r; (void)rl; (void)d; (void)c; return ADM_ABI_ERR_VEC_STUB; }
__attribute__((weak)) int64_t adm_vec_rebuild_r1(int64_t h, int64_t sid, void *d, int64_t c) { (void)h; (void)sid; (void)d; (void)c; return ADM_ABI_ERR_VEC_STUB; }
__attribute__((weak)) int64_t adm_vec_drop_r1(int64_t h, int64_t sid, void *d, int64_t c) { (void)h; (void)sid; (void)d; (void)c; return ADM_ABI_ERR_VEC_STUB; }
__attribute__((weak)) int64_t adm_vec_export_r1(int64_t h, int64_t sid, void *d, int64_t c) { (void)h; (void)sid; (void)d; (void)c; return ADM_ABI_ERR_VEC_STUB; }
extern int32_t alien_ext_bytes_va_reserve(uint64_t byte_len, uint64_t *out_res_id);
extern int32_t alien_ext_bytes_va_release(uint64_t res_id);
extern int32_t alien_ext_bytes_va_quarantine_raw(uint64_t res_id, uint64_t foot_lo, uint64_t foot_hi);
extern int64_t alien_ext_bytes_register(const void *base, size_t len, uint64_t owner_tag, uint32_t unmap_mode, uint64_t res_id);
extern int32_t alien_ext_bytes_unpin(int64_t slot_tok);
extern int32_t alien_ext_bytes_revoke(int64_t slot_tok);
extern int32_t alien_ext_bytes_force_revoke_tag(uint64_t owner_tag, uint32_t flags);
#endif

#define ADM_EXT_BYTES_UNMAP_MUNMAP    1u
#define ADM_EXT_BYTES_REVOKE_QUAR     1u
#define ADM_EXT_BYTES_ERR_UNMAP_FAIL  (-13)
#define ADM_MAX_SEG_META              448u
#define ADM_LOAD_CHUNK_BYTES          (1024u * 1024u)
#define ADM_ADRS_CHUNK_CAP            65536u

#ifdef ADM_HAS_SEAL
extern int32_t adm_seal_alien_lib_init(void);
extern int32_t adm_seal_alien_lib_thread_detach(void);
extern int32_t adm_seal_alien_lib_shutdown(void);
extern const char *adm_seal_alien_last_error(void);
extern int64_t adm_seal_is_sealed_manifest(const void *ptr, int64_t n);
extern int64_t adm_seal_is_sealed_magic(const void *ptr, int64_t n);
extern int64_t adm_seal_keyring_open(const void *did, int64_t did_len, const void *ar, int64_t ar_len,
                                     int64_t gid, const void *sy, int64_t sy_len);
extern int64_t adm_seal_keyring_close(int64_t h);
extern int64_t adm_seal_manifest_seal(int64_t h, const void *req, int64_t req_len, void *dst, int64_t cap);
extern int64_t adm_seal_manifest_select_open(int64_t h, int64_t min_gen, const void *req, int64_t req_len,
                                             void *dst, int64_t cap);
extern int64_t adm_seal_segment_seal(int64_t h, int64_t seg_kind, const void *req, int64_t req_len,
                                     void *dst, int64_t cap);
extern int64_t adm_seal_segment_open(int64_t h, int64_t exp_kind, const void *req, int64_t req_len,
                                     void *dst, int64_t cap);
extern int64_t adm_seal_log_header_seal(int64_t h, int64_t seq, int64_t first_lsn, const void *salt,
                                        void *dst, int64_t cap);
extern int64_t adm_seal_log_header_open(int64_t h, const void *raw, int64_t raw_len, void *dst, int64_t cap);
extern int64_t adm_seal_log_frame_seal(int64_t h, const void *req, int64_t req_len, void *dst, int64_t cap);
extern int64_t adm_seal_log_frame_open(int64_t h, const void *req, int64_t req_len, void *dst, int64_t cap);
extern int64_t adm_seal_log_unseal(int64_t h, const void *req, int64_t req_len, void *dst, int64_t cap);
extern int64_t adm_seal_sync_seal(int64_t h, int64_t dir, const void *req, int64_t req_len,
                                  void *dst, int64_t cap);
extern int64_t adm_seal_sync_open(int64_t h, int64_t exp_dir, const void *env, int64_t env_len,
                                  void *dst, int64_t cap);
#endif

#define ADM_CMD_EXEC_READ             5
#define ADM_CMD_GET_PK                6
#define ADM_CMD_RANGE_PK              7
#define ADM_CMD_SEAL_CALL             20
#define ADM_CMD_EXT_CALL              21
#define ADM_CMD_VEC_BIND              22
#define ADM_CMD_VEC_REOPEN_HEAP       23
#define ADM_CMD_VEC_REBUILD           24
#define ADM_CMD_VEC_DROP              25
#define ADM_CMD_VEC_EXPORT            26

typedef int64_t (*AdmSealCallFn)(AdmShell *sh, void *arg);
#if defined(__x86_64__) || defined(__i386__)
#define ADM_R1_SPIN_ITERS             512
#else
#define ADM_R1_SPIN_ITERS             16384
#endif
#define ADM_I61_MIN                   (-(INT64_C(1) << 60))
#define ADM_I61_MAX                   ((INT64_C(1) << 60) - 1)

static inline void adm_cpu_pause(void) {
#if defined(__x86_64__) || defined(__i386__)
    __asm__ __volatile__("pause" ::: "memory");
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#else
    atomic_signal_fence(memory_order_seq_cst);
#endif
}

#define ADM_DEFAULT_MEM_BUDGET        (UINT64_C(64) * 1024u * 1024u)
#define ADM_DEFAULT_MAX_SLOTS         8u
#define ADM_DEFAULT_RT_OVERHEAD       (UINT64_C(2) * 1024u * 1024u)
#define ADM_DEFAULT_BOOT_ALLOW        (UINT64_C(256) * 1024u)
#define ADM_DEFAULT_DESTROY_ALLOW     (UINT64_C(256) * 1024u)
#define ADM_DEFAULT_HEAP_BUDGET       (UINT64_C(8) * 1024u * 1024u)
#define ADM_MAX_LIVE_DBS              64u

/* Protocol opcodes (lib/db_mobile/proto.aln). */
#define ADM_OP_CREATE                 1u
#define ADM_OP_OPEN_SELECT            2u
#define ADM_OP_OPEN_BEGIN             3u
#define ADM_OP_INSPECT                4u
#define ADM_OP_LOAD                   5u
#define ADM_OP_OPEN_END               6u
#define ADM_OP_LOAD_CHUNK             9u
#define ADM_OP_OPEN_DEFS              10u
#define ADM_OP_WRITE                  16u
#define ADM_OP_SYNC_CREATE_GROUP      48u
#define ADM_OP_SYNC_JOIN              49u
#define ADM_OP_SYNC_PASS              50u
#define ADM_OP_SYNC_STEP              51u
#define ADM_OP_SYNC_ABORT             52u
#define ADM_OP_PERSISTED              64u
#define ADM_OP_FLUSHED                65u
#define ADM_OP_PERSIST_FAILED         66u
#define ADM_OP_WRITTEN                67u
#define ADM_OP_MANIFEST_PUBLISHED     68u
#define ADM_OP_MANIFEST_FAILED        69u
#define ADM_OP_MAINTAIN               70u
#define ADM_OP_CHECKPOINT_READ_CHUNK  71u

/* ADMR status codes (lib/db_mobile/step_codec.aln). */
#define ADM_ADMR_STATUS_OK            0u
#define ADM_ADMR_STATUS_MAINT_REQ     109u
#define ADM_ADMR_STATUS_STORAGE_FULL  110u
#define ADM_ADMR_STATUS_UNSUP_PROF    904u
#define ADM_ADMR_STATUS_CORRUPT       914u

typedef enum AdmDbState { ADM_DB_LIVE = 0, ADM_DB_CLOSING = 1, ADM_DB_DRAINING = 2, ADM_DB_DRAINED = 3, ADM_DB_CLOSED = 4, ADM_DB_POISONED = 5 } AdmDbState;
typedef struct AdmObsSet { char (*items)[64]; uint32_t cnt, cap, *ht, ht_cap; } AdmObsSet;
typedef struct AdmSealSegEntry { char name[64]; int64_t kind; uint64_t expected_len; } AdmSealSegEntry;
typedef struct AdmMappedSegEntry { uint8_t map_kind; char name[96], stage_name[96]; int64_t sid; size_t byte_len; int64_t slot_tok; } AdmMappedSegEntry;
typedef struct AdmVecHeapEntry { int64_t sid; uint64_t retained_bytes; } AdmVecHeapEntry;

struct AdmDbHandle {
    AdmShell *shell; AdmStoreHandle store_h; int64_t engine_handle; uint64_t reserved_bytes;
    bool slot_reserved; _Atomic int32_t state; AdmDurabilityLostFn dur_lost_cb; void *dur_lost_ctx;
    uint32_t dur_cb_inflight; pthread_t dur_cb_tid; pthread_mutex_t op_mu; int32_t dur_mode;
    uint64_t active_log_seq, appended_lsn, flushed_lsn, next_ckpt_id; char active_log_name[64];
    bool has_more_obsolete; AdmObsSet retry_obs; uint8_t *scratch_buf, *pending_pump_resp;
    size_t scratch_cap, pending_pump_len; bool sealed, scratch_sensitive; int64_t seal_kr;
    uint64_t manifest_gen, active_log_offset; uint8_t active_log_salt[ADM_SEAL_SALT_BYTES];
    struct AdmSealLogEntry { uint64_t seq; uint8_t salt[ADM_SEAL_SALT_BYTES]; uint64_t first_lsn, replay_end_lsn; } seal_logs[ADM_MAX_LOGS];
    uint32_t seal_log_count, seal_seg_count, seal_seg_cap; AdmSealSegEntry *seal_segs;
    bool mmap_active, vec_api_supported; int32_t mmap_override; uint64_t db_incarnation_tag, vec_import_seq;
    AdmMappedSegEntry *mapped_segs; uint32_t mapped_seg_cap; _Atomic uint32_t mapped_seg_count;
    AdmVecHeapEntry *vec_heap_sids; uint32_t vec_heap_count, vec_heap_cap;
    uint64_t vec_heap_retained_bytes, vec_heap_extra_reserved; _Atomic uint64_t ckpt_state;
    _Atomic bool ckpt_in_flight; int32_t open_verify, seg_format; uint16_t manifest_feat_flags;
    uint64_t next_log_seq, def_next_log_seq; bool open_end_deferred;
    void *lazy_adapt_base; size_t lazy_adapt_len; uint32_t lazy_adapt_reads;
};

#define ADM_CKPT_ST_CANCEL               UINT64_C(1)
#define ADM_CKPT_ST_PUBLISH              UINT64_C(2)
#define ADM_CKPT_ST_GEN_STEP             UINT64_C(4)
#define ADM_MAP_KIND_MANIFEST_SEG        0u
#define ADM_MAP_KIND_VEC_IMPORT_COPY     1u
#define ADM_MAP_KIND_VEC_IMPORT_EXTERNAL 2u

typedef int64_t (*AdmExtCallFn)(AdmShell *sh, void *arg);

struct AdmShell {
    AdmStore store; AdmEngineOps ops;
    bool lib_inited, has_seal_ops, seal_lib_inited, seal_trapped, use_r1_direct, direct_caller_mode;
    AdmSealOps seal_ops; AdmSealCallFn q_seal_fn; void *q_seal_arg;
    int32_t cached_profile_level; _Atomic bool mmap_enabled; pthread_t owner_tid;
    int64_t (*r1_open)(void);
    int64_t (*r1_step)(int64_t h, void *req_ptr, int64_t req_len);
    int64_t (*r1_read)(int64_t h, void *dst_ptr, int64_t cap);
    int64_t (*r1_exec_into)(int64_t h, void *req_ptr, int64_t req_len, void *dst_ptr, int64_t cap);
    int64_t (*r1_get_pk)(int64_t h, int64_t tid, int64_t pk, void *dst_ptr, int64_t cap);
    int64_t (*r1_range_pk)(int64_t h, int64_t tid, int64_t lo, int64_t hi, int64_t lim, void *dst_ptr, int64_t cap);
    int64_t (*r1_load_ext)(int64_t h, const void *name_ptr, int64_t name_len, int64_t slot_tok, void *dst_ptr, int64_t cap);
    int64_t (*r1_ckpt_attach_ext)(int64_t h, const void *name_ptr, int64_t name_len, int64_t slot_tok, void *dst_ptr, int64_t cap);
    int64_t (*r1_vec_bind_inc)(int64_t h, int64_t inc_id);
    int64_t (*r1_vec_reopen_ext)(int64_t h, const void *meta_ptr, int64_t meta_len, int64_t slot_tok, void *dst_ptr, int64_t cap);
    int64_t (*r1_vec_reopen_heap)(int64_t h, const void *meta_ptr, int64_t meta_len, const void *raw_ptr, int64_t raw_len, void *dst_ptr, int64_t cap);
    int64_t (*r1_vec_rebuild)(int64_t h, int64_t sid, void *dst_ptr, int64_t cap);
    int64_t (*r1_vec_drop)(int64_t h, int64_t sid, void *dst_ptr, int64_t cap);
    int64_t (*r1_vec_export)(int64_t h, int64_t sid, void *dst_ptr, int64_t cap);
    int64_t (*r1_close)(int64_t h);
    AdmExtCallFn q_ext_fn; void *q_ext_arg;
    pthread_mutex_t adm_mu, call_mu, q_mu; pthread_cond_t adm_cv, q_cv_req, q_cv_rep;
    uint64_t process_mem_budget, runtime_overhead_bytes, bootstrap_allowance_bytes, destroy_allowance_bytes, default_heap_budget, reserved_bytes;
    uint32_t max_open_slots, reserved_slots; AdmDbHandle *live_dbs[ADM_MAX_LIVE_DBS]; pthread_t db_thread;
    bool thread_started, thread_running, shutdown_requested, trapped, q_has_req, q_has_rep, q_shutdown;
    _Atomic uint32_t r1_req, r1_rep, r1_dead;
    int64_t q_op, q_h, q_len, q_cap, q_arg0, q_arg1, q_arg2, q_arg3, q_rc;
    void *q_ptr, *q_dst, *worker_cmd_ptr; uint8_t q_scratch[384];
};

static int32_t seal_cleanup_db_handle(AdmDbHandle *db);
static void worker_cleanup_all_seal_keyrings(AdmShell *sh);
static int32_t db_check_live(AdmDbHandle *h);
static int32_t db_ensure_writable_materialized_locked(AdmDbHandle *h, uint32_t *out_admr_st);
static int32_t db_ensure_materialized_admr_locked(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap,
                                                  size_t *out_resp_len, bool *out_wrote_admr);

/* --------------------------------------------------------------------------
 * Minimal ADMR cursor & status mapping (ADMQ framing lives in adm_core_leaf_s.aln)
 * -------------------------------------------------------------------------- */

typedef struct AdmMvCur {
    const uint8_t *p;
    size_t len;
    size_t pos;
} AdmMvCur;

static bool parse_admr_header(const uint8_t *resp, size_t len, uint32_t *out_status, AdmMvCur *cur) {
    if (resp == NULL || out_status == NULL || cur == NULL || len < ADM_ADMP_MIN_BYTES || len > ADM_ADMR_MAX_BYTES) return false;
    int64_t st = 0;
    if (adm_s_admr_verify_hdr(resp, (int64_t)len, (int64_t)adm_crc32c(resp, len - 4u), &st) == 0) return false;
    *out_status = (uint32_t)st;
    cur->p = resp + 16; cur->len = len - 20u; cur->pos = 0u;
    return true;
}

static int32_t map_admr_status(uint32_t status) { return (int32_t)adm_s_map_status(0, (int64_t)status); }
static int32_t map_vec_admr_status(uint32_t status) { return (int32_t)adm_s_map_status(1, (int64_t)status); }
static int32_t map_abi_error(int64_t code) { return (int32_t)adm_s_map_status(2, code); }

static inline bool shell_check_direct_owner(const AdmShell *sh) {
    return sh == NULL || !sh->direct_caller_mode || pthread_equal(pthread_self(), sh->owner_tid);
}

/* --------------------------------------------------------------------------
 * Serve-loop 24-byte LE host queue callbacks (lib/db_mobile/ffi_serve_native.aln)
 * -------------------------------------------------------------------------- */

static void worker_cleanup_all_seal_keyrings(AdmShell *sh) {
    if (sh == NULL || !sh->has_seal_ops || sh->seal_ops.keyring_close == NULL) return;
    pthread_mutex_lock(&sh->adm_mu);
    for (size_t i = 0; i < ADM_MAX_LIVE_DBS; i++) {
        AdmDbHandle *db = sh->live_dbs[i];
        if (db != NULL && db->sealed && db->seal_kr > 0) {
            if (!sh->seal_trapped) (void)sh->seal_ops.keyring_close(db->seal_kr);
            db->seal_kr = 0; db->sealed = false; db->active_log_offset = 0u; db->seal_log_count = 0u;
            adm_seal_wipe_bytes(db->active_log_salt, sizeof(db->active_log_salt));
            adm_seal_wipe_bytes(db->seal_logs, sizeof(db->seal_logs));
        }
    }
    pthread_mutex_unlock(&sh->adm_mu);
}

int32_t adm_host_wait_cmd(void *vctx, void *out_cmd_24b) {
    AdmShell *sh = (AdmShell *)vctx;
    if (sh == NULL || out_cmd_24b == NULL) return 0;
    pthread_mutex_lock(&sh->q_mu);
    for (;;) {
        while (!sh->q_has_req) pthread_cond_wait(&sh->q_cv_req, &sh->q_mu);
        if (sh->q_shutdown) {
            sh->worker_cmd_ptr = NULL; sh->q_has_req = false; pthread_mutex_unlock(&sh->q_mu); return 0;
        }
        if (sh->q_op == ADM_CMD_SEAL_CALL) {
            AdmSealCallFn sfn = sh->q_seal_fn; void *sarg = sh->q_seal_arg;
            sh->q_has_req = false;
            pthread_mutex_unlock(&sh->q_mu);
            int64_t src = (sfn != NULL) ? sfn(sh, sarg) : ADM_ABI_ERR_RANGE;
            bool strap = (src == 0 && sh->seal_ops.last_error != NULL && sh->seal_ops.last_error() != NULL);
            pthread_mutex_lock(&sh->q_mu);
            if (strap) { sh->seal_trapped = true; src = ADM_ABI_ERR_POISONED; }
            sh->q_rc = src; sh->q_has_rep = true;
            pthread_cond_signal(&sh->q_cv_rep);
            continue;
        }
        break;
    }
    int64_t cv[5] = { sh->q_op, sh->q_h, sh->q_len, sh->q_cap, sh->q_arg0 };
    (void)adm_s_serve_pack_cmd((uint8_t *)out_cmd_24b, 24, sh->q_scratch, (int64_t)sizeof(sh->q_scratch),
                               cv, (const uint8_t *)sh->q_dst);
    sh->worker_cmd_ptr = sh->q_ptr;
    sh->q_has_req = false;
    pthread_mutex_unlock(&sh->q_mu);
    return 1;
}

void *adm_host_cmd_ptr(void *vctx) { return vctx ? ((AdmShell *)vctx)->worker_cmd_ptr : NULL; }
void *adm_host_cmd_scratch(void *vctx) { return vctx ? (void *)((AdmShell *)vctx)->q_scratch : NULL; }

int32_t adm_host_post_reply(void *vctx, int64_t rc) {
    AdmShell *sh = (AdmShell *)vctx;
    if (sh == NULL) return -1;
    pthread_mutex_lock(&sh->q_mu);
    sh->q_rc = rc; sh->q_has_rep = true;
    pthread_cond_signal(&sh->q_cv_rep);
    pthread_mutex_unlock(&sh->q_mu);
    return 0;
}

static void *db_thread_main(void *arg) {
    AdmShell *sh = (AdmShell *)arg;
    int64_t ret = sh->ops.serve_loop(sh);
    const char *err = (sh->ops.last_error != NULL) ? sh->ops.last_error() : NULL;
    worker_cleanup_all_seal_keyrings(sh);
    if (sh->seal_lib_inited && sh->seal_ops.thread_detach != NULL) (void)sh->seal_ops.thread_detach();
    if (sh->ops.thread_detach != NULL) (void)sh->ops.thread_detach();
    pthread_mutex_lock(&sh->q_mu);
    if (!sh->shutdown_requested || (ret == 0 && err != NULL && !sh->q_has_rep)) sh->trapped = true;
    sh->thread_running = false;
    pthread_cond_broadcast(&sh->q_cv_rep);
    pthread_mutex_unlock(&sh->q_mu);
    return NULL;
}

static inline int64_t shell_dispatch_r1_op(AdmShell *sh, int64_t op, int64_t h, void *ptr, int64_t len,
                                           void *dst, int64_t cap, int64_t a0, int64_t a1, int64_t a2, int64_t a3) {
    if (op == ADM_CMD_EXEC_READ) return sh->r1_exec_into(h, ptr, len, dst, cap);
    if (op == ADM_CMD_GET_PK) return sh->r1_get_pk(h, a0, a1, dst, cap);
    if (op == ADM_CMD_RANGE_PK) return sh->r1_range_pk(h, a0, a1, a2, a3, dst, cap);
    if (op == ADM_CMD_OPEN) return sh->r1_open();
    if (op == ADM_CMD_EXEC) return sh->r1_step(h, ptr, len);
    if (op == ADM_CMD_READ) return sh->r1_read(h, ptr, len);
    if (op == ADM_CMD_CLOSE) return sh->r1_close(h);
    return ADM_ABI_ERR_RANGE;
}

static void shell_r1_signal_reply(AdmShell *sh) {
    if (atomic_exchange_explicit(&sh->r1_rep, 1u, memory_order_acq_rel) == 2u) {
        pthread_mutex_lock(&sh->q_mu); pthread_cond_signal(&sh->q_cv_rep); pthread_mutex_unlock(&sh->q_mu);
    }
}

/* Dedicated R1 direct per-thread handle worker loop with adaptive spin-wait + condvar idle sleep. */
static void *db_thread_r1_main(void *arg) {
    AdmShell *sh = (AdmShell *)arg;
    bool trapped = false;
    for (;;) {
        bool got = false;
        for (int spin = 0; spin < ADM_R1_SPIN_ITERS; spin++) {
            if (atomic_load_explicit(&sh->r1_req, memory_order_acquire) == 1u) {
                atomic_store_explicit(&sh->r1_req, 0u, memory_order_relaxed); got = true; break;
            }
            adm_cpu_pause();
        }
        if (!got) {
            pthread_mutex_lock(&sh->q_mu);
            uint32_t expected = 0u;
            if (atomic_compare_exchange_strong_explicit(&sh->r1_req, &expected, 2u, memory_order_acq_rel, memory_order_acquire)) {
                while (atomic_load_explicit(&sh->r1_req, memory_order_acquire) == 2u) pthread_cond_wait(&sh->q_cv_req, &sh->q_mu);
            }
            atomic_store_explicit(&sh->r1_req, 0u, memory_order_relaxed);
            pthread_mutex_unlock(&sh->q_mu);
        }
        if (sh->q_shutdown) { sh->q_rc = 0; shell_r1_signal_reply(sh); break; }
        int64_t op = sh->q_op, rc = 0;
        if (op == ADM_CMD_SEAL_CALL) {
            rc = (sh->q_seal_fn != NULL) ? sh->q_seal_fn(sh, sh->q_seal_arg) : ADM_ABI_ERR_RANGE;
            if (rc == 0 && sh->seal_ops.last_error != NULL && sh->seal_ops.last_error() != NULL) { sh->seal_trapped = true; rc = ADM_ABI_ERR_POISONED; }
        } else if (op == ADM_CMD_EXT_CALL) {
            rc = (sh->q_ext_fn != NULL) ? sh->q_ext_fn(sh, sh->q_ext_arg) : ADM_ABI_ERR_RANGE;
        } else {
            rc = shell_dispatch_r1_op(sh, op, sh->q_h, sh->q_ptr, sh->q_len, sh->q_dst, sh->q_cap, sh->q_arg0, sh->q_arg1, sh->q_arg2, sh->q_arg3);
        }
        int64_t tv[3] = { op, rc, (sh->ops.last_error != NULL && sh->ops.last_error() != NULL) ? 1 : 0 }, to = 0;
        if (adm_s_classify_abi_reply(4, tv, &to) != 0) { trapped = true; break; }
        sh->q_rc = rc;
        shell_r1_signal_reply(sh);
    }
    worker_cleanup_all_seal_keyrings(sh);
    if (sh->seal_lib_inited && sh->seal_ops.thread_detach != NULL) (void)sh->seal_ops.thread_detach();
    if (sh->ops.thread_detach != NULL) (void)sh->ops.thread_detach();
    pthread_mutex_lock(&sh->q_mu);
    if (trapped || !sh->shutdown_requested) sh->trapped = true;
    sh->thread_running = false;
    atomic_store_explicit(&sh->r1_dead, 1u, memory_order_release);
    atomic_store_explicit(&sh->r1_rep, 1u, memory_order_release);
    pthread_cond_broadcast(&sh->q_cv_rep);
    pthread_mutex_unlock(&sh->q_mu);
    return NULL;
}

/* --------------------------------------------------------------------------
 * Section 8 memory and slot admission
 * -------------------------------------------------------------------------- */

static int32_t admit_reserve(AdmShell *sh, uint32_t slots, uint64_t bytes, uint64_t jetsam_bytes, bool check_jetsam) {
    pthread_mutex_lock(&sh->adm_mu);
    bool ok = adm_s_admit_check((int64_t)sh->reserved_slots, (int64_t)slots, (int64_t)sh->max_open_slots,
                                (int64_t)sh->reserved_bytes, (int64_t)bytes, (int64_t)sh->process_mem_budget) != 0 &&
              (!check_jetsam || jetsam_bytes <= adm_apple_proc_available_memory());
    if (ok) { sh->reserved_slots += slots; sh->reserved_bytes += bytes; }
    pthread_mutex_unlock(&sh->adm_mu);
    return ok ? ADM_OK : ADM_ERR_CAPACITY_EXCEEDED;
}

static void admit_release(AdmShell *sh, uint32_t slots, uint64_t bytes) {
    pthread_mutex_lock(&sh->adm_mu);
    sh->reserved_slots = (sh->reserved_slots >= slots) ? (sh->reserved_slots - slots) : 0u;
    sh->reserved_bytes = (sh->reserved_bytes >= bytes) ? (sh->reserved_bytes - bytes) : 0u;
    pthread_mutex_unlock(&sh->adm_mu);
}

/* --------------------------------------------------------------------------
 * Process-wide R2 whole-edition unmap-failure quarantine & DB-thread ext_bytes
 * -------------------------------------------------------------------------- */

static pthread_mutex_t g_unmap_quar_mu = PTHREAD_MUTEX_INITIALIZER;
static AdmQuarEntry g_unmap_quar[ADM_QUAR_CAP];
static bool g_unmap_quar_overflow = false;
static _Atomic uint64_t g_next_db_incarnation = 1u;

static void unmap_quarantine_mark(const char *enc_name, const char *ed_id) {
    pthread_mutex_lock(&g_unmap_quar_mu);
    adm_store_quar_mark(g_unmap_quar, &g_unmap_quar_overflow, enc_name, ed_id);
    pthread_mutex_unlock(&g_unmap_quar_mu);
}

static void db_mark_unmap_quar(AdmStoreHandle *sh, AdmStore *fallback_store) {
    if (sh == NULL) return;
    unmap_quarantine_mark(sh->enc_name, sh->ed_id);
    AdmStore *st = (sh->store != NULL) ? sh->store : fallback_store;
    if (st != NULL) adm_store_mark_unmap_quarantine(st, sh->enc_name, sh->ed_id);
}

static bool unmap_quarantine_is_edition_blocked(const char *enc_name, const char *ed_id) {
    pthread_mutex_lock(&g_unmap_quar_mu);
    bool blocked = adm_store_quar_has(g_unmap_quar, g_unmap_quar_overflow, enc_name, ed_id);
    pthread_mutex_unlock(&g_unmap_quar_mu);
    return blocked;
}

typedef struct { bool active; int64_t slot_tok; uint64_t db_inc_id; char imp_id[96]; } AdmVecPendingBind;
static _Thread_local AdmVecPendingBind g_vec_pending_bind;
#ifndef ADM_NO_NATIVE_ENGINE
static void vec_pending_bind_set(int64_t slot_tok, uint64_t inc_id, const char *imp_id) {
    memset(&g_vec_pending_bind, 0, sizeof(g_vec_pending_bind));
    if (slot_tok > 0 && inc_id > 0u && imp_id != NULL && imp_id[0] != '\0') {
        g_vec_pending_bind.active = true; g_vec_pending_bind.slot_tok = slot_tok; g_vec_pending_bind.db_inc_id = inc_id;
        snprintf(g_vec_pending_bind.imp_id, sizeof(g_vec_pending_bind.imp_id), "%s", imp_id);
    }
}
static void vec_pending_bind_clear(void) { memset(&g_vec_pending_bind, 0, sizeof(g_vec_pending_bind)); }
#endif

int32_t adm_host_vec_consume_pending_bind(int64_t slot_tok, int64_t inc_id,
                                          const void *meta_ptr, int64_t meta_len) {
    if (!g_vec_pending_bind.active) return 0;
    bool ok = (slot_tok > 0 && inc_id > 0 && meta_ptr != NULL && meta_len > 36 &&
               g_vec_pending_bind.slot_tok == slot_tok && g_vec_pending_bind.db_inc_id == (uint64_t)inc_id &&
               adm_s_vec_bind_check((const uint8_t *)g_vec_pending_bind.imp_id,
                                    (int64_t)strlen(g_vec_pending_bind.imp_id),
                                    (const uint8_t *)meta_ptr, meta_len) != 0);
    /* One-use trusted binding: always clear on consume. */
    memset(&g_vec_pending_bind, 0, sizeof(g_vec_pending_bind));
    return ok ? 1 : 0;
}

static void drain_all_live_dbs(AdmShell *sh);

/* Shared R1 atomic-exchange + spin + CAS-sleep wait under call_mu. */
static inline void shell_r1_dispatch_and_wait_locked(AdmShell *sh, bool stop_on_trap) {
    atomic_store_explicit(&sh->r1_rep, 0u, memory_order_relaxed);
    uint32_t prev = atomic_exchange_explicit(&sh->r1_req, 1u, memory_order_acq_rel);
    if (prev == 2u) {
        pthread_mutex_lock(&sh->q_mu);
        pthread_cond_signal(&sh->q_cv_req);
        pthread_mutex_unlock(&sh->q_mu);
    }
    for (int spin = 0; spin < ADM_R1_SPIN_ITERS; spin++) {
        if (atomic_load_explicit(&sh->r1_rep, memory_order_acquire) == 1u) return;
        adm_cpu_pause();
    }
    pthread_mutex_lock(&sh->q_mu);
    uint32_t expected = 0u;
    if (atomic_compare_exchange_strong_explicit(&sh->r1_rep, &expected, 2u,
                                                memory_order_acq_rel, memory_order_acquire)) {
        while (atomic_load_explicit(&sh->r1_rep, memory_order_acquire) == 2u &&
               (!stop_on_trap || (!sh->trapped && sh->thread_running))) {
            pthread_cond_wait(&sh->q_cv_rep, &sh->q_mu);
        }
    }
    pthread_mutex_unlock(&sh->q_mu);
}

/* Shared serve-loop mutex/condvar send-and-wait under call_mu + q_mu. */
static void shell_q_dispatch_and_wait_locked(AdmShell *sh) {
    sh->q_has_rep = false;
    sh->q_has_req = true;
    pthread_cond_signal(&sh->q_cv_req);
    while (!sh->q_has_rep && !sh->trapped && sh->thread_running) {
        pthread_cond_wait(&sh->q_cv_rep, &sh->q_mu);
    }
}

static int32_t shell_r1_finish_rpc_locked(AdmShell *sh, bool stop_on_trap, pthread_mutex_t *release_mu, int64_t *out_rc) {
    shell_r1_dispatch_and_wait_locked(sh, stop_on_trap);
    bool trapped = (atomic_load_explicit(&sh->r1_dead, memory_order_acquire) != 0u && !sh->shutdown_requested);
    if (!trapped) { pthread_mutex_lock(&sh->q_mu); trapped = sh->trapped; pthread_mutex_unlock(&sh->q_mu); }
    int64_t rc = sh->q_rc;
    pthread_mutex_unlock(&sh->call_mu);
    if (release_mu != NULL) pthread_mutex_unlock(release_mu);
    if (trapped) { drain_all_live_dbs(sh); return ADM_ERR_UNKNOWN_OUTCOME; }
    if (out_rc != NULL) *out_rc = rc;
    return ADM_OK;
}

/* Dispatch a C callback on the owning R1 DB thread (with TC.ffi_depth == 0). */
static int32_t shell_call_ext(AdmShell *sh, AdmExtCallFn fn, void *arg, int64_t *out_rc) {
    if (sh == NULL || fn == NULL || !sh->use_r1_direct) return ADM_ERR_UNSUPPORTED_PLATFORM;
    if (sh->direct_caller_mode) {
        if (!pthread_equal(pthread_self(), sh->owner_tid)) return ADM_ERR_LOCKED;
        if (sh->trapped || !sh->thread_running) return ADM_ERR_UNKNOWN_OUTCOME;
        int64_t rc = fn(sh, arg);
        if (sh->ops.last_error != NULL && sh->ops.last_error() != NULL) {
            sh->trapped = true; sh->thread_running = false;
            atomic_store_explicit(&sh->r1_dead, 1u, memory_order_release);
            drain_all_live_dbs(sh);
            return ADM_ERR_UNKNOWN_OUTCOME;
        }
        if (out_rc != NULL) *out_rc = rc;
        return ADM_OK;
    }
    pthread_mutex_lock(&sh->call_mu);
    if (atomic_load_explicit(&sh->r1_dead, memory_order_acquire) != 0u) {
        pthread_mutex_unlock(&sh->call_mu); return ADM_ERR_UNKNOWN_OUTCOME;
    }
    sh->q_op = ADM_CMD_EXT_CALL; sh->q_ext_fn = fn; sh->q_ext_arg = arg; sh->q_shutdown = false;
    return shell_r1_finish_rpc_locked(sh, false, NULL, out_rc);
}

typedef struct { uint64_t tag; uint32_t flags; } ExtForceRevokeArg;
typedef struct { int64_t slot_tok; } ExtRevokeOneArg;
typedef struct { int64_t engine_handle, inc_id; } ExtVecBindArg;

static int64_t ext_cb_force_revoke_tag(AdmShell *sh, void *varg) {
    (void)sh;
#ifndef ADM_NO_NATIVE_ENGINE
    ExtForceRevokeArg *a = (ExtForceRevokeArg *)varg;
    return (int64_t)alien_ext_bytes_force_revoke_tag(a->tag, a->flags);
#else
    (void)varg; return 0;
#endif
}

static int64_t ext_cb_unpin_and_revoke(AdmShell *sh, void *varg) {
    (void)sh;
#ifndef ADM_NO_NATIVE_ENGINE
    ExtRevokeOneArg *a = (ExtRevokeOneArg *)varg;
    (void)alien_ext_bytes_unpin(a->slot_tok);
    return (int64_t)alien_ext_bytes_revoke(a->slot_tok);
#else
    (void)varg; return 0;
#endif
}

static int64_t ext_cb_vec_bind_inc(AdmShell *sh, void *varg) {
    ExtVecBindArg *a = (ExtVecBindArg *)varg;
    return (sh && sh->r1_vec_bind_inc) ? sh->r1_vec_bind_inc(a->engine_handle, a->inc_id) : ADM_ABI_ERR_BAD_HANDLE;
}

static int32_t vec_revoke_token_and_cleanup(AdmDbHandle *db, int64_t slot_tok,
                                            bool is_copy, const char *stage_name, bool on_worker) {
    if (db == NULL || slot_tok <= 0) return ADM_OK;
    int64_t rrc = -1;
    int32_t cst = ADM_OK;
    if (on_worker) {
#ifndef ADM_NO_NATIVE_ENGINE
        (void)alien_ext_bytes_unpin(slot_tok);
        rrc = (int64_t)alien_ext_bytes_revoke(slot_tok);
#else
        rrc = 0;
#endif
    } else {
        ExtRevokeOneArg rarg = { slot_tok };
        cst = shell_call_ext(db->shell, ext_cb_unpin_and_revoke, &rarg, &rrc);
    }
    if (cst != ADM_OK || rrc != 0) {
        if (cst != ADM_OK || rrc == ADM_EXT_BYTES_ERR_UNMAP_FAIL) {
            db_mark_unmap_quar(&db->store_h, db->shell ? &db->shell->store : NULL);
        }
        return ADM_ERR_UNMAP_FAILED;
    }
    if (is_copy && stage_name != NULL && stage_name[0] != '\0') adm_store_vec_unlink_staged(&db->store_h, stage_name);
    return ADM_OK;
}

static void obs_set_free(AdmObsSet *s) {
    free(s->items); free(s->ht);
    memset(s, 0, sizeof(*s));
}

static void obs_set_reindex(AdmObsSet *s) {
    if (s->ht == NULL || s->ht_cap == 0u || (s->items == NULL && s->cnt > 0u)) return;
    (void)adm_s_cstr64_ht_reindex((const uint8_t *)s->items, (int64_t)((size_t)s->cnt * 64u), (int64_t)s->cnt, 64, s->ht, (int64_t)s->ht_cap);
}

static bool obs_set_add(AdmObsSet *s, const char *name, size_t nlen) {
    if (name == NULL || nlen == 0u || nlen >= 64u) return true;
    uint64_t need = ((uint64_t)s->cnt + 1u) * 2u;
    if (s->ht_cap == 0u || need > (uint64_t)s->ht_cap) {
        int64_t ncap = (need <= 536870912u)
            ? adm_s_next_pow2_cap((int64_t)s->ht_cap, (int64_t)need, 128, 536870912) : -1;
        uint32_t *nht = (ncap > 0) ? (uint32_t *)malloc((size_t)ncap * sizeof(uint32_t)) : NULL;
        if (nht == NULL) return false;
        free(s->ht); s->ht = nht; s->ht_cap = (uint32_t)ncap;
        obs_set_reindex(s);
    }
    if (s->items == NULL && s->cnt > 0u) return false;
    int64_t slot = adm_s_cstr64_ht_probe((const uint8_t *)s->items, (int64_t)((size_t)s->cnt * 64u),
                                         s->ht, (const uint8_t *)name, (int64_t)nlen, ((int64_t)64 << 32) | (int64_t)s->ht_cap);
    if (slot < 0) return true;
    if (s->cnt >= s->cap) {
        int64_t ncap = adm_s_next_pow2_cap((int64_t)s->cap, (int64_t)s->cnt + 1, 64, (int64_t)(UINT32_MAX >> 1));
        char (*ni)[64] = (ncap > 0) ? (char (*)[64])realloc(s->items, (size_t)ncap * 64u) : NULL;
        if (ni == NULL) return false;
        s->items = ni; s->cap = (uint32_t)ncap;
    }
    memcpy(s->items[s->cnt], name, nlen); s->items[s->cnt][nlen] = '\0';
    s->ht[(size_t)slot] = ++s->cnt;
    return true;
}

static void db_free_dyn_tables(AdmDbHandle *db) {
    if (db == NULL) return;
    if (db->scratch_sensitive) {
        if (db->scratch_buf != NULL && db->scratch_cap > 0u) adm_seal_wipe_bytes(db->scratch_buf, db->scratch_cap);
        if (db->pending_pump_resp != NULL && db->pending_pump_len > 0u) adm_seal_wipe_bytes(db->pending_pump_resp, db->pending_pump_len);
    }
    free(db->scratch_buf); db->scratch_buf = NULL; db->scratch_cap = 0u;
    free(db->pending_pump_resp); db->pending_pump_resp = NULL; db->pending_pump_len = 0u;
    free(db->seal_segs); db->seal_segs = NULL; db->seal_seg_count = 0u; db->seal_seg_cap = 0u;
    free(db->mapped_segs); db->mapped_segs = NULL; db->mapped_seg_cap = 0u;
    atomic_store_explicit(&db->mapped_seg_count, 0u, memory_order_relaxed);
    free(db->vec_heap_sids); db->vec_heap_sids = NULL; db->vec_heap_count = 0u; db->vec_heap_cap = 0u;
    obs_set_free(&db->retry_obs);
    db->open_end_deferred = false; db->lazy_adapt_base = NULL; db->lazy_adapt_len = 0u;
}

static void *db_grow_arr(void *arr, uint32_t *cap, uint32_t need, size_t esz) {
    if (cap == NULL || esz == 0u) return NULL;
    if (need <= *cap) return arr;
    int64_t ncap = adm_s_next_pow2_cap((int64_t)*cap, (int64_t)need, 8, (int64_t)ADM_MAX_SEG_META);
    if (ncap < 0 || (size_t)ncap > SIZE_MAX / esz) return NULL;
    if ((uint32_t)ncap <= *cap) return arr;
    void *p = realloc(arr, (size_t)ncap * esz);
    if (p != NULL) *cap = (uint32_t)ncap;
    return p;
}
static bool db_ensure_mapped_cap(AdmDbHandle *db, uint32_t need) {
    AdmMappedSegEntry *p = (AdmMappedSegEntry *)db_grow_arr(db->mapped_segs, &db->mapped_seg_cap, need, sizeof(*p));
    if (p == NULL) return false;
    db->mapped_segs = p; return true;
}
static bool db_ensure_vec_heap_cap(AdmDbHandle *db, uint32_t need) {
    AdmVecHeapEntry *p = (AdmVecHeapEntry *)db_grow_arr(db->vec_heap_sids, &db->vec_heap_cap, need, sizeof(*p));
    if (p == NULL) return false;
    db->vec_heap_sids = p; return true;
}

_Static_assert(sizeof(AdmVecHeapEntry) == 16u && offsetof(AdmVecHeapEntry, sid) == 0u && offsetof(AdmVecHeapEntry, retained_bytes) == 8u, "AdmVecHeapEntry layout");

/* Heap-fallback per-SID vector memory accounting helpers (Sol #4). */
static bool vec_heap_has_sid(const AdmDbHandle *db, int64_t sid) {
    if (db == NULL || db->vec_heap_sids == NULL) return false;
    for (uint32_t i = 0u; i < db->vec_heap_count; i++) if (db->vec_heap_sids[i].sid == sid) return true;
    return false;
}

static uint64_t vec_heap_find_bytes(const AdmDbHandle *db, int64_t sid) {
    if (db == NULL || db->vec_heap_sids == NULL || db->vec_heap_count == 0u) return 0u;
    return (uint64_t)adm_s_vec_heap_op((uint8_t *)db->vec_heap_sids, (int64_t)((size_t)db->vec_heap_count * 16u), (int64_t)db->vec_heap_count, sid, 0, NULL);
}

static void vec_heap_drop_sid(AdmDbHandle *db, int64_t sid) {
    if (db == NULL || db->shell == NULL || db->vec_heap_sids == NULL || db->vec_heap_count == 0u) return;
    int64_t vst[5] = { (int64_t)db->vec_heap_count, (int64_t)db->vec_heap_cap,
                       (int64_t)db->vec_heap_retained_bytes, (int64_t)db->vec_heap_extra_reserved, 0 };
    if (adm_s_vec_heap_upsert((uint8_t *)db->vec_heap_sids, (int64_t)((size_t)db->vec_heap_cap * 16u), sid, -1, vst) == 0) return;
    db->vec_heap_count = (uint32_t)vst[0]; db->vec_heap_retained_bytes = (uint64_t)vst[2]; db->vec_heap_extra_reserved = (uint64_t)vst[3];
    if (vst[4] > 0) admit_release(db->shell, 0u, (uint64_t)vst[4]);
}

static bool vec_heap_record_sid(AdmDbHandle *db, int64_t sid, uint64_t new_b) {
    if (db == NULL) return false;
    if (db->vec_heap_count >= db->vec_heap_cap && db->vec_heap_cap < ADM_MAX_SEG_META) {
        (void)db_ensure_vec_heap_cap(db, db->vec_heap_count + 1u);
    }
    int64_t vst[5] = { (int64_t)db->vec_heap_count, (int64_t)db->vec_heap_cap,
                       (int64_t)db->vec_heap_retained_bytes, (int64_t)db->vec_heap_extra_reserved, 0 };
    if (adm_s_vec_heap_upsert((uint8_t *)db->vec_heap_sids, (int64_t)((size_t)db->vec_heap_cap * 16u), sid, (int64_t)new_b, vst) == 0) return false;
    db->vec_heap_count = (uint32_t)vst[0]; db->vec_heap_retained_bytes = (uint64_t)vst[2]; db->vec_heap_extra_reserved = (uint64_t)vst[3];
    if (vst[4] > 0 && db->shell != NULL) admit_release(db->shell, 0u, (uint64_t)vst[4]);
    return true;
}

static void vec_heap_release_all(AdmDbHandle *db) {
    if (db == NULL || db->shell == NULL) return;
    if (db->vec_heap_extra_reserved > 0u) {
        admit_release(db->shell, 0u, db->vec_heap_extra_reserved);
        db->vec_heap_extra_reserved = 0u;
    }
    db->vec_heap_retained_bytes = 0u;
    db->vec_heap_count = 0u;
}

/* Force-revoke all host mappings belonging to db->db_incarnation_tag BEFORE releasing flock.
 * Heap-allocates staged_to_unlink when needed (zero 43 KB stack array, Opus L7); quarantines edition
 * if revoke cannot run or returns an error. */
static int32_t ext_db_force_revoke_all(AdmDbHandle *db) {
    if (db == NULL || db->shell == NULL || !db->shell->use_r1_direct || db->db_incarnation_tag == 0u) {
        return ADM_OK;
    }
    db->lazy_adapt_base = NULL;
    db->lazy_adapt_len = 0u;
    uint32_t cur_n = atomic_load_explicit(&db->mapped_seg_count, memory_order_relaxed);
    if (cur_n > ADM_MAX_SEG_META) cur_n = ADM_MAX_SEG_META;
    int64_t slen = (int64_t)((size_t)cur_n * sizeof(*db->mapped_segs));
    uint32_t staged_cnt = (cur_n > 0u && db->mapped_segs != NULL)
        ? (uint32_t)adm_s_mapped_collect_staged((const uint8_t *)db->mapped_segs, slen, (int64_t)cur_n, NULL, 0) : 0u;
    char (*staged_to_unlink)[96] = NULL;
    if (staged_cnt > 0u) {
        staged_to_unlink = (char (*)[96])calloc(staged_cnt, 96u);
        staged_cnt = (staged_to_unlink != NULL)
            ? (uint32_t)adm_s_mapped_collect_staged((const uint8_t *)db->mapped_segs, slen, (int64_t)cur_n,
                                                    (uint8_t *)staged_to_unlink, (int64_t)((size_t)staged_cnt * 96u))
            : 0u;
    }
    ExtForceRevokeArg arg;
    arg.tag = db->db_incarnation_tag;
    arg.flags = ADM_EXT_BYTES_REVOKE_QUAR;
    int64_t rc = 0;
    int32_t cst = shell_call_ext(db->shell, ext_cb_force_revoke_tag, &arg, &rc);
    atomic_store_explicit(&db->mapped_seg_count, 0u, memory_order_release);
    if (cst != ADM_OK || rc != 0) {
        free(staged_to_unlink);
        db_mark_unmap_quar(&db->store_h, &db->shell->store);
        return ADM_ERR_UNMAP_FAILED;
    }
    /* Strict may_unlink separation: unlink ONLY engine-owned vec_staging/ copies AFTER confirmed revoke == 0. */
    for (uint32_t i = 0u; i < staged_cnt; i++) {
        adm_store_vec_unlink_staged(&db->store_h, staged_to_unlink[i]);
    }
    free(staged_to_unlink);
    return ADM_OK;
}

typedef struct {
    AdmStoreHandle *store_h; int64_t engine_handle, out_slot_tok; const char *seg_name;
    uint64_t expected_len, owner_tag; int seg_kind; bool is_ckpt_attach; int32_t out_status;
    void *out_adapt_base; size_t out_adapt_len;
} ExtMapAttachArg;

#ifndef ADM_NO_NATIVE_ENGINE
/* Shared unmap-or-quarantine helper when alien_ext_bytes_register fails on a live mmap. */
static int32_t ext_unmap_or_quarantine_raw(void *base, size_t mlen, uint64_t res_id,
                                           AdmStoreHandle *sh, AdmStore *fallback_store) {
    if (munmap(base, mlen) == 0) {
        (void)alien_ext_bytes_va_release(res_id);
        return ADM_ERR_CAPACITY_EXCEEDED;
    }
    int64_t pv[4] = { 1, (int64_t)(uintptr_t)base, (int64_t)mlen, (int64_t)sysconf(_SC_PAGESIZE) }, po[2] = {0};
    (void)adm_s_core_op_plan(4, NULL, 0, pv, po);
    (void)alien_ext_bytes_va_quarantine_raw(res_id, (uint64_t)po[0], (uint64_t)po[1]);
    db_mark_unmap_quar(sh, fallback_store);
    return ADM_ERR_UNMAP_FAILED;
}
#endif

static int64_t ext_cb_map_register_attach(AdmShell *sh, void *varg) {
    ExtMapAttachArg *a = (ExtMapAttachArg *)varg;
    a->out_slot_tok = 0;
    a->out_status = ADM_ERR_CAPACITY_EXCEEDED;
    a->out_adapt_base = NULL;
    a->out_adapt_len = 0u;
#ifndef ADM_NO_NATIVE_ENGINE
    uint64_t res_id = 0u;
    int32_t vrc = alien_ext_bytes_va_reserve(a->expected_len, &res_id);
    if (vrc != 0) { a->out_status = ADM_ERR_CAPACITY_EXCEEDED; return (int64_t)vrc; }
    void *base = NULL;
    size_t mlen = 0u;
    bool adapt_rand = false;
    AdmStatus mst = a->is_ckpt_attach
        ? adm_store_handle_mmap_segment(a->store_h, a->seg_name, a->expected_len, a->seg_kind, &base, &mlen)
        : adm_store_handle_take_premmap(a->store_h, a->seg_name, a->expected_len, a->seg_kind, &base, &mlen, &adapt_rand);
    if (mst != ADM_OK) { (void)alien_ext_bytes_va_release(res_id); a->out_status = (int32_t)mst; return -1; }
    int64_t tok = alien_ext_bytes_register(base, mlen, a->owner_tag, ADM_EXT_BYTES_UNMAP_MUNMAP, res_id);
    if (tok <= 0) {
        a->out_status = ext_unmap_or_quarantine_raw(base, mlen, res_id, a->store_h, NULL);
        return tok;
    }
    uint8_t rbuf[512];
    int64_t arc = a->is_ckpt_attach
        ? sh->r1_ckpt_attach_ext(a->engine_handle, a->seg_name, (int64_t)strlen(a->seg_name), tok, rbuf, (int64_t)sizeof(rbuf))
        : sh->r1_load_ext(a->engine_handle, a->seg_name, (int64_t)strlen(a->seg_name), tok, rbuf, (int64_t)sizeof(rbuf));
    bool has_err = (sh->ops.last_error != NULL && sh->ops.last_error() != NULL);
    int64_t rv[3] = { has_err ? 1 : 0, arc, (arc >= (int64_t)ADM_ADMP_MIN_BYTES) ? (int64_t)adm_get_le32(rbuf + 12u) : 0 }, ro = 0;
    int32_t mst2 = (int32_t)adm_s_classify_abi_reply(2, rv, &ro);
    if (mst2 != ADM_OK) {
        (void)alien_ext_bytes_unpin(tok);
        int32_t rev = alien_ext_bytes_revoke(tok);
        int64_t ev[5] = { 0, has_err ? 1 : 0, (int64_t)mst2, (int64_t)rev, arc }, eo[3] = {0};
        (void)adm_s_core_lifecycle_plan(2, ev, eo);
        if (eo[1] != 0) db_mark_unmap_quar(a->store_h, NULL);
        a->out_status = (int32_t)eo[0];
        return eo[2];
    }
    a->out_slot_tok = tok; a->out_status = ADM_OK;
    if (adapt_rand) { a->out_adapt_base = base; a->out_adapt_len = mlen; }
    return 0;
#else
    (void)sh; return -1;
#endif
}

/* Record a mapped segment or standalone vector import token on db->mapped_segs; fails closed if 448-entry cap is full. */
static bool db_record_mapped_entry(AdmDbHandle *db, uint8_t map_kind, const char *name,
                                   const char *stage_name, int64_t sid, size_t byte_len, int64_t slot_tok) {
    uint32_t cur_n = (db != NULL) ? atomic_load_explicit(&db->mapped_seg_count, memory_order_relaxed) : 0u;
    if (db == NULL || name == NULL || slot_tok <= 0 || cur_n >= ADM_MAX_SEG_META ||
        !db_ensure_mapped_cap(db, cur_n + 1u)) return false;
    int64_t mv[6] = { (int64_t)cur_n, (int64_t)map_kind, sid, (int64_t)byte_len, slot_tok,
                      (stage_name != NULL) ? (int64_t)strlen(stage_name) : 0 };
    if (adm_s_mapped_put_entry((uint8_t *)db->mapped_segs, (int64_t)((size_t)(cur_n + 1u) * 224u), mv,
                               (const uint8_t *)name, (int64_t)strlen(name), (const uint8_t *)stage_name) == 0) return false;
    atomic_store_explicit(&db->mapped_seg_count, cur_n + 1u, memory_order_release);
    return true;
}

static bool db_record_mapped_seg(AdmDbHandle *db, const char *name, int64_t slot_tok) {
    return db_record_mapped_entry(db, ADM_MAP_KIND_MANIFEST_SEG, name, NULL, 0, 0u, slot_tok);
}

_Static_assert(sizeof(AdmMappedSegEntry) == 224u && offsetof(AdmMappedSegEntry, name) == 1u &&
               offsetof(AdmMappedSegEntry, stage_name) == 97u && offsetof(AdmMappedSegEntry, sid) == 200u &&
               offsetof(AdmMappedSegEntry, byte_len) == 208u && offsetof(AdmMappedSegEntry, slot_tok) == 216u,
               "AdmMappedSegEntry layout");

/* Revoke and remove one mapped segment or vector import by name BEFORE unlinkat (S6 invariant).
 * Uses unified vec_revoke_token_and_cleanup (Opus M2; Sol #3). */
static int32_t db_revoke_mapped_seg_by_name(AdmDbHandle *db, const char *name) {
    uint32_t cur_n = (db != NULL) ? atomic_load_explicit(&db->mapped_seg_count, memory_order_relaxed) : 0u;
    if (db == NULL || name == NULL || cur_n == 0u) return ADM_OK;
    int64_t idx = adm_s_mapped_find_name((const uint8_t *)db->mapped_segs, (int64_t)((size_t)cur_n * 224u), (int64_t)cur_n, (const uint8_t *)name, (int64_t)strlen(name));
    if (idx < 0) return ADM_OK;
    uint32_t i = (uint32_t)idx;
    db->lazy_adapt_base = NULL; db->lazy_adapt_len = 0u;
    bool is_copy = (db->mapped_segs[i].map_kind == ADM_MAP_KIND_VEC_IMPORT_COPY);
    char stg[96];
    snprintf(stg, sizeof(stg), "%s", db->mapped_segs[i].stage_name);
    int32_t vst = vec_revoke_token_and_cleanup(db, db->mapped_segs[i].slot_tok, is_copy, stg, false);
    if (vst != ADM_OK) return vst;
    db->mapped_segs[i] = db->mapped_segs[cur_n - 1u];
    atomic_store_explicit(&db->mapped_seg_count, cur_n - 1u, memory_order_release);
    return ADM_OK;
}

static bool db_find_mapped_name_for_sid_locked(const AdmDbHandle *db, int64_t sid, char *out_name, size_t cap) {
    if (db == NULL || out_name == NULL || cap == 0u) return false;
    out_name[0] = '\0';
    uint32_t cur_n = atomic_load_explicit(&db->mapped_seg_count, memory_order_relaxed);
    int64_t idx = (cur_n > 0u) ? adm_s_mapped_find_sid((const uint8_t *)db->mapped_segs, (int64_t)((size_t)cur_n * 224u), (int64_t)cur_n, sid, 0) : -1;
    if (idx < 0) return false;
    snprintf(out_name, cap, "%s", db->mapped_segs[(uint32_t)idx].name);
    return true;
}

static bool db_has_host_mapped_vec_locked(const AdmDbHandle *db) {
    if (db == NULL) return false;
    uint32_t cur_n = atomic_load_explicit(&db->mapped_seg_count, memory_order_relaxed);
    return cur_n > 0u && adm_s_mapped_find_sid((const uint8_t *)db->mapped_segs, (int64_t)((size_t)cur_n * 224u), (int64_t)cur_n, 0, 1) != 0;
}

/* --------------------------------------------------------------------------
 * Section 9 trap drain (race-free against concurrent adm_db_close, H2 / M1)
 * -------------------------------------------------------------------------- */

static void dur_cb_finish(AdmShell *sh, AdmDbHandle *h) {
    pthread_mutex_lock(&sh->adm_mu);
    if (h->dur_cb_inflight > 0u) h->dur_cb_inflight--;
    if (h->dur_cb_inflight == 0u) pthread_cond_broadcast(&sh->adm_cv);
    pthread_mutex_unlock(&sh->adm_mu);
}

/* Shared teardown of handle mappings, vector heap, store FDs, and memory reservation (caller holds db->op_mu). */
static int32_t db_teardown_resources_locked(AdmDbHandle *db, bool do_force_revoke, bool do_seal_cleanup) {
    AdmShell *sh = db->shell;
    int32_t rst = ADM_OK;
    if (do_force_revoke) {
        rst = ext_db_force_revoke_all(db);
    } else if (atomic_load_explicit(&db->mapped_seg_count, memory_order_acquire) > 0u || db->db_incarnation_tag != 0u) {
        db_mark_unmap_quar(&db->store_h, &sh->store);
        rst = ADM_ERR_UNMAP_FAILED;
    }
    vec_heap_release_all(db);
    if (do_seal_cleanup) (void)seal_cleanup_db_handle(db);
    adm_store_handle_close(&db->store_h);
    if (db->slot_reserved || db->reserved_bytes > 0u) {
        admit_release(sh, db->slot_reserved ? 1u : 0u, db->reserved_bytes);
        db->slot_reserved = false; db->reserved_bytes = 0u;
    }
    return rst;
}

/* Step 4 & 5: revoke host mappings BEFORE releasing flock, wipe seal keyring, close FDs, release reservation. */
static void drain_claimed_db(AdmDbHandle *db) {
    AdmShell *sh = db->shell;
    uint64_t lost_from[ADM_MAX_LOGS], lost_to[ADM_MAX_LOGS];
    size_t lost_cnt = 0u;

    pthread_mutex_lock(&db->op_mu);
    AdmStoreHandle *h = &db->store_h;
    if (h->dur_mode != ADM_DUR_MODE_NONE) {
        int64_t dsub = 0, didx[ADM_MAX_LOGS] = {0};
        int64_t dcnt = adm_s_core_op_plan(0, (const uint8_t *)h->logs, (int64_t)sizeof(h->logs), &dsub, didx);
        for (int64_t k = 0; k < dcnt; k++) {
            size_t i = (size_t)didx[k];
            uint64_t prev_fl = h->logs[i].flushed_lsn, app_lsn = h->logs[i].appended_lsn, new_fl = prev_fl;
            if (h->ed_fd < 0) {
                if (lost_cnt < ADM_MAX_LOGS) { lost_from[lost_cnt] = prev_fl + 1u; lost_to[lost_cnt++] = app_lsn; }
            } else if (adm_store_handle_flush_log(h, h->logs[i].log_seq, &new_fl) != ADM_OK) {
                int64_t lv[5] = { 1, (int64_t)prev_fl, (int64_t)h->logs[i].flushed_lsn, (int64_t)new_fl, (int64_t)app_lsn }, lo[2] = {0};
                if (lost_cnt < ADM_MAX_LOGS && adm_s_core_op_plan(0, NULL, 0, lv, lo) != 0) {
                    lost_from[lost_cnt] = (uint64_t)lo[0]; lost_to[lost_cnt++] = (uint64_t)lo[1];
                }
            }
        }
    }
    bool direct_teardown_ok = !sh->direct_caller_mode;
    if (sh->direct_caller_mode) {
        if (db->engine_handle <= 0) direct_teardown_ok = true;
        else if (pthread_equal(pthread_self(), sh->owner_tid) && sh->r1_close != NULL &&
                 sh->r1_close(db->engine_handle) == 0 && (sh->ops.last_error == NULL || sh->ops.last_error() == NULL)) {
            db->engine_handle = 0; direct_teardown_ok = true;
        }
    }
    (void)db_teardown_resources_locked(db, direct_teardown_ok, true);
    pthread_mutex_unlock(&db->op_mu);

    AdmDurabilityLostFn cb = NULL; void *ctx = NULL;
    pthread_mutex_lock(&sh->adm_mu);
    if (lost_cnt > 0u && db->dur_lost_cb != NULL) {
        cb = db->dur_lost_cb; ctx = db->dur_lost_ctx; db->dur_cb_inflight++; db->dur_cb_tid = pthread_self();
    }
    atomic_store_explicit(&db->state, (int32_t)ADM_DB_DRAINED, memory_order_release);
    pthread_cond_broadcast(&sh->adm_cv);
    pthread_mutex_unlock(&sh->adm_mu);
    if (cb != NULL) {
        for (size_t i = 0; i < lost_cnt; i++) { if (lost_from[i] <= lost_to[i]) cb(ctx, lost_from[i], lost_to[i]); }
        dur_cb_finish(sh, db);
    }
}

static void drain_all_live_dbs(AdmShell *sh) {
    AdmDbHandle *snap[ADM_MAX_LIVE_DBS];
    size_t cnt = 0u;
    pthread_mutex_lock(&sh->adm_mu);
    for (size_t i = 0; i < ADM_MAX_LIVE_DBS; i++) {
        AdmDbHandle *db = sh->live_dbs[i];
        if (db != NULL) {
            int32_t st = atomic_load_explicit(&db->state, memory_order_relaxed);
            if (st == (int32_t)ADM_DB_LIVE || st == (int32_t)ADM_DB_POISONED) {
                atomic_store_explicit(&db->state, (int32_t)ADM_DB_DRAINING, memory_order_release);
                snap[cnt++] = db;
            }
        }
    }
    pthread_mutex_unlock(&sh->adm_mu);

    for (size_t i = 0; i < cnt; i++) {
        drain_claimed_db(snap[i]);
    }
}

/* Direct owner-thread R1 execution (zero background thread hop, fail-closed on wrong thread). */
static int32_t shell_exec_r1_inline(AdmShell *sh, int64_t op, int64_t h, void *ptr, int64_t len,
                                    void *dst, int64_t cap, int64_t arg0, int64_t arg1,
                                    int64_t arg2, int64_t arg3, int64_t *out_rc) {
    if (!pthread_equal(pthread_self(), sh->owner_tid)) return ADM_ERR_LOCKED;
    if (sh->trapped || !sh->thread_running) return ADM_ERR_UNKNOWN_OUTCOME;
    int64_t rc = shell_dispatch_r1_op(sh, op, h, ptr, len, dst, cap, arg0, arg1, arg2, arg3);
    int64_t tv[3] = { op, rc, (sh->ops.last_error != NULL && sh->ops.last_error() != NULL) ? 1 : 0 }, to = 0;
    if (adm_s_classify_abi_reply(4, tv, &to) != 0) {
        sh->trapped = true; sh->thread_running = false;
        atomic_store_explicit(&sh->r1_dead, 1u, memory_order_release);
        drain_all_live_dbs(sh);
        return ADM_ERR_UNKNOWN_OUTCOME;
    }
    if (out_rc != NULL) *out_rc = rc;
    return ADM_OK;
}

/* Fast R1 direct handoff transaction serialized by call_mu (adaptive spin + condvar fallback). */
static int32_t shell_call_r1(AdmShell *sh, int64_t op, int64_t h, void *ptr, int64_t len,
                             void *dst, int64_t cap, bool shut, int64_t *out_rc) {
    if (sh->direct_caller_mode) {
        if (shut) { sh->shutdown_requested = true; sh->thread_running = false; return ADM_OK; }
        return shell_exec_r1_inline(sh, op, h, ptr, len, dst, cap, 0, 0, 0, 0, out_rc);
    }
    pthread_mutex_lock(&sh->call_mu);
    if (atomic_load_explicit(&sh->r1_dead, memory_order_acquire) != 0u) {
        pthread_mutex_unlock(&sh->call_mu); return ADM_ERR_UNKNOWN_OUTCOME;
    }
    sh->q_op = op; sh->q_h = h; sh->q_ptr = ptr; sh->q_len = len;
    sh->q_dst = dst; sh->q_cap = cap; sh->q_shutdown = shut;
    if (shut) sh->shutdown_requested = true;
    return shell_r1_finish_rpc_locked(sh, false, NULL, out_rc);
}

/* Shared serve-loop command transaction serialized by call_mu + q_mu. */
static int32_t shell_call_serve_ex(AdmShell *sh, int64_t op, int64_t h, void *ptr, int64_t len,
                                   void *dst, int64_t cap, int64_t arg0, bool shut, int64_t *out_rc) {
    pthread_mutex_lock(&sh->call_mu);
    pthread_mutex_lock(&sh->q_mu);
    if (sh->trapped || !sh->thread_running) {
        pthread_mutex_unlock(&sh->q_mu); pthread_mutex_unlock(&sh->call_mu);
        return ADM_ERR_UNKNOWN_OUTCOME;
    }
    sh->q_op = op; sh->q_h = h; sh->q_ptr = ptr; sh->q_len = len;
    sh->q_dst = dst; sh->q_cap = cap; sh->q_arg0 = arg0; sh->q_shutdown = shut;
    if (shut) sh->shutdown_requested = true;
    shell_q_dispatch_and_wait_locked(sh);
    bool trapped = sh->trapped || (!sh->q_has_rep && !sh->shutdown_requested);
    int64_t rc = sh->q_rc;
    pthread_mutex_unlock(&sh->q_mu);
    pthread_mutex_unlock(&sh->call_mu);
    if (trapped) { drain_all_live_dbs(sh); return ADM_ERR_UNKNOWN_OUTCOME; }
    if (out_rc != NULL) *out_rc = rc;
    return ADM_OK;
}

static int32_t shell_call_cmd(AdmShell *sh, int64_t op, int64_t h, void *ptr, int64_t len,
                              bool shut, int64_t *out_rc) {
    return sh->use_r1_direct ? shell_call_r1(sh, op, h, ptr, len, NULL, 0, shut, out_rc)
                             : shell_call_serve_ex(sh, op, h, ptr, len, NULL, 0, 0, shut, out_rc);
}

static int32_t shell_call_serve_vec(AdmShell *sh, int64_t op, int64_t h, void *ptr, int64_t len,
                                    void *meta_or_dst, int64_t meta_len, int64_t arg0, int64_t *out_rc) {
    if (sh == NULL || sh->use_r1_direct) return ADM_ERR_UNSUPPORTED_PLATFORM;
    return shell_call_serve_ex(sh, op, h, ptr, len, meta_or_dst, meta_len, arg0, false, out_rc);
}

/* Execute a seal C-ABI callback on the single owning thread (owner_tid in direct mode,
 * or the dedicated worker thread in threaded mode) with trap-sentinel detection. */
static int32_t shell_call_seal(AdmShell *sh, AdmSealCallFn fn, void *arg, int64_t *out_rc) {
    if (sh == NULL || fn == NULL) return ADM_ERR_BAD_ARG;
    if (!sh->has_seal_ops) return ADM_ERR_UNSUPPORTED_PROFILE;
    if (sh->seal_trapped) return ADM_ERR_POISONED;
    if (sh->direct_caller_mode) {
        if (!shell_check_direct_owner(sh)) return ADM_ERR_LOCKED;
        int64_t rc = fn(sh, arg);
        if (rc == 0 && sh->seal_ops.last_error != NULL && sh->seal_ops.last_error() != NULL) {
            sh->seal_trapped = true; drain_all_live_dbs(sh); return ADM_ERR_POISONED;
        }
        if (out_rc != NULL) *out_rc = rc;
        return ADM_OK;
    }
    pthread_mutex_lock(&sh->call_mu);
    bool eng_trapped = false, strap = false;
    int64_t rc = 0;
    if (sh->use_r1_direct) {
        if (sh->seal_trapped || atomic_load_explicit(&sh->r1_dead, memory_order_acquire) != 0u) {
            bool ws = sh->seal_trapped; pthread_mutex_unlock(&sh->call_mu);
            return ws ? ADM_ERR_POISONED : ADM_ERR_UNKNOWN_OUTCOME;
        }
        sh->q_op = ADM_CMD_SEAL_CALL; sh->q_seal_fn = fn; sh->q_seal_arg = arg; sh->q_shutdown = false;
        shell_r1_dispatch_and_wait_locked(sh, true);
        eng_trapped = (atomic_load_explicit(&sh->r1_dead, memory_order_acquire) != 0u && !sh->shutdown_requested) || sh->trapped;
        strap = sh->seal_trapped; rc = sh->q_rc;
    } else {
        pthread_mutex_lock(&sh->q_mu);
        if (sh->seal_trapped || sh->trapped || !sh->thread_running) {
            bool ws = sh->seal_trapped; pthread_mutex_unlock(&sh->q_mu); pthread_mutex_unlock(&sh->call_mu);
            return ws ? ADM_ERR_POISONED : ADM_ERR_UNKNOWN_OUTCOME;
        }
        sh->q_op = ADM_CMD_SEAL_CALL; sh->q_seal_fn = fn; sh->q_seal_arg = arg; sh->q_shutdown = false;
        shell_q_dispatch_and_wait_locked(sh);
        eng_trapped = sh->trapped || (!sh->q_has_rep && !sh->shutdown_requested);
        strap = sh->seal_trapped; rc = sh->q_rc;
        pthread_mutex_unlock(&sh->q_mu);
    }
    pthread_mutex_unlock(&sh->call_mu);
    if (eng_trapped || strap) { drain_all_live_dbs(sh); return strap ? ADM_ERR_POISONED : ADM_ERR_UNKNOWN_OUTCOME; }
    if (out_rc != NULL) *out_rc = rc;
    return ADM_OK;
}

static int32_t db_ensure_scratch_cap(AdmDbHandle *db, size_t need) {
    if (db->scratch_cap >= need) return ADM_OK;
    if (db->scratch_sensitive) {
        uint8_t *nbuf = (uint8_t *)malloc(need);
        if (nbuf == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        if (db->scratch_buf != NULL && db->scratch_cap > 0u) adm_seal_wipe_bytes(db->scratch_buf, db->scratch_cap);
        free(db->scratch_buf); db->scratch_buf = nbuf;
    } else {
        uint8_t *nbuf = (uint8_t *)realloc(db->scratch_buf, need);
        if (nbuf == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        db->scratch_buf = nbuf;
    }
    db->scratch_cap = need;
    return ADM_OK;
}

static int32_t engine_buf_ensure(AdmDbHandle *db_scr, uint8_t **buf, size_t *cap, size_t need) {
    if (db_scr != NULL) {
        int32_t st = db_ensure_scratch_cap(db_scr, need);
        if (st == ADM_OK) { *buf = db_scr->scratch_buf; *cap = db_scr->scratch_cap; }
        return st;
    }
    uint8_t *nb = (uint8_t *)realloc(*buf, need);
    if (nb == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    *buf = nb; *cap = need;
    return ADM_OK;
}

/* Unified ADMQ execute + ADMR read into either an allocated buffer (db_scr == NULL) or db_scr->scratch_buf. */
static int32_t engine_exec_and_read_impl(AdmShell *sh, AdmDbHandle *db_scr, int64_t eh,
                                         const uint8_t *req, size_t req_len,
                                         uint8_t **out_buf, size_t *out_len) {
    *out_buf = NULL; *out_len = 0u;
    uint8_t *buf = NULL; size_t cap = 0u; int64_t got = 0; int32_t st = ADM_OK;
    size_t read_cap = 0u;
    if (sh->use_r1_direct && (db_scr != NULL || sh->r1_exec_into != NULL)) {
        size_t want = (db_scr != NULL) ? ((req_len > 8192u && req_len <= ADM_ADMR_MAX_BYTES) ? req_len : 8192u) : 4096u;
        if ((st = engine_buf_ensure(db_scr, &buf, &cap, want)) != ADM_OK) return st;
        read_cap = cap;
        if ((st = shell_call_r1(sh, ADM_CMD_EXEC_READ, eh, (void *)(uintptr_t)req, (int64_t)req_len, buf, (int64_t)read_cap, false, &got)) != ADM_OK) goto fail;
        if (got < -ADM_ABI_SHORT_BUF_BIAS) {
            int64_t need64 = adm_s_abi_short_buf_need(got, ADM_ABI_SHORT_BUF_BIAS, (int64_t)ADM_ADMR_MAX_BYTES);
            if (need64 <= 0) { st = ADM_ERR_BAD_RECORD; goto fail; }
            if ((st = engine_buf_ensure(db_scr, &buf, &cap, (size_t)need64)) != ADM_OK) goto fail;
            read_cap = (size_t)need64; got = 0;
            if ((st = shell_call_cmd(sh, ADM_CMD_READ, eh, buf, need64, false, &got)) != ADM_OK) goto fail;
        }
    } else {
        int64_t rlen = 0;
        if ((st = shell_call_cmd(sh, ADM_CMD_EXEC, eh, (void *)(uintptr_t)req, (int64_t)req_len, false, &rlen)) != ADM_OK) return st;
        if (rlen < 0) return map_abi_error(rlen);
        if (rlen < 16 || rlen > (int64_t)ADM_ADMR_MAX_BYTES) return ADM_ERR_BAD_RECORD;
        size_t need = (db_scr != NULL && (size_t)rlen < 4096u) ? 4096u : (size_t)rlen;
        if ((st = engine_buf_ensure(db_scr, &buf, &cap, need)) != ADM_OK) return st;
        read_cap = (size_t)rlen;
        if ((st = shell_call_cmd(sh, ADM_CMD_READ, eh, buf, rlen, false, &got)) != ADM_OK) goto fail;
    }
    if (got < 0) { st = map_abi_error(got); goto fail; }
    if (got < 16 || (size_t)got > read_cap || got > (int64_t)ADM_ADMR_MAX_BYTES) { st = ADM_ERR_BAD_RECORD; goto fail; }
    *out_buf = buf; *out_len = (size_t)got;
    return ADM_OK;
fail:
    if (db_scr == NULL) free(buf);
    return st;
}

static int32_t engine_exec_and_read_alloc(AdmShell *sh, int64_t engine_handle,
                                          const uint8_t *req, size_t req_len,
                                          uint8_t **out_buf, size_t *out_len) {
    return engine_exec_and_read_impl(sh, NULL, engine_handle, req, req_len, out_buf, out_len);
}

static int32_t engine_send_admq_raw(AdmShell *sh, int64_t engine_handle, const uint8_t *msg_data, size_t msg_len,
                                    uint8_t **out_resp, size_t *out_len, AdmMvCur *out_cur) {
    uint8_t *resp = NULL;
    size_t rlen = 0u;
    int32_t st = engine_exec_and_read_alloc(sh, engine_handle, msg_data, msg_len, &resp, &rlen);
    if (st != ADM_OK) return st;
    uint32_t admr_st = 999u;
    if (!parse_admr_header(resp, rlen, &admr_st, out_cur)) { free(resp); return ADM_ERR_BAD_RECORD; }
    if (admr_st != ADM_ADMR_STATUS_OK) { free(resp); return map_admr_status(admr_st); }
    *out_resp = resp; *out_len = rlen;
    return ADM_OK;
}

static int32_t engine_send_admq_crc(AdmShell *sh, int64_t eh, uint8_t *msg, int64_t pre_crc, bool wipe,
                                    uint8_t **out_resp, size_t *out_len, AdmMvCur *out_cur) {
    if (msg == NULL || pre_crc < 17 || pre_crc > (int64_t)ADM_ADMQ_MAX_BYTES - 4) return ADM_ERR_CAPACITY_EXCEEDED;
    adm_put_le32(msg + (size_t)pre_crc, adm_crc32c(msg, (size_t)pre_crc));
    int32_t st = engine_send_admq_raw(sh, eh, msg, (size_t)pre_crc + 4u, out_resp, out_len, out_cur);
    if (wipe) adm_seal_wipe_bytes(msg, (size_t)pre_crc + 4u);
    return st;
}

static int32_t engine_send_small(AdmShell *sh, int64_t eh, uint32_t op, int64_t kind, int64_t a0, int64_t a1,
                                 uint8_t **out_resp, size_t *out_len, AdmMvCur *out_cur) {
    uint8_t buf[64];
    int64_t n = adm_s_admq_enc_small(buf, (int64_t)sizeof(buf), (int64_t)op, kind, a0, a1);
    return engine_send_admq_crc(sh, eh, buf, n, false, out_resp, out_len, out_cur);
}

static int32_t engine_send_enc_op(AdmShell *sh, int64_t eh, uint32_t op, int64_t mode, const int64_t *vals,
                                  const uint8_t *s, size_t slen, uint8_t **out_resp, size_t *out_len, AdmMvCur *out_cur) {
    uint8_t buf[256];
    int64_t n = adm_s_admq_enc_op(buf, (int64_t)sizeof(buf), ((int64_t)op << 16) | mode, vals, s, (int64_t)slen);
    return engine_send_admq_crc(sh, eh, buf, n, false, out_resp, out_len, out_cur);
}

/* --------------------------------------------------------------------------
 * Shell creation, destruction, and host queries
 * -------------------------------------------------------------------------- */

static bool shell_init_sync(AdmShell *sh) {
    int n = 0;
    if (pthread_mutex_init(&sh->adm_mu, NULL) == 0 && ++n &&
        pthread_cond_init(&sh->adm_cv, NULL) == 0 && ++n &&
        pthread_mutex_init(&sh->call_mu, NULL) == 0 && ++n &&
        pthread_mutex_init(&sh->q_mu, NULL) == 0 && ++n &&
        pthread_cond_init(&sh->q_cv_req, NULL) == 0 && ++n &&
        pthread_cond_init(&sh->q_cv_rep, NULL) == 0) return true;
    if (n >= 5) pthread_cond_destroy(&sh->q_cv_req);
    if (n >= 4) pthread_mutex_destroy(&sh->q_mu);
    if (n >= 3) pthread_mutex_destroy(&sh->call_mu);
    if (n >= 2) pthread_cond_destroy(&sh->adm_cv);
    if (n >= 1) pthread_mutex_destroy(&sh->adm_mu);
    return false;
}

static int32_t shell_create_internal(const AdmConfig *cfg, const AdmEngineOps *ops,
                                     bool direct_caller, AdmShell **out_shell) {
    if (cfg == NULL || cfg->root_dir == NULL || cfg->root_dir[0] == '\0' ||
        cfg->reserved != 0u || out_shell == NULL) return ADM_ERR_BAD_ARG;
    *out_shell = NULL;
    AdmShell *sh = (AdmShell *)calloc(1u, sizeof(*sh));
    if (sh == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    int32_t st = (int32_t)adm_store_init(&sh->store, cfg->root_dir, cfg->container_dir);
    if (st != ADM_OK) { free(sh); return st; }

    int64_t bi[3] = { (int64_t)cfg->process_budget_bytes, (int64_t)cfg->max_open_slots,
                      (int64_t)(sizeof(sh->store.data_quar) + sizeof(sh->store.intent_quar)) }, bo[6] = {0};
    (void)adm_s_core_policy(0, bi, bo);
    sh->process_mem_budget = (uint64_t)bo[0]; sh->max_open_slots = (uint32_t)bo[1];
    sh->runtime_overhead_bytes = (uint64_t)bo[2]; sh->bootstrap_allowance_bytes = (uint64_t)bo[3];
    sh->destroy_allowance_bytes = (uint64_t)bo[4]; sh->default_heap_budget = (uint64_t)bo[5];

    if (ops != NULL) { sh->ops = *ops; atomic_init(&sh->mmap_enabled, false); }
    else {
#ifndef ADM_NO_NATIVE_ENGINE
        sh->ops = (AdmEngineOps){ alien_lib_init, alien_lib_thread_detach, alien_lib_shutdown, alien_last_error, adm_profile_level, adm_serve_loop };
        sh->r1_open = adm_open_r1; sh->r1_step = adm_step_r1; sh->r1_read = adm_read_r1;
        sh->r1_exec_into = adm_exec_into_r1; sh->r1_get_pk = adm_get_r1; sh->r1_range_pk = adm_range_r1;
        sh->r1_load_ext = adm_load_ext_r1; sh->r1_ckpt_attach_ext = adm_ckpt_attach_ext_r1;
        sh->r1_vec_bind_inc = adm_vec_bind_incarnation_r1; sh->r1_vec_reopen_ext = adm_vec_reopen_ext_r1;
        sh->r1_vec_reopen_heap = adm_vec_reopen_heap_r1; sh->r1_vec_rebuild = adm_vec_rebuild_r1;
        sh->r1_vec_drop = adm_vec_drop_r1; sh->r1_vec_export = adm_vec_export_r1; sh->r1_close = adm_close_r1;
        sh->use_r1_direct = true; sh->direct_caller_mode = direct_caller;
        atomic_init(&sh->mmap_enabled, true); sh->owner_tid = pthread_self();
#else
        (void)direct_caller; adm_store_destroy(&sh->store); free(sh); return ADM_ERR_UNSUPPORTED_PLATFORM;
#endif
    }
    if (!shell_init_sync(sh)) { adm_store_destroy(&sh->store); free(sh); return ADM_ERR_IO; }
    if (sh->ops.lib_init != NULL) { if (sh->ops.lib_init() != 0) { (void)adm_shell_destroy(sh); return ADM_ERR_IO; } sh->lib_inited = true; }
#ifdef ADM_HAS_SEAL
    sh->seal_ops = (AdmSealOps){
        adm_seal_alien_lib_init, adm_seal_alien_lib_thread_detach, adm_seal_alien_lib_shutdown, adm_seal_alien_last_error,
        adm_seal_is_sealed_manifest, adm_seal_is_sealed_magic, adm_seal_keyring_open, adm_seal_keyring_close,
        adm_seal_manifest_seal, adm_seal_manifest_select_open, adm_seal_segment_seal, adm_seal_segment_open,
        adm_seal_log_header_seal, adm_seal_log_header_open, adm_seal_log_frame_seal, adm_seal_log_frame_open,
        adm_seal_log_unseal, adm_seal_sync_seal, adm_seal_sync_open
    };
    sh->has_seal_ops = true;
    if (sh->seal_ops.lib_init != NULL) { if (sh->seal_ops.lib_init() != 0) { (void)adm_shell_destroy(sh); return ADM_ERR_IO; } sh->seal_lib_inited = true; }
#endif
    if (sh->direct_caller_mode || sh->use_r1_direct || sh->ops.serve_loop != NULL) {
        sh->cached_profile_level = (sh->ops.profile_level != NULL) ? (int32_t)sh->ops.profile_level() : -1;
        atomic_init(&sh->r1_req, 0u); atomic_init(&sh->r1_rep, 0u); atomic_init(&sh->r1_dead, 0u);
        if (sh->direct_caller_mode) {
            if (sh->r1_open != NULL && sh->r1_close != NULL) { int64_t wh = sh->r1_open(); if (wh > 0) (void)sh->r1_close(wh); }
            sh->thread_running = true;
        } else {
            pthread_mutex_lock(&sh->q_mu); sh->thread_running = true; pthread_mutex_unlock(&sh->q_mu);
            if (pthread_create(&sh->db_thread, NULL, sh->use_r1_direct ? db_thread_r1_main : db_thread_main, sh) != 0) {
                pthread_mutex_lock(&sh->q_mu); sh->thread_running = false; atomic_store_explicit(&sh->r1_dead, 1u, memory_order_release);
                pthread_mutex_unlock(&sh->q_mu); (void)adm_shell_destroy(sh); return ADM_ERR_IO;
            }
        }
        sh->thread_started = true;
    }
    *out_shell = sh; return ADM_OK;
}

int32_t adm_shell_create_with_ops(const AdmConfig *cfg, const AdmEngineOps *ops, AdmShell **out_shell) { return shell_create_internal(cfg, ops, false, out_shell); }
int32_t adm_shell_create(const AdmConfig *cfg, AdmShell **out_shell) { return shell_create_internal(cfg, NULL, false, out_shell); }
int32_t adm_shell_create_direct(const AdmConfig *cfg, AdmShell **out_shell) { return shell_create_internal(cfg, NULL, true, out_shell); }

int32_t adm_shell_set_seal_ops(AdmShell *shell, const AdmSealOps *s) {
    if (shell == NULL || s == NULL || !s->keyring_open || !s->keyring_close || !s->manifest_seal ||
        !s->manifest_select_open || !s->segment_seal || !s->segment_open || !s->log_header_seal ||
        !s->log_header_open || !s->log_frame_seal || !s->log_unseal || !s->sync_seal || !s->sync_open) return ADM_ERR_BAD_ARG;
    if (!shell_check_direct_owner(shell)) return ADM_ERR_LOCKED;
    pthread_mutex_lock(&shell->adm_mu);
    if (adm_s_ptr_table_op((uint8_t *)shell->live_dbs, (int64_t)sizeof(shell->live_dbs), 0, 0) != 0) {
        pthread_mutex_unlock(&shell->adm_mu); return ADM_ERR_BUSY;
    }
    AdmSealOps prev_ops = shell->seal_ops;
    bool prev_inited = shell->seal_lib_inited, new_inited = false;
    if (s->lib_init != NULL) {
        if (s->lib_init() != 0) { pthread_mutex_unlock(&shell->adm_mu); return ADM_ERR_IO; }
        new_inited = true;
    }
    if (prev_inited && prev_ops.lib_shutdown != NULL && prev_ops.lib_shutdown != s->lib_shutdown) (void)prev_ops.lib_shutdown();
    shell->seal_ops = *s; shell->has_seal_ops = true; shell->seal_lib_inited = new_inited; shell->seal_trapped = false;
    pthread_mutex_unlock(&shell->adm_mu);
    return ADM_OK;
}

int32_t adm_shell_destroy(AdmShell *shell) {
    if (shell == NULL) return ADM_ERR_BAD_ARG;
    if (!shell_check_direct_owner(shell)) return ADM_ERR_LOCKED;
    pthread_mutex_lock(&shell->adm_mu);
    bool any_live = adm_s_ptr_table_op((uint8_t *)shell->live_dbs, (int64_t)sizeof(shell->live_dbs), 0, 0) != 0;
    pthread_mutex_unlock(&shell->adm_mu);
    if (any_live) return ADM_ERR_LOCKED;

    int32_t err = ADM_OK;
    if (shell->thread_started && !shell->direct_caller_mode) {
        pthread_mutex_lock(&shell->q_mu);
        bool can_shut = shell->thread_running && !shell->trapped;
        pthread_mutex_unlock(&shell->q_mu);
        if (can_shut) {
            int32_t sht = shell_call_cmd(shell, ADM_CMD_SHUTDOWN, 0, NULL, 0, true, NULL);
            if (sht != ADM_OK) err = sht;
        }
        pthread_join(shell->db_thread, NULL);
        shell->thread_started = false;
    } else if (shell->direct_caller_mode) {
        shell->thread_running = shell->thread_started = false;
    }
    if (shell->seal_lib_inited) {
        if (shell->direct_caller_mode && shell->seal_ops.thread_detach != NULL && shell->seal_ops.thread_detach() != 0) err = ADM_ERR_IO;
        if (shell->seal_ops.lib_shutdown != NULL && shell->seal_ops.lib_shutdown() != 0) err = ADM_ERR_IO;
        shell->seal_lib_inited = false;
    }
    if (shell->lib_inited) {
        if (shell->ops.thread_detach != NULL && shell->ops.thread_detach() != 0) err = ADM_ERR_IO;
        if (shell->ops.lib_shutdown != NULL && shell->ops.lib_shutdown() != 0) err = ADM_ERR_IO;
        shell->lib_inited = false;
    }
    pthread_cond_destroy(&shell->q_cv_rep); pthread_cond_destroy(&shell->q_cv_req);
    pthread_mutex_destroy(&shell->q_mu); pthread_mutex_destroy(&shell->call_mu);
    pthread_cond_destroy(&shell->adm_cv); pthread_mutex_destroy(&shell->adm_mu);
    adm_store_destroy(&shell->store); free(shell);
    return err;
}

int32_t adm_shell_detect_class(const AdmShell *shell, int32_t *out_class) {
    if (shell == NULL || out_class == NULL) return ADM_ERR_BAD_ARG;
    *out_class = (int32_t)adm_store_detect_class(&((AdmShell *)(uintptr_t)shell)->store); return ADM_OK;
}
int32_t adm_shell_free_space(const AdmShell *shell, uint64_t *out_bytes) {
    if (shell == NULL || out_bytes == NULL) return ADM_ERR_BAD_ARG;
    *out_bytes = adm_store_free_space(&((AdmShell *)(uintptr_t)shell)->store); return ADM_OK;
}
int32_t adm_shell_random_bytes(void *out_buf, size_t len) { return (int32_t)adm_store_random_bytes((uint8_t *)out_buf, len); }
int32_t adm_shell_boot_id(const AdmShell *shell, char *out_buf, size_t cap, int32_t *out_known) {
    if (shell == NULL || out_buf == NULL || cap == 0u || out_known == NULL) return ADM_ERR_BAD_ARG;
    *out_known = adm_store_boot_id(&shell->store, out_buf, cap) ? 1 : 0; return ADM_OK;
}
AdmStore *adm_shell_store(AdmShell *shell) { return (shell != NULL) ? &shell->store : NULL; }
uint64_t adm_shell_reserved_bytes(const AdmShell *shell) {
    if (shell == NULL) return 0u;
    AdmShell *msh = (AdmShell *)(uintptr_t)shell; pthread_mutex_lock(&msh->adm_mu);
    uint64_t v = msh->reserved_bytes; pthread_mutex_unlock(&msh->adm_mu); return v;
}
uint32_t adm_shell_reserved_slots(const AdmShell *shell) {
    if (shell == NULL) return 0u;
    AdmShell *msh = (AdmShell *)(uintptr_t)shell; pthread_mutex_lock(&msh->adm_mu);
    uint32_t v = msh->reserved_slots; pthread_mutex_unlock(&msh->adm_mu); return v;
}

/* --------------------------------------------------------------------------
 * ADME v1 seal helpers (opt-in via AdmSealOps / -DADM_HAS_SEAL)
 * -------------------------------------------------------------------------- */

_Static_assert(sizeof(AdmSealSegEntry) == 80u && offsetof(AdmSealSegEntry, name) == 0u &&
               offsetof(AdmSealSegEntry, kind) == 64u && offsetof(AdmSealSegEntry, expected_len) == 72u &&
               sizeof(void *) == 8u && sizeof(long) == 8u &&
               _Generic(((AdmSealSegEntry *)0)->kind, int64_t: 1, default: 0) == 1 &&
               _Generic(((AdmSealSegEntry *)0)->expected_len, uint64_t: 1, default: 0) == 1 &&
               _Generic(((AdmMappedSegEntry *)0)->sid, int64_t: 1, default: 0) == 1 &&
               _Generic(((AdmMappedSegEntry *)0)->byte_len, size_t: 1, default: 0) == 1 &&
               _Generic(((AdmMappedSegEntry *)0)->slot_tok, int64_t: 1, default: 0) == 1 &&
               _Generic(((AdmVecHeapEntry *)0)->sid, int64_t: 1, default: 0) == 1 &&
               _Generic(((AdmVecHeapEntry *)0)->retained_bytes, uint64_t: 1, default: 0) == 1 &&
               ADM_SEG_KIND_REGISTERS == 3 && ADM_SEG_KIND_SEARCH == 4 && ADM_SEG_KIND_VECTOR == 6 &&
               ADM_SEAL_KEY_BYTES == 32u && ADM_DB_POISONED == 5 &&
               ADM_ADMR_STATUS_OK == 0u && ADM_ADMR_STATUS_CORRUPT == 914u,
               "AdmSealSegEntry/Wave 4A layout, LP64 & signedness");
_Static_assert(sizeof(off_t) >= 8u, "64-bit off_t required");
_Static_assert(ADM_QUAR_CAP == 64u && ADM_EARLY_FLUSH_CAP == 448u && ADM_MAX_LOGS == 16u &&
               ADM_MAX_SEG_META == 448u && ADM_ADMN_SLOT_BYTES == 65536u && ADM_LOAD_CHUNK_BYTES == 1048576u &&
               ADM_ADME_LOG_HEADER_BYTES == 100u && ADM_ADMS_MAX_FILE_BYTES == 67108948u &&
               ADM_ADMS_V2_MAX_FILE_BYTES == 67113060u && ADM_MMAP_FLAG_V2_CAP == 0x0100 &&
               ADM_U60_MAX == UINT64_C(1152921504606846975), "adm_core_leaf_s constants");
_Static_assert(ADM_MAP_KIND_MANIFEST_SEG == 0u && ADM_MAP_KIND_VEC_IMPORT_COPY == 1u &&
               ADM_MAP_KIND_VEC_IMPORT_EXTERNAL == 2u && ADM_SEG_KIND_GENESIS == 1 &&
               ADM_SEG_KIND_ROWS == 2, "adm_core_leaf_s kind constants");
_Static_assert(ADM_OK == 0 && ADM_ERR_LOCKED == -5 && ADM_ERR_CORRUPT == -6 &&
               ADM_ERR_PERSIST_FAILED == -7 && ADM_ERR_DURABILITY_DEGRADED == -9 &&
               ADM_ERR_QUOTA_FULL == -10 && ADM_ERR_CAPACITY_EXCEEDED == -11 &&
               ADM_ERR_POISONED == -13 && ADM_ERR_UNKNOWN_OUTCOME == -14 &&
               ADM_ERR_DURABILITY_LOST == -15 && ADM_ERR_IO == -16 &&
               ADM_ERR_UNMAP_FAILED == -21, "adm_core_leaf_s AdmStatus constants");
_Static_assert(ADM_ADML_HEADER_BYTES == 36u && ADM_ADMP_VERSION == 1u &&
               ADM_MAX_ENC_NAME_BYTES == 240u && ADM_EDITION_ID_BYTES == 16u &&
               ADM_ADME_ROLE_LOG == 2u && ADM_DUR_MODE_NONE == 0u &&
               ADM_DUR_MODE_NORMAL == 1u && ADM_DUR_MODE_FULL == 2u &&
               ADM_DUR_CLASS_NONE == 0u && ADM_DUR_CLASS_TERM == 1u &&
               ADM_DUR_CLASS_POWER == 2u, "adm_core_leaf_s protocol/durability constants");
_Static_assert(ADM_DEFAULT_MEM_BUDGET == 67108864u && ADM_DEFAULT_MAX_SLOTS == 8u &&
               ADM_MAX_LIVE_DBS == 64u && ADM_DEFAULT_RT_OVERHEAD == 2097152u &&
               ADM_DEFAULT_BOOT_ALLOW == 262144u && ADM_DEFAULT_DESTROY_ALLOW == 262144u &&
               ADM_DEFAULT_HEAP_BUDGET == 8388608u && ADM_ADMN_FEAT_ADMS_V2 == 1u &&
               ADM_ADME_MAX_SEG_BYTES == 67371192u && ADM_ADME_MAX_LOG_BYTES == 28311552u &&
               ADM_ADME_MAX_SYNC_CT_BYTES == 3670016u && ADM_ADMS_MIN_BYTES == 84u &&
               ADM_ERR_BAD_ARG == -1 && ADM_ERR_UNSUPPORTED_PROFILE == -17 &&
               ADM_ADMQ_MAX_BYTES == 16777216u && ADM_SEAL_SALT_BYTES == 24u &&
               ADM_OP_CREATE == 1u && ADM_OP_OPEN_SELECT == 2u && ADM_OP_OPEN_BEGIN == 3u &&
               ADM_OP_INSPECT == 4u && ADM_OP_LOAD == 5u && ADM_OP_OPEN_END == 6u &&
               ADM_OP_LOAD_CHUNK == 9u && ADM_OP_OPEN_DEFS == 10u && ADM_OPEN_VERIFY_LAZY_BLOCK == 2 &&
               ADM_OP_WRITE == 16u && ADM_OP_SYNC_CREATE_GROUP == 48u && ADM_OP_SYNC_JOIN == 49u &&
               ADM_OP_SYNC_PASS == 50u && ADM_OP_SYNC_STEP == 51u && ADM_OP_SYNC_ABORT == 52u &&
               ADM_OP_PERSISTED == 64u && ADM_OP_FLUSHED == 65u && ADM_OP_PERSIST_FAILED == 66u &&
               ADM_OP_WRITTEN == 67u && ADM_OP_MANIFEST_PUBLISHED == 68u &&
               ADM_OP_MANIFEST_FAILED == 69u && ADM_OP_MAINTAIN == 70u &&
               ADM_VEC_IMPORT_INPLACE_IMMUTABLE == 1u && ADM_VEC_IMPORT_CERTIFY_LANES == 2u,
               "adm_core_leaf_s Wave 2C & 4A constants");
_Static_assert(sizeof(((AdmDbHandle *)0)->ckpt_state) == 8u &&
               _Alignof(_Atomic uint64_t) >= 8u && ATOMIC_LLONG_LOCK_FREE == 2 &&
               (offsetof(AdmDbHandle, ckpt_state) & 7u) == 0u &&
               ADM_CKPT_ST_CANCEL == 1u && ADM_CKPT_ST_PUBLISH == 2u && ADM_CKPT_ST_GEN_STEP == 4u,
               "AdmDbHandle.ckpt_state atomic alignment & constants");

_Static_assert(sizeof(AdmDbHandle *) == 8u && ADM_ADMH_MIN_FILE_BYTES == 84u &&
               ADM_ADMH_MAX_FILE_BYTES == 67108864u && ADM_CMD_CLOSE == 4 &&
               ADM_CMD_SEAL_CALL == 20 && ADM_CMD_EXT_CALL == 21 &&
               ADM_CMD_VEC_REOPEN_HEAP == 23 && ADM_CMD_VEC_EXPORT == 26 &&
               ADM_ADMR_STATUS_UNSUP_PROF == 904u && ADM_DB_LIVE == 0 &&
               ADM_ABI_ERR_VEC_STUB == -15 && ADM_ABI_ERR_BUSY == -8 &&
               ADM_ABI_SHORT_BUF_BIAS == 64 && ADM_ADMR_MAX_BYTES == 4194304u &&
               ADM_ADMP_MIN_BYTES == 21u && ADM_ADME_SYNC_DIR_REQ == 1 && ADM_ADME_SYNC_DIR_RESP == 2 &&
               ADM_ERR_BAD_RECORD == -2 && ADM_ERR_NOT_FOUND == -3 &&
               ADM_ERR_DURABILITY_UNAVAILABLE == -8 && ADM_ERR_UNSUPPORTED_PLATFORM == -12 &&
               ADM_ERR_AUTH_FAILED == -18 && ADM_ERR_WRONG_KEY == -19 && ADM_ERR_BUSY == -20 &&
               ADM_EXT_BYTES_ERR_UNMAP_FAIL == -13 && ADM_OPEN_OPTS_V2_VERSION == 2u,
               "adm_store_leaf_s Wave 3B & 6A constants");

int32_t adm_shell_set_mmap_enabled(AdmShell *shell, bool enabled) {
    if (shell == NULL) return ADM_ERR_BAD_ARG;
    atomic_store_explicit(&shell->mmap_enabled, (shell->use_r1_direct && enabled), memory_order_release); return ADM_OK;
}
bool adm_shell_mmap_enabled(const AdmShell *shell) { return (shell != NULL) ? atomic_load_explicit(&shell->mmap_enabled, memory_order_acquire) : false; }
static bool db_ckpt_cancel_requested(const AdmDbHandle *h) { return h != NULL && adm_s_ckpt_state_op((uint8_t *)(uintptr_t)&h->ckpt_state, 8, 0) != 0; }
static bool db_ckpt_consume_cancel(AdmDbHandle *h) { return adm_s_ckpt_state_op((uint8_t *)&h->ckpt_state, 8, 1) != 0; }
static bool db_ckpt_enter_publish(AdmDbHandle *h) { return adm_s_ckpt_state_op((uint8_t *)&h->ckpt_state, 8, 2) != 0; }
static void db_ckpt_leave_publish(AdmDbHandle *h) { (void)adm_s_ckpt_state_op((uint8_t *)&h->ckpt_state, 8, 3); }
void adm_db_request_ckpt_cancel(AdmDbHandle *h) { if (h != NULL) (void)adm_s_ckpt_state_op((uint8_t *)&h->ckpt_state, 8, 4); }
uint32_t adm_db_mapped_segment_count(const AdmDbHandle *h) { return (h != NULL) ? atomic_load_explicit(&h->mapped_seg_count, memory_order_acquire) : 0u; }
static int32_t map_seal_err(int64_t rc) { return (int32_t)adm_s_map_status(3, rc); }

/* Create/open seal admission: OK without a seal config, UNSUPPORTED_PROFILE without seal ops, else the key checks. */
static int32_t seal_validate_key_cfg(const AdmShell *sh, const AdmSealKeyConfig *cfg) {
    if (cfg == NULL) return ADM_OK;
    if (!sh->has_seal_ops) return ADM_ERR_UNSUPPORTED_PROFILE;
    int64_t kv[8] = { cfg->db_id != NULL, (int64_t)cfg->db_id_len, cfg->dek_atrest != NULL, (int64_t)cfg->dek_atrest_len,
                      (int64_t)cfg->group_id, cfg->dek_sync != NULL, (int64_t)cfg->dek_sync_len, (int64_t)cfg->min_generation };
    return (int32_t)adm_s_seal_key_cfg_check(kv);
}

/* Single-thread routed seal operation wrappers (H1 / M2 / Sol #11 / #15). */
typedef struct {
    int64_t h; int64_t i0; int64_t i1;
    const void *in; int64_t in_len;
    void *dst; int64_t cap;
    int kind; /* 0..9=buf ops, 10=kr_open, 11=kr_close */
} SealArgBufOp;

static int64_t seal_cb_buf_op(AdmShell *sh, void *v) {
    SealArgBufOp *a = (SealArgBufOp *)v;
    switch (a->kind) {
        case 0: return sh->seal_ops.manifest_seal(a->h, a->in, a->in_len, a->dst, a->cap);
        case 1: return sh->seal_ops.manifest_select_open(a->h, a->i0, a->in, a->in_len, a->dst, a->cap);
        case 2: return sh->seal_ops.segment_seal(a->h, a->i0, a->in, a->in_len, a->dst, a->cap);
        case 3: return sh->seal_ops.segment_open(a->h, a->i0, a->in, a->in_len, a->dst, a->cap);
        case 4: return sh->seal_ops.log_header_seal(a->h, a->i0, a->i1, a->in, a->dst, a->cap);
        case 5: return sh->seal_ops.log_header_open(a->h, a->in, a->in_len, a->dst, a->cap);
        case 6: return sh->seal_ops.log_frame_seal(a->h, a->in, a->in_len, a->dst, a->cap);
        case 7: return sh->seal_ops.log_unseal(a->h, a->in, a->in_len, a->dst, a->cap);
        case 8: return sh->seal_ops.sync_seal(a->h, a->i0, a->in, a->in_len, a->dst, a->cap);
        case 9: return sh->seal_ops.sync_open(a->h, a->i0, a->in, a->in_len, a->dst, a->cap);
        case 10: return sh->seal_ops.keyring_open(a->in, a->in_len, a->dst, a->cap, a->i0, (const void *)(uintptr_t)a->h, a->i1);
        case 11: return sh->seal_ops.keyring_close(a->h);
        default: return ADM_ABI_ERR_RANGE;
    }
}

static int32_t seal_op_keyring_open(AdmShell *sh, const AdmSealKeyConfig *cfg, int64_t *out_kr) {
    SealArgBufOp a = { (int64_t)(uintptr_t)cfg->dek_sync, (int64_t)cfg->group_id, (int64_t)cfg->dek_sync_len,
                       cfg->db_id, (int64_t)cfg->db_id_len, (void *)(uintptr_t)cfg->dek_atrest, (int64_t)cfg->dek_atrest_len, 10 };
    int64_t rc = 0;
    int32_t st = shell_call_seal(sh, seal_cb_buf_op, &a, &rc);
    if (st != ADM_OK) return st;
    if (rc < 1) return (rc < 0) ? map_seal_err(rc) : ADM_ERR_POISONED;
    *out_kr = rc;
    return ADM_OK;
}

static int32_t seal_op_keyring_close(AdmShell *sh, int64_t kr) {
    SealArgBufOp a = { kr, 0, 0, NULL, 0, NULL, 0, 11 };
    int64_t rc = 0;
    int32_t st = shell_call_seal(sh, seal_cb_buf_op, &a, &rc);
    return (st != ADM_OK) ? st : ((rc == 0) ? ADM_OK : map_seal_err(rc));
}

static int32_t seal_call_buf(AdmShell *sh, int kind, int64_t h, int64_t i0, int64_t i1,
                             const void *in, int64_t in_len, void *dst, int64_t cap, int64_t *out_rc) {
    SealArgBufOp a = { h, i0, i1, in, in_len, dst, cap, kind };
    int64_t rc = 0;
    int32_t st = shell_call_seal(sh, seal_cb_buf_op, &a, &rc);
    if (st != ADM_OK) return st;
    if (rc < 0) return map_seal_err(rc);
    if (rc == 0 || rc > cap) return ADM_ERR_POISONED;
    *out_rc = rc;
    return ADM_OK;
}

static int32_t seal_cleanup_db_handle(AdmDbHandle *db) {
    if (db == NULL) return ADM_OK;
    int32_t err = ADM_OK;
    if (db->sealed && db->seal_kr > 0 && db->shell != NULL && db->shell->has_seal_ops &&
        db->shell->seal_ops.keyring_close != NULL) {
        int32_t cst = seal_op_keyring_close(db->shell, db->seal_kr);
        if (cst == ADM_OK || cst == ADM_ERR_UNKNOWN_OUTCOME || cst == ADM_ERR_POISONED) db->seal_kr = 0;
        if (cst != ADM_OK) err = cst;
    } else {
        db->seal_kr = 0;
    }
    if (db->seal_kr == 0) db->sealed = false;
    db->active_log_offset = 0u;
    adm_seal_wipe_bytes(db->active_log_salt, sizeof(db->active_log_salt));
    adm_seal_wipe_bytes(db->seal_logs, sizeof(db->seal_logs));
    db->seal_log_count = 0u; db->seal_seg_count = 0u;
    return err;
}

_Static_assert(sizeof(((AdmDbHandle *)0)->seal_logs) == 768u &&
               sizeof(struct AdmSealLogEntry) == 48u &&
               offsetof(struct AdmSealLogEntry, seq) == 0u &&
               offsetof(struct AdmSealLogEntry, salt) == 8u &&
               sizeof(((struct AdmSealLogEntry *)0)->salt) == 24u &&
               offsetof(struct AdmSealLogEntry, first_lsn) == 32u &&
               offsetof(struct AdmSealLogEntry, replay_end_lsn) == 40u, "seal_logs layout");
_Static_assert(ADM_I61_MIN == -INT64_C(1152921504606846976) &&
               ADM_I61_MAX == INT64_C(1152921504606846975), "ADM_I61 constants");

static int32_t seal_random_nonzero_salt(uint8_t out_salt[ADM_SEAL_SALT_BYTES]) {
    for (int tries = 0; tries < 8; tries++) {
        int32_t st = adm_shell_random_bytes(out_salt, ADM_SEAL_SALT_BYTES);
        if (st != ADM_OK) return st;
        if (adm_s_bytes_any_nonzero(out_salt, ADM_SEAL_SALT_BYTES) != 0) return ADM_OK;
    }
    return ADM_ERR_IO;
}

static bool seal_alloc_pair(size_t rlen, size_t dcap, uint8_t **req, uint8_t **dst) {
    *req = (uint8_t *)malloc(rlen);
    *dst = (*req != NULL) ? (uint8_t *)malloc(dcap) : NULL;
    if (*req != NULL && *dst != NULL) return true;
    free(*req); free(*dst); *req = *dst = NULL;
    return false;
}

static int32_t seal_manifest_alloc(AdmShell *sh, int64_t kr, const uint8_t *unsealed_64k,
                                   const uint8_t *pairs_32b, uint32_t log_cnt, uint8_t **out_sealed) {
    int64_t pv[3] = { (int64_t)log_cnt, 0, 0 }, po[3] = {0}, lc = (int64_t)log_cnt, rc = 0;
    uint8_t msalt[ADM_SEAL_SALT_BYTES], *req = NULL, *dst = NULL;
    if (adm_s_seal_io_plan(0, pv, po) != 0) return ADM_ERR_BAD_ARG;
    int32_t st = seal_random_nonzero_salt(msalt);
    if (st != ADM_OK) return st;
    if (!seal_alloc_pair((size_t)po[0], (size_t)po[1], &req, &dst)) { adm_seal_wipe_bytes(msalt, sizeof(msalt)); return ADM_ERR_CAPACITY_EXCEEDED; }
    if (adm_s_seal_pack_req(req, po[0], 2, &lc, msalt, ADM_SEAL_SALT_BYTES) != 28) st = ADM_ERR_BAD_ARG;
    else {
        if (po[2] > 0) memcpy(req + 28u, pairs_32b, (size_t)po[2]);
        memcpy(req + 28u + (size_t)po[2], unsealed_64k, ADM_ADMN_SLOT_BYTES);
        st = seal_call_buf(sh, 0, kr, 0, 0, req, po[0], dst, po[1], &rc);
        if (st == ADM_OK && rc != po[1]) st = ADM_ERR_CORRUPT;
    }
    adm_seal_wipe_bytes(msalt, sizeof(msalt)); adm_seal_wipe_bytes(req, (size_t)po[0]); free(req);
    if (st != ADM_OK) { free(dst); return st; }
    *out_sealed = dst; return ADM_OK;
}

static int32_t seal_segment_alloc(AdmShell *sh, int64_t kr, int64_t seg_kind, const char *fname,
                                  const uint8_t *raw_adms, size_t raw_len, uint8_t **out_sealed, size_t *out_len) {
    size_t flen = strlen(fname);
    int64_t pv[3] = { seg_kind, (int64_t)raw_len, (int64_t)flen }, po[3] = {0}, rc = 0;
    uint8_t ssalt[ADM_SEAL_SALT_BYTES], *req = NULL, *dst = NULL;
    if (adm_s_seal_io_plan(1, pv, po) != 0) return ADM_ERR_BAD_ARG;
    int32_t st = seal_random_nonzero_salt(ssalt);
    if (st != ADM_OK) return st;
    if (!seal_alloc_pair((size_t)po[0], (size_t)po[1], &req, &dst)) { adm_seal_wipe_bytes(ssalt, sizeof(ssalt)); return ADM_ERR_CAPACITY_EXCEEDED; }
    (void)adm_s_seal_pack_seg_hdr(req, po[0], ssalt, ADM_SEAL_SALT_BYTES, (const uint8_t *)fname, (int64_t)flen);
    if (raw_len > 0u) memcpy(req + (size_t)po[2], raw_adms, raw_len);
    st = seal_call_buf(sh, 2, kr, seg_kind, 0, req, po[0], dst, po[1], &rc);
    adm_seal_wipe_bytes(ssalt, sizeof(ssalt)); adm_seal_wipe_bytes(req, (size_t)po[0]); free(req);
    if (st != ADM_OK) { free(dst); return st; }
    *out_sealed = dst; *out_len = (size_t)rc; return ADM_OK;
}

static int32_t seal_open_segment_from_file(AdmShell *sh, AdmStoreHandle *store_h, int64_t kr, int64_t exp_kind,
                                           const char *fname, uint64_t fsz, bool exact_len,
                                           uint8_t **out_pt, size_t *out_len) {
    if (exp_kind < ADM_SEG_KIND_GENESIS || exp_kind > ADM_SEG_KIND_VECTOR || fsz > ADM_ADME_MAX_SEG_BYTES) {
        return ADM_ERR_CORRUPT;
    }
    size_t flen = strlen(fname), req_cap = 4u + flen + (size_t)(fsz > 0u ? fsz : 1u), got = 0u;
    uint8_t *req = (uint8_t *)malloc(req_cap);
    if (req == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    int32_t st = (int32_t)adm_store_handle_read_file(store_h, fname, 0u, req + 4u + flen, (size_t)fsz, &got);
    if (st != ADM_OK || (exact_len && got != (size_t)fsz)) { free(req); return (st != ADM_OK) ? st : ADM_ERR_CORRUPT; }
    (void)adm_s_seal_pack_seg_hdr(req, (int64_t)req_cap, NULL, 0, (const uint8_t *)fname, (int64_t)flen);
    size_t out_cap = (got > 0u) ? got : 1024u;
    uint8_t *dst = (uint8_t *)malloc(out_cap);
    if (dst == NULL) { free(req); return ADM_ERR_CAPACITY_EXCEEDED; }
    int64_t rc = 0;
    st = seal_call_buf(sh, 3, kr, exp_kind, 0, req, (int64_t)(4u + flen + got), dst, (int64_t)out_cap, &rc);
    free(req);
    if (st != ADM_OK) { adm_seal_wipe_bytes(dst, out_cap); free(dst); return st; }
    *out_pt = dst; *out_len = (size_t)rc;
    return ADM_OK;
}

static int32_t seal_create_artifacts(AdmShell *shell, const AdmSealKeyConfig *seal_cfg,
                                     const uint8_t *gen_p, size_t gen_n,
                                     const uint8_t *log1_p, size_t log1_n,
                                     const uint8_t *m0_p, uint8_t **out_gen, size_t *out_gen_len,
                                     uint8_t out_log1[ADM_ADME_LOG_HEADER_BYTES], uint8_t **out_man0) {
    int64_t kr = 0;
    int32_t st = seal_op_keyring_open(shell, seal_cfg, &kr);
    if (st != ADM_OK) return st;
    uint8_t log1_salt[ADM_SEAL_SALT_BYTES];
    st = seal_random_nonzero_salt(log1_salt);
    if (st == ADM_OK) {
        int64_t gkind = adm_s_admn_seg_meta_and_seal(2, gen_p, (int64_t)gen_n, NULL, 0, NULL);
        if (gkind == 0) gkind = ADM_SEG_KIND_GENESIS;
        st = seal_segment_alloc(shell, kr, gkind, "genesis.adms", gen_p, gen_n, out_gen, out_gen_len);
    }
    if (st == ADM_OK) {
        uint64_t first_lsn = (log1_n >= ADM_ADML_HEADER_BYTES) ? adm_get_le64(log1_p + 24u) : 1u;
        int64_t lhrc = 0;
        st = seal_call_buf(shell, 4, kr, 1, (int64_t)first_lsn, log1_salt,
                           (int64_t)sizeof(log1_salt), out_log1, ADM_ADME_LOG_HEADER_BYTES, &lhrc);
        if (st == ADM_OK && lhrc != (int64_t)ADM_ADME_LOG_HEADER_BYTES) st = ADM_ERR_CORRUPT;
    }
    if (st == ADM_OK) {
        uint8_t pair1[32];
        st = (adm_s_seal_pack_req(pair1, 32, 3, NULL, log1_salt, ADM_SEAL_SALT_BYTES) == 32)
                 ? seal_manifest_alloc(shell, kr, m0_p, pair1, 1u, out_man0)
                 : ADM_ERR_CORRUPT;
        adm_seal_wipe_bytes(pair1, sizeof(pair1));
    }
    adm_seal_wipe_bytes(log1_salt, sizeof(log1_salt));
    int32_t cst = seal_op_keyring_close(shell, kr);
    if (st == ADM_OK && cst != ADM_OK) st = cst;
    return st;
}

/* --------------------------------------------------------------------------
 * Database creation: engine OP-CREATE validation first, then S4 storage (H2)
 * -------------------------------------------------------------------------- */

static int32_t adm_db_create_impl(AdmShell *shell, const char *db_name, int32_t dur_mode,
                                  uint64_t heap_budget, const AdmSealKeyConfig *seal_cfg,
                                  const uint8_t *create_req, size_t create_req_len, uint8_t *resp_buf,
                                  size_t resp_cap, size_t *out_resp_len) {
    int64_t cv[5] = { 2, dur_mode, (int64_t)create_req_len, resp_buf != NULL, (int64_t)resp_cap };
    if (shell == NULL || db_name == NULL || !adm_raw_name_valid(db_name) || create_req == NULL ||
        out_resp_len == NULL || adm_s_core_op_plan(5, NULL, 0, cv, NULL) != 0) return ADM_ERR_BAD_ARG;
    *out_resp_len = 0u;
    if (!shell_check_direct_owner(shell)) return ADM_ERR_LOCKED;
    if (!shell->thread_started) return ADM_ERR_UNSUPPORTED_PLATFORM;
    int32_t kst = seal_validate_key_cfg(shell, seal_cfg);
    if (kst != ADM_OK) return kst;

    int64_t ch_in[4] = { (int64_t)heap_budget, (int64_t)shell->default_heap_budget,
                         (int64_t)shell->runtime_overhead_bytes, (int64_t)shell->bootstrap_allowance_bytes };
    int64_t ch_out = 0;
    if (adm_s_core_policy(1, ch_in, &ch_out) == 0) return ADM_ERR_CAPACITY_EXCEEDED;
    uint64_t charge = (uint64_t)ch_out;
    int32_t st = admit_reserve(shell, 1u, charge, charge, true);
    if (st != ADM_OK) return st;
    int64_t tmp_h = 0;
    st = shell_call_cmd(shell, ADM_CMD_OPEN, 0, NULL, 0, false, &tmp_h);
    if (st != ADM_OK || tmp_h < 1) { admit_release(shell, 1u, charge); return (st != ADM_OK) ? st : map_abi_error(tmp_h); }

    uint8_t *admr = NULL, *sealed_gen = NULL, *sealed_man0 = NULL, sealed_log1[ADM_ADME_LOG_HEADER_BYTES];
    size_t admr_len = 0u, sealed_gen_len = 0u;
    st = engine_exec_and_read_alloc(shell, tmp_h, create_req, create_req_len, &admr, &admr_len);
    (void)shell_call_cmd(shell, ADM_CMD_CLOSE, tmp_h, NULL, 0, false, NULL);
    if (st != ADM_OK) { admit_release(shell, 1u, charge); return st; }

    uint32_t admr_status = 999u; AdmMvCur cur = {0}; AdmSlotHeader shdr = {0}; AdmCreateFiles cf = {0}; int64_t cfv[6] = {0};
    if (!parse_admr_header(admr, admr_len, &admr_status, &cur)) st = ADM_ERR_BAD_RECORD;
    else if (admr_status != ADM_ADMR_STATUS_OK) {
        if (resp_buf != NULL && admr_len <= resp_cap) { memcpy(resp_buf, admr, admr_len); *out_resp_len = admr_len; }
        st = map_admr_status(admr_status);
    } else if (adm_s_parse_create_resp(cur.p, (int64_t)cur.len, cfv) == 0 ||
               adm_admn_slot_header(cur.p + (size_t)cfv[4], (size_t)cfv[5], &shdr) != ADM_OK ||
               shdr.heap_budget < 1 || shdr.dur_mode != (uint8_t)dur_mode) {
        st = ADM_ERR_BAD_RECORD;
    } else {
        cf = (AdmCreateFiles){ cur.p + (size_t)cfv[0], (size_t)cfv[1], cur.p + (size_t)cfv[2], (size_t)cfv[3], cur.p + (size_t)cfv[4], (size_t)cfv[5] };
    }
    if (st == ADM_OK && seal_cfg != NULL) {
        st = seal_create_artifacts(shell, seal_cfg, cf.genesis, cf.genesis_len, cf.log1_hdr, cf.log1_hdr_len, cf.manifest0,
                                   &sealed_gen, &sealed_gen_len, sealed_log1, &sealed_man0);
        if (st == ADM_OK) cf = (AdmCreateFiles){ sealed_gen, sealed_gen_len, sealed_log1, sizeof(sealed_log1), sealed_man0, ADM_ADMN_SLOT_BYTES };
    }
    if (st == ADM_OK && (st = (int32_t)adm_store_create_edition(&shell->store, db_name, shdr.dur_mode, shdr.dur_class,
                                                                (uint64_t)shdr.heap_budget, &cf, NULL, 0u)) == ADM_OK) {
        *out_resp_len = admr_len;
        if (resp_buf != NULL) { if (admr_len > resp_cap) st = ADM_ERR_CAPACITY_EXCEEDED; else memcpy(resp_buf, admr, admr_len); }
    }
    free(sealed_gen); free(sealed_man0); free(admr); admit_release(shell, 1u, charge);
    return st;
}

int32_t adm_db_create(AdmShell *shell, const char *db_name, int32_t dur_mode, uint64_t heap_budget,
                      const uint8_t *create_req, size_t create_req_len, uint8_t *resp_buf,
                      size_t resp_cap, size_t *out_resp_len) {
    return adm_db_create_impl(shell, db_name, dur_mode, heap_budget, NULL, create_req, create_req_len, resp_buf, resp_cap, out_resp_len);
}
int32_t adm_db_create_sealed(AdmShell *shell, const char *db_name, int32_t dur_mode, uint64_t heap_budget,
                             const AdmSealKeyConfig *seal_cfg, const uint8_t *create_req,
                             size_t create_req_len, uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len) {
    return (seal_cfg == NULL) ? ADM_ERR_BAD_ARG
        : adm_db_create_impl(shell, db_name, dur_mode, heap_budget, seal_cfg, create_req, create_req_len, resp_buf, resp_cap, out_resp_len);
}

/* --------------------------------------------------------------------------
 * Database open: full bounded recovery protocol (H1 / M2)
 * -------------------------------------------------------------------------- */

/* Zero-GC engine file-name leaf (adm_core_s.aln) over a C string: mode 0 = 1 iff a valid engine file name,
 * mode 2 = adm_hc_parse_seq_name(0) `log-<u60>` prefix parity (0 on NULL or mismatch). */
static int64_t eng_name(int64_t mode, const char *s) {
    return (s != NULL) ? adm_s_eng_name(mode, (const uint8_t *)s, (int64_t)strnlen(s, mode == 2 ? 65u : 33u), NULL, 0) : 0;
}

static void clear_pending_pump_resp(AdmDbHandle *h);
static int32_t db_maintain_checkpoint_locked(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap,
                                             size_t *out_resp_len);

/* Plaintext suspect-log scan: adm_s_susp_log_walk (adm_core_s.aln) owns the 1024-candidate / CRC-byte budget
 * plan; C runs each requested candidate search (rq[0] == 0) or CRC32C span over buf (rq[0] == 1). */
static bool verify_plaintext_suspect_log_clean(const uint8_t *buf, size_t len, bool *out_hdr_ok) {
    if (out_hdr_ok == NULL || (buf == NULL && len > 0u) || len > (size_t)INT64_MAX) return false;
    *out_hdr_ok = len >= ADM_ADML_HEADER_BYTES &&
                  adm_s_suspect_log_hdr_ok(buf, (int64_t)len, (int64_t)adm_crc32c(buf, 32u)) != 0;
    int64_t bv[2] = { 1, (int64_t)len }, ws[12] = { (int64_t)len, adm_s_core_op_plan(5, NULL, 0, bv, NULL) };
    int64_t rq[4] = { 0 }, rc = 0, k = 0;
    while ((k = adm_s_susp_log_walk(ws, rc, rq)) == 1)
        rc = (rq[0] == 0) ? adm_s_suspect_log_next_cand(buf, (int64_t)len, rq[1], ws + 8)
                          : (int64_t)adm_crc32c_update((uint32_t)rq[1], buf + rq[2], (size_t)rq[3]);
    return k == 0;
}

/* Build exact manifest-listed (seq, salt[24]) 32-byte pairs from unsealed 64 KiB ADMN slot mb + incoming (new_seq, new_lsalt). */
static int32_t seal_build_manifest_salts_from_mb(const AdmDbHandle *db, const uint8_t *mb,
                                                 uint64_t new_seq, const uint8_t new_lsalt[ADM_SEAL_SALT_BYTES],
                                                 uint8_t out_pairs[ADM_MAX_LOGS * 32u], uint32_t *out_cnt) {
    uint64_t seqs[ADM_MAX_LOGS];
    int64_t nl = adm_s_extract_admn_log_seqs(mb, (int64_t)ADM_ADMN_SLOT_BYTES, seqs);
    if (nl < 1) return ADM_ERR_BAD_RECORD;
    memcpy(out_pairs, new_lsalt, ADM_SEAL_SALT_BYTES);
    int64_t meta[3] = { (int64_t)db->seal_log_count, nl, (int64_t)new_seq };
    int64_t r = adm_s_seal_build_man_salts((const uint8_t *)db->seal_logs, (int64_t)sizeof(db->seal_logs),
                                           seqs, meta, out_pairs, (int64_t)(ADM_MAX_LOGS * 32u));
    if (r < 1) return (int32_t)r;
    *out_cnt = (uint32_t)r;
    return ADM_OK;
}

static void seal_commit_manifest_salts(AdmDbHandle *db, const uint8_t *pairs, uint32_t scnt,
                                       uint64_t new_seq, uint64_t new_first_lsn,
                                       const uint8_t new_lsalt[ADM_SEAL_SALT_BYTES]) {
    int64_t r = adm_s_seal_commit_man_salts((uint8_t *)db->seal_logs, (int64_t)sizeof(db->seal_logs),
                                            pairs, (int64_t)((size_t)scnt * 32u), (int64_t)new_seq, (int64_t)new_first_lsn);
    db->seal_log_count = (r > 0) ? (uint32_t)r : 0u;
    memcpy(db->active_log_salt, new_lsalt, ADM_SEAL_SALT_BYTES);
    db->active_log_offset = ADM_ADME_LOG_HEADER_BYTES;
}

/* Revoke any mapped segment and unlink one valid non-active file, crediting deleted_bytes; returns true if removed/absent. */
static bool db_revoke_delete_credit(AdmDbHandle *h, const char *name, bool check_quar, uint64_t *deleted_bytes) {
    if (check_quar && unmap_quarantine_is_edition_blocked(h->store_h.enc_name, h->store_h.ed_id)) return false;
    if (db_revoke_mapped_seg_by_name(h, name) != ADM_OK) return false;
    uint64_t fsz = 0u;
    (void)adm_store_handle_file_size(&h->store_h, name, &fsz);
    AdmStatus dst = adm_store_handle_delete_file(&h->store_h, name);
    if (dst == ADM_OK) { if (deleted_bytes != NULL && *deleted_bytes <= ADM_U60_MAX - fsz) *deleted_bytes += fsz; return true; }
    return (dst == ADM_ERR_NOT_FOUND);
}

/* Unlink obsolete nm unless adm_s_obs_name rejects it (active WAL / not an engine file); true = needs no retry. */
static bool obs_try_delete(AdmDbHandle *h, const char *nm, uint64_t *deleted_bytes) {
    return adm_s_obs_name(0, (const uint8_t *)nm, (int64_t)strnlen(nm, 64u), (const uint8_t *)h->active_log_name,
                          (int64_t)sizeof(h->active_log_name), NULL, 0, NULL) != 1 ||
           db_revoke_delete_credit(h, nm, true, deleted_bytes);
}

/* Retry deleting any obsolete files retained in h->retry_obs from earlier failed unlink attempts. */
static void db_retry_pending_obsolete(AdmDbHandle *h, uint64_t *deleted_bytes, bool *any_failed) {
    if (h == NULL || h->retry_obs.items == NULL || h->retry_obs.cnt == 0u) return;
    uint32_t old_cnt = h->retry_obs.cnt, keep = 0u;
    for (uint32_t i = 0u; i < old_cnt; i++) {
        const char *nm = h->retry_obs.items[i];
        if (obs_try_delete(h, nm, deleted_bytes)) continue;
        if (keep != i) memcpy(h->retry_obs.items[keep], nm, 64u);
        keep++; *any_failed = true;
    }
    h->retry_obs.cnt = keep;
    if (keep == 0u) obs_set_free(&h->retry_obs);
    else if (keep < old_cnt) obs_set_reindex(&h->retry_obs);
}

/* Delete one valid non-active obsolete file, or retain it in h->retry_obs and mark *any_failed. */
static void db_delete_or_retry_obsolete(AdmDbHandle *h, const char *name, size_t nlen,
                                        uint64_t *deleted_bytes, bool *any_failed) {
    if (h == NULL || name == NULL || nlen >= 64u || obs_try_delete(h, name, deleted_bytes)) return;
    *any_failed = true;
    (void)obs_set_add(&h->retry_obs, name, nlen);
}

static int32_t rotate_write_log_and_manifest_locked(AdmDbHandle *h, uint64_t next_seq, const char *lstr,
                                                    const uint8_t *lhdr_copy, size_t lhdr_n,
                                                    const uint8_t *mb_copy, int tslot);

typedef struct AdmOpenCtx {
    AdmShell *shell;
    AdmDbHandle *db;
    AdmStoreHandle *h;
    int64_t eh;
    uint64_t stage1, seal_cut_lsn, seal_durable_frontier;
    int64_t sel_mode, sel_cls, sel_budget, sel_sv, active_log_seq, sel_cut_lsn, sel_df_lsn, sel_log0_first_lsn;
    int64_t max_log_seq, max_ckpt_id;
    uint32_t sel_logs_cnt, req_cnt, req_files_cap;
    bool inspect_has_more;
    uint64_t loaded_final_lsn, loaded_active_log_size;
    char (*req_files)[64];
    uint32_t *seal_ht;
    uint32_t seal_ht_cap;
    AdmObsSet open_obs;
} AdmOpenCtx;

static void seal_lookup_seg_meta(const AdmOpenCtx *oc, const char *fname, int64_t *out_kind, uint64_t *out_len) {
    *out_kind = (fname != NULL && strcmp(fname, "genesis.adms") == 0) ? ADM_SEG_KIND_GENESIS : 0; *out_len = 0u;
    const AdmDbHandle *db = (oc != NULL) ? oc->db : NULL;
    if (fname == NULL || db == NULL || db->seal_segs == NULL || db->seal_seg_count == 0u) return;
    int64_t io[2] = { (int64_t)db->seal_seg_count, (int64_t)oc->seal_ht_cap };
    if (adm_s_seal_lookup_seg_meta((const uint8_t *)db->seal_segs, (int64_t)((size_t)db->seal_seg_count * 80u),
                                   oc->seal_ht, (const uint8_t *)fname, (int64_t)strlen(fname), io) != 0) {
        if (*out_kind == 0) *out_kind = io[0];
        *out_len = (uint64_t)io[1];
    }
}

static int32_t open_load_slot_if_missing(AdmStoreHandle *h, const char *fname,
                                         uint8_t **slot_alloc, size_t *slot_len, uint16_t *out_r1) {
    if (*slot_alloc != NULL) return ADM_OK;
    uint64_t msz = 0u;
    if (adm_store_handle_file_size(h, fname, &msz) != ADM_OK || msz != ADM_ADMN_SLOT_BYTES) return ADM_OK;
    uint8_t *p = (uint8_t *)calloc(1u, ADM_SLOT_FRAME_HEAD + ADM_ADMN_SLOT_BYTES + ADM_SLOT_FRAME_TAIL);
    if (p == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    size_t got = 0u;
    (void)adm_store_handle_read_file(h, fname, 0u, p + ADM_SLOT_FRAME_HEAD, ADM_ADMN_SLOT_BYTES, &got);
    if (got == ADM_ADMN_SLOT_BYTES) {
        if (out_r1 != NULL) *out_r1 = adm_get_le16(p + ADM_SLOT_FRAME_HEAD + 18u);
        *slot_len = got;
    } else {
        *slot_len = 0u;
    }
    *slot_alloc = p;
    return ADM_OK;
}

static int32_t open_send_single_slot_inplace(AdmShell *sh, int64_t eh, uint8_t *slot_alloc, int slot_idx,
                                             uint8_t **resp, size_t *rlen, AdmMvCur *cur) {
    int64_t off = adm_s_frame_single_slot_select(slot_alloc, (int64_t)(ADM_SLOT_FRAME_HEAD + ADM_ADMN_SLOT_BYTES + ADM_SLOT_FRAME_TAIL), (int64_t)slot_idx);
    if (off < 0) return ADM_ERR_BAD_ARG;
    uint8_t *m = slot_alloc + (size_t)off;
    adm_put_le32(m + 65567u, adm_crc32c(m, 65567u));
    return engine_send_admq_raw(sh, eh, m, 65571u, resp, rlen, cur);
}

static int32_t open_send_two_slot_select(AdmShell *sh, int64_t eh, const uint8_t *s0, size_t n0,
                                         const uint8_t *s1, size_t n1, bool sensitive,
                                         uint8_t **resp, size_t *rlen, AdmMvCur *cur) {
    if (n0 > ADM_ADMQ_MAX_BYTES - 35u || n1 > ADM_ADMQ_MAX_BYTES - 35u - n0) return ADM_ERR_CAPACITY_EXCEEDED;
    size_t cap = 35u + n0 + n1;
    uint8_t *msg = (uint8_t *)malloc(cap);
    if (msg == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    int64_t sv[4] = { (int64_t)n0, (int64_t)n1, 0, 0 };
    int64_t pre = adm_s_admq_blob_frame(msg, (int64_t)cap, 0, sv, NULL, 0);
    if (pre >= 17) {
        if (n0 > 0u && s0 != NULL) memcpy(msg + (size_t)sv[2], s0, n0);
        if (n1 > 0u && s1 != NULL) memcpy(msg + (size_t)sv[3], s1, n1);
    }
    int32_t st = engine_send_admq_crc(sh, eh, msg, pre, sensitive, resp, rlen, cur);
    free(msg);
    return st;
}

static int32_t open_select_unsealed(AdmOpenCtx *oc, uint8_t **s0a, size_t *n0, uint8_t **s1a, size_t *n1,
                                    bool fast_single, uint16_t *r0, uint16_t *r1,
                                    uint8_t **resp, size_t *rlen, AdmMvCur *cur) {
    uint8_t *s0 = *s0a ? (*s0a + ADM_SLOT_FRAME_HEAD) : NULL;
    uint8_t *s1 = *s1a ? (*s1a + ADM_SLOT_FRAME_HEAD) : NULL;
    if (s0 != NULL && *n0 == ADM_ADMN_SLOT_BYTES) *r0 = adm_get_le16(s0 + 18u);
    if (s1 != NULL && *n1 == ADM_ADMN_SLOT_BYTES) *r1 = adm_get_le16(s1 + 18u);
    AdmSlotHeader sh0 = {0}, sh1 = {0};
    bool ok0 = fast_single ? (s0 != NULL) : (s0 != NULL && *n0 == ADM_ADMN_SLOT_BYTES && adm_admn_slot_header(s0, *n0, &sh0) == ADM_OK);
    bool ok1 = fast_single ? (s1 != NULL) : (s1 != NULL && *n1 == ADM_ADMN_SLOT_BYTES && adm_admn_slot_header(s1, *n1, &sh1) == ADM_OK);
    int64_t plan_v[4] = { ok0, ok1, (!fast_single && ok0) ? (int64_t)sh0.generation : 0, (!fast_single && ok1) ? (int64_t)sh1.generation : 0 };
    int64_t sel = adm_s_open_flow_plan(0, NULL, 0, plan_v, NULL);
    bool sent_single = (sel == 0 || sel == 1);
    int32_t st = sent_single
        ? open_send_single_slot_inplace(oc->shell, oc->eh, (sel == 0) ? *s0a : *s1a, (int)sel, resp, rlen, cur)
        : open_send_two_slot_select(oc->shell, oc->eh, s0, *n0, s1, *n1, false, resp, rlen, cur);
    if (st != ADM_OK && st != ADM_ERR_POISONED && sent_single) {
        (void)open_load_slot_if_missing(oc->h, "manifest.0", s0a, n0, r0);
        (void)open_load_slot_if_missing(oc->h, "manifest.1", s1a, n1, r1);
        s0 = (*s0a && *n0 == ADM_ADMN_SLOT_BYTES) ? (*s0a + ADM_SLOT_FRAME_HEAD) : NULL;
        s1 = (*s1a && *n1 == ADM_ADMN_SLOT_BYTES) ? (*s1a + ADM_SLOT_FRAME_HEAD) : NULL;
        if (s0 != NULL || s1 != NULL) {
            st = open_send_two_slot_select(oc->shell, oc->eh, s0, s0 ? *n0 : 0u, s1, s1 ? *n1 : 0u, false, resp, rlen, cur);
        }
    }
    return st;
}

static int32_t open_select_sealed(AdmOpenCtx *oc, const AdmSealKeyConfig *seal_cfg,
                                  const uint8_t *s0, size_t n0, const uint8_t *s1, size_t n1,
                                  uint8_t **resp, size_t *rlen, AdmMvCur *cur) {
    int64_t kr = 0;
    int32_t st = seal_op_keyring_open(oc->shell, seal_cfg, &kr);
    if (st != ADM_OK) return st;
    oc->db->sealed = true; oc->db->scratch_sensitive = true; oc->db->seal_kr = kr;
    size_t mreq_len = 8u + n0 + n1, mout_cap = 40u + ADM_MAX_LOGS * 48u + ADM_ADMN_SLOT_BYTES;
    uint8_t *mreq = NULL, *mout = NULL;
    if (!seal_alloc_pair(mreq_len, mout_cap, &mreq, &mout)) return ADM_ERR_CAPACITY_EXCEEDED;
    int64_t mv[2] = { (int64_t)n0, (int64_t)n1 };
    int64_t p1 = adm_s_seal_pack_req(mreq, (int64_t)mreq_len, 1, mv, s0, (int64_t)n0);
    if (p1 >= 8 && n1 > 0u) memcpy(mreq + (size_t)p1, s1, n1);
    int64_t mrc = 0;
    st = (p1 < 8) ? ADM_ERR_CORRUPT
                  : seal_call_buf(oc->shell, 1, kr, (int64_t)seal_cfg->min_generation, 0,
                                  mreq, (int64_t)mreq_len, mout, (int64_t)mout_cap, &mrc);
    free(mreq);
    if (st != ADM_OK || mrc < 40 + (int64_t)ADM_ADMN_SLOT_BYTES) {
        adm_seal_wipe_bytes(mout, mout_cap); free(mout);
        return (st != ADM_OK) ? st : ADM_ERR_CORRUPT;
    }
    int64_t sm[6] = {0};
    int64_t nlogs = adm_s_seal_parse_open_man(mout, mrc, (uint8_t *)oc->db->seal_logs, (int64_t)sizeof(oc->db->seal_logs), sm);
    if (nlogs < 0) { adm_seal_wipe_bytes(mout, mout_cap); free(mout); return ADM_ERR_CORRUPT; }
    oc->db->manifest_gen = (uint64_t)sm[1]; oc->seal_cut_lsn = (uint64_t)sm[2];
    oc->seal_durable_frontier = (uint64_t)sm[3]; oc->db->seal_log_count = (uint32_t)nlogs;
    const uint8_t *us = mout + (size_t)sm[5];
    st = open_send_two_slot_select(oc->shell, oc->eh,
                                   (sm[0] == 0) ? us : NULL, (sm[0] == 0) ? ADM_ADMN_SLOT_BYTES : 0u,
                                   (sm[0] != 0) ? us : NULL, (sm[0] != 0) ? ADM_ADMN_SLOT_BYTES : 0u,
                                   true, resp, rlen, cur);
    adm_seal_wipe_bytes(mout, mout_cap); free(mout);
    return st;
}

/* Plaintext-open sealed-manifest probe: 0 unless slot s looks sealed, else the CRC32C-checked mode 1 verdict. */
static int64_t admn_slot_sealed_probe(const uint8_t *s, size_t n) {
    if (adm_s_admn_seg_meta_and_seal(3, s, (int64_t)n, NULL, 0, NULL) == 0) return 0;
    int64_t c = (int64_t)adm_crc32c(s, ADM_ADMN_SLOT_BYTES - 4u);
    return adm_s_admn_seg_meta_and_seal(1, s, (int64_t)n, NULL, 0, &c);
}

static int32_t open_phase_select(AdmOpenCtx *oc, const AdmSealKeyConfig *seal_cfg) {
    AdmStoreHandle *h = oc->h;
    uint8_t *s0a = h->cached_m0, *s1a = h->cached_m1;
    size_t n0 = h->cached_m0_len, n1 = h->cached_m1_len;
    h->cached_m0 = h->cached_m1 = NULL; h->cached_m0_len = h->cached_m1_len = 0u;
    if (s0a != NULL && n0 > ADM_ADMN_SLOT_BYTES) { adm_store_release_slot_buf(&oc->shell->store, s0a); s0a = NULL; n0 = 0u; }
    if (s1a != NULL && n1 > ADM_ADMN_SLOT_BYTES) { adm_store_release_slot_buf(&oc->shell->store, s1a); s1a = NULL; n1 = 0u; }
    int64_t sp0[7] = { s0a != NULL, (int64_t)n0, s1a != NULL, (int64_t)n1, seal_cfg != NULL, 0, 0 };
    bool fast_single = (adm_s_core_op_guard(1, sp0, NULL) == 1);
    int32_t st = ADM_OK;
    if (!fast_single) {
        st = open_load_slot_if_missing(h, "manifest.0", &s0a, &n0, NULL);
        if (st == ADM_OK) st = open_load_slot_if_missing(h, "manifest.1", &s1a, &n1, NULL);
        if (st != ADM_OK) goto rel_slots;
    }
    uint8_t *s0 = s0a ? (s0a + ADM_SLOT_FRAME_HEAD) : NULL, *s1 = s1a ? (s1a + ADM_SLOT_FRAME_HEAD) : NULL;
    int64_t sr0 = (seal_cfg == NULL) ? admn_slot_sealed_probe(s0, n0) : 0;
    int64_t sr1 = (seal_cfg == NULL && sr0 == 0) ? admn_slot_sealed_probe(s1, n1) : 0;
    int64_t sp1[7] = { s0 != NULL, (int64_t)n0, s1 != NULL, (int64_t)n1, seal_cfg != NULL, sr0, sr1 };
    int64_t pre_st = adm_s_core_op_guard(1, sp1, NULL);
    if (pre_st < 0) { st = (int32_t)pre_st; goto rel_slots; }

    uint16_t r0 = 0u, r1 = 0u; uint8_t *resp = NULL; size_t rlen = 0u; AdmMvCur cur;
    st = (seal_cfg == NULL) ? open_select_unsealed(oc, &s0a, &n0, &s1a, &n1, fast_single, &r0, &r1, &resp, &rlen, &cur)
                            : open_select_sealed(oc, seal_cfg, s0, n0, s1, n1, &resp, &rlen, &cur);
rel_slots:
    adm_store_release_slot_buf(&oc->shell->store, s0a);
    adm_store_release_slot_buf(&oc->shell->store, s1a);
    if (st != ADM_OK) return st;

    int64_t hv[10] = {0};
    int64_t spos = adm_s_parse_open_select_hdr(cur.p, (int64_t)cur.len, hv);
    if (spos < 0) { free(resp); return ADM_ERR_BAD_RECORD; }
    oc->sel_mode = hv[2]; oc->sel_cls = hv[3]; oc->sel_budget = hv[4]; oc->sel_sv = hv[5];
    oc->sel_cut_lsn = hv[6]; oc->sel_df_lsn = hv[7]; oc->active_log_seq = hv[8];
    uint32_t scnt = (uint32_t)hv[9], want_seg = (scnt > ADM_MAX_SEG_META) ? ADM_MAX_SEG_META : scnt;
    if (hv[1] >= 1) oc->db->manifest_gen = (uint64_t)hv[1];
    if (!oc->db->sealed) oc->db->manifest_feat_flags = (hv[0] == 0) ? r0 : r1;
    if (want_seg > oc->db->seal_seg_cap) {
        AdmSealSegEntry *p = (AdmSealSegEntry *)db_grow_arr(oc->db->seal_segs, &oc->db->seal_seg_cap, want_seg, sizeof(*oc->db->seal_segs));
        if (p == NULL) { free(resp); return ADM_ERR_CAPACITY_EXCEEDED; }
        oc->db->seal_segs = p;
    }
    int64_t sv_in[3] = { spos, (int64_t)scnt, (int64_t)want_seg }, sv_out[4] = {0};
    if (adm_s_open_select_parse_segs(cur.p, (int64_t)cur.len, (uint8_t *)oc->db->seal_segs,
                                     (int64_t)((size_t)want_seg * sizeof(AdmSealSegEntry)), sv_in, sv_out) == 0) {
        free(resp); return ADM_ERR_BAD_RECORD;
    }
    oc->db->seal_seg_count = (uint32_t)sv_out[0];
    oc->sel_logs_cnt = (uint32_t)sv_out[1];
    if (sv_out[2] >= 0) oc->sel_log0_first_lsn = sv_out[2];
    if (oc->db->seal_seg_count > 0u) {
        int64_t hcap = adm_s_next_pow2_cap(0, (int64_t)oc->db->seal_seg_count * 2, 16, 4096);
        uint32_t *sht = (hcap > 0) ? (uint32_t *)malloc((size_t)hcap * sizeof(uint32_t)) : NULL;
        if (sht == NULL) { free(resp); return ADM_ERR_CAPACITY_EXCEEDED; }
        free(oc->seal_ht); oc->seal_ht = sht; oc->seal_ht_cap = (uint32_t)hcap;
        (void)adm_s_cstr64_ht_reindex((const uint8_t *)oc->db->seal_segs,
                                      (int64_t)((size_t)oc->db->seal_seg_count * 80u),
                                      (int64_t)oc->db->seal_seg_count, 80, oc->seal_ht, hcap);
    }
    free(resp);
    int64_t pv[7] = { oc->sel_budget, oc->sel_mode, oc->sel_cls, (int64_t)h->dur_mode,
                      (int64_t)h->dur_class, (int64_t)h->heap_budget, (int64_t)oc->stage1 }, tot_out = 0;
    int64_t pr = adm_s_core_policy(2, pv, &tot_out);
    if (pr != 0) return (int32_t)pr;
    uint64_t total_db_bytes = (uint64_t)tot_out;
    st = admit_reserve(oc->shell, 0u, (uint64_t)oc->sel_budget, total_db_bytes, true);
    if (st == ADM_OK) oc->db->reserved_bytes = total_db_bytes;
    return st;
}

/* ADME log_unseal (kind 7) of ct (always freed) via lv = {seq, cut, frontier}; log_cnt -1 = suspect header probe. */
static int32_t open_unseal_log_buf(AdmOpenCtx *oc, const int64_t *lv, int64_t log_cnt, uint8_t *ct, size_t ct_len,
                                   size_t lout_cap, uint8_t **out_pt, size_t *out_len) {
    size_t lreq_len = 72u + ct_len;
    uint8_t *lreq = NULL, *lout = NULL;
    if (!seal_alloc_pair(lreq_len, lout_cap, &lreq, &lout)) { free(ct); return ADM_ERR_CAPACITY_EXCEEDED; }
    if (adm_s_seal_pack_unseal_log_req((const uint8_t *)oc->db->seal_logs, (int64_t)sizeof(oc->db->seal_logs),
                                       log_cnt, lv, lreq, (int64_t)lreq_len) == 0) {
        free(lreq); free(lout); free(ct); return ADM_ERR_CORRUPT;
    }
    if (ct_len > 0u) memcpy(lreq + 72u, ct, ct_len);
    int64_t lurc = 0;
    int32_t st = seal_call_buf(oc->shell, 7, oc->db->seal_kr, 0, 0, lreq, (int64_t)lreq_len, lout, (int64_t)lout_cap,
                               &lurc);
    adm_seal_wipe_bytes(lreq, lreq_len); free(lreq); free(ct);
    if (st != ADM_OK) { adm_seal_wipe_bytes(lout, lout_cap); free(lout); return st; }
    if ((size_t)lurc > ADM_ADMQ_MAX_BYTES) {
        adm_seal_wipe_bytes(lout, (size_t)lurc); free(lout); return ADM_ERR_CORRUPT;
    }
    *out_pt = lout; *out_len = (size_t)lurc;
    return ADM_OK;
}

static int32_t open_inspect_suspect_batch(AdmOpenCtx *oc, char susp_names[][64], uint32_t take,
                                          size_t inspect_dir_cnt, uint8_t **resp, size_t *rlen, AdmMvCur *cur) {
    uint64_t susp_sizes[32], batch_bytes = 256u;
    uint32_t fit_take = 0u;
    for (uint32_t i = 0; i < take; i++) {
        uint64_t fsz = 0u;
        int32_t st = (int32_t)adm_store_handle_file_size(oc->h, susp_names[i], &fsz);
        if (st != ADM_OK) return st;
        int64_t bv[4] = { (int64_t)fsz, oc->db->sealed ? 1 : 0, (int64_t)fit_take, (int64_t)batch_bytes }, nb = 0;
        int64_t br = adm_s_open_flow_plan(1, NULL, 0, bv, &nb);
        if (br < 0) return ADM_ERR_CORRUPT;
        if (br == 0) break;
        susp_sizes[fit_take++] = fsz;
        batch_bytes = (uint64_t)nb;
    }
    if (batch_bytes > ADM_ADMQ_MAX_BYTES) batch_bytes = ADM_ADMQ_MAX_BYTES;
    uint8_t *msg = (uint8_t *)malloc((size_t)batch_bytes);
    if (msg == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    int64_t sv0[3] = { 0, 0, (int64_t)fit_take };
    int64_t pos = adm_s_admq_enc_inspect_susp(msg, (int64_t)batch_bytes, sv0, NULL, 0);
    int32_t err = (pos < 0) ? ADM_ERR_CAPACITY_EXCEEDED : ADM_OK;
    for (uint32_t i = 0; i < fit_take && err == ADM_OK; i++) {
        uint64_t fsz = susp_sizes[i];
        uint8_t *sbuf = (uint8_t *)malloc((size_t)(fsz > 0u ? fsz : 1u));
        if (sbuf == NULL) { err = ADM_ERR_CAPACITY_EXCEEDED; break; }
        size_t got = 0u;
        int32_t st = (int32_t)adm_store_handle_read_file(oc->h, susp_names[i], 0u, sbuf, (size_t)fsz, &got);
        if (st != ADM_OK) { free(sbuf); err = st; break; }
        uint64_t exp_seq = (uint64_t)eng_name(2, susp_names[i]);
        if (oc->db->sealed) {
            int64_t sv[3] = { (int64_t)exp_seq, 0, 0 };
            st = open_unseal_log_buf(oc, sv, -1, sbuf, got, 64u, &sbuf, &got);
            if (st == ADM_OK && got != (size_t)ADM_ADML_HEADER_BYTES) {
                adm_seal_wipe_bytes(sbuf, 64u); free(sbuf); st = ADM_ERR_CORRUPT;
            }
            if (st != ADM_OK) { err = st; break; }
        } else if (got > (size_t)ADM_ADMQ_MAX_BYTES - 1024u) {
            bool hdr_ok = false;
            if (!verify_plaintext_suspect_log_clean(sbuf, got, &hdr_ok)) { free(sbuf); err = ADM_ERR_CORRUPT; break; }
            got = hdr_ok ? ADM_ADML_HEADER_BYTES : 0u;
        }
        int64_t sv1[3] = { 1, pos, (int64_t)exp_seq };
        pos = adm_s_admq_enc_inspect_susp(msg, (int64_t)batch_bytes, sv1, sbuf, (int64_t)got);
        if (oc->db->sealed) adm_seal_wipe_bytes(sbuf, got);
        free(sbuf);
        if (pos < 0 || !obs_set_add(&oc->open_obs, susp_names[i], strlen(susp_names[i]))) { err = ADM_ERR_CAPACITY_EXCEEDED; break; }
    }
    if (err == ADM_OK) {
        int64_t sv2[3] = { 2, pos, (int64_t)inspect_dir_cnt };
        int64_t pre = adm_s_admq_enc_inspect_susp(msg, (int64_t)batch_bytes, sv2, NULL, 0);
        if (oc->db->sealed && pre < 17) adm_seal_wipe_bytes(msg, (size_t)batch_bytes);
        err = engine_send_admq_crc(oc->shell, oc->eh, msg, pre, oc->db->sealed, resp, rlen, cur);
    } else if (oc->db->sealed) {
        adm_seal_wipe_bytes(msg, (size_t)batch_bytes);
    }
    free(msg);
    return err;
}

static int32_t obs_set_add_mv_list(AdmObsSet *s, const AdmMvCur *cur, int64_t pos, int64_t cnt, bool strict) {
    char nm[64];
    for (int64_t i = 0, n = 0; i < cnt; i++) {
        n = adm_s_obs_name(1, cur->p, (int64_t)cur->len, NULL, 0, (uint8_t *)nm, 64, &pos);
        if (n == -1 || (n == -2 && !strict)) return (n == -1 && strict) ? ADM_ERR_BAD_RECORD : ADM_OK;
        if (n > 0 && !obs_set_add(s, nm, (size_t)n) && strict) return ADM_ERR_CAPACITY_EXCEEDED;
    }
    return ADM_OK;
}

static int32_t open_phase_inspect(AdmOpenCtx *oc) {
    char fnames_small[32][64], (*fnames_heap)[64] = NULL, (*fnames_use)[64] = fnames_small;
    size_t fcnt = 0u;
    int32_t st = (int32_t)adm_store_handle_list_engine_files(oc->h, fnames_small, 32u, &fcnt);
    for (size_t lcap = 512u; st == ADM_ERR_CAPACITY_EXCEEDED && lcap <= 32768u; lcap *= 4u) {
        free(fnames_heap);
        fnames_heap = (char (*)[64])malloc(lcap * 64u);
        if (fnames_heap == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        fnames_use = fnames_heap; fcnt = 0u;
        st = (int32_t)adm_store_handle_list_engine_files(oc->h, fnames_heap, lcap, &fcnt);
    }
    if (st != ADM_OK) { free(fnames_heap); return st; }
    uint8_t sbuf[4096], *msg = sbuf;
    size_t mcap = 44u + fcnt * 68u;
    if (mcap > sizeof(sbuf)) {
        msg = (mcap <= ADM_ADMQ_MAX_BYTES) ? (uint8_t *)malloc(mcap) : NULL;
        if (msg == NULL) { free(fnames_heap); return ADM_ERR_CAPACITY_EXCEEDED; }
    }
    int64_t pre = adm_s_admq_enc_inspect_dir(msg, (int64_t)mcap, (const uint8_t *)fnames_use,
                                             (int64_t)(fcnt * 64u), (int64_t)fcnt, (int64_t)fcnt);
    free(fnames_heap);
    uint8_t *resp = NULL; size_t rlen = 0u; AdmMvCur cur;
    st = engine_send_admq_crc(oc->shell, oc->eh, msg, pre, false, &resp, &rlen, &cur);
    if (msg != sbuf) free(msg);
    if (st != ADM_OK) return st;

    oc->max_log_seq = oc->active_log_seq;
    size_t max_rounds = 17u;
    uint32_t prev_susp = UINT32_MAX;
    for (size_t round = 0u; round < max_rounds; round++) {
        int64_t iv[9] = {0};
        int64_t ir = adm_s_parse_inspect_hdr(cur.p, (int64_t)cur.len, (round == 0u) ? 0 : 1, iv);
        if (ir == 0) { free(resp); return ADM_ERR_BAD_RECORD; }
        if (round == 0u && iv[2] > 0) {
            int32_t ost = obs_set_add_mv_list(&oc->open_obs, &cur, iv[3], iv[2], true);
            if (ost != ADM_OK) { free(resp); return ost; }
        }
        if (iv[0] > oc->max_log_seq) oc->max_log_seq = iv[0];
        if (iv[1] > oc->max_ckpt_id) oc->max_ckpt_id = iv[1];
        oc->req_cnt = (uint32_t)iv[4];
        if (ir == -2) { free(resp); return ADM_ERR_CAPACITY_EXCEEDED; }
        if (oc->req_cnt > oc->req_files_cap) {
            char (*nr)[64] = (char (*)[64])realloc(oc->req_files, (size_t)oc->req_cnt * 64u);
            if (nr == NULL) { free(resp); return ADM_ERR_CAPACITY_EXCEEDED; }
            oc->req_files = nr; oc->req_files_cap = oc->req_cnt;
        }
        if (oc->req_cnt > 0u && adm_s_mv_copy_cstr_list(cur.p, (int64_t)cur.len, iv[5], iv[4],
                                                        (uint8_t *)oc->req_files, (int64_t)((size_t)oc->req_cnt * 64u)) < 0) {
            free(resp); return ADM_ERR_BAD_RECORD;
        }
        uint32_t susp_cnt = (uint32_t)iv[6];
        if (susp_cnt == 0u) {
            if (iv[8] >= 0) oc->inspect_has_more = (iv[8] != 0);
            free(resp);
            return ADM_OK;
        }
        int64_t rv[4] = { (int64_t)round, (int64_t)max_rounds, (int64_t)susp_cnt, (int64_t)prev_susp }, ro[2] = {0};
        if (adm_s_open_flow_plan(2, NULL, 0, rv, ro) < 0) { free(resp); return ADM_ERR_CORRUPT; }
        max_rounds = (size_t)ro[0]; prev_susp = susp_cnt;
        char susp_names[32][64];
        uint32_t take = (uint32_t)ro[1];
        if (adm_s_mv_copy_cstr_list(cur.p, (int64_t)cur.len, iv[7], (int64_t)take,
                                    (uint8_t *)susp_names, (int64_t)sizeof(susp_names)) < 0) {
            free(resp); return ADM_ERR_BAD_RECORD;
        }
        free(resp); resp = NULL;
        st = open_inspect_suspect_batch(oc, susp_names, take, fcnt, &resp, &rlen, &cur);
        if (st != ADM_OK) return st;
    }
    free(resp);
    return ADM_ERR_CORRUPT;
}

/* Send one adm_s_load_walk OP-LOAD-CHUNK request rq = {3, off, n, src, tot} (walker-validated: 1 <= n <= 1 MiB,
 * off + n <= tot, src 2 only over the tot-byte buf): n bytes of buf at off, or read from the file (src 1, short reads
 * re-framed). *msg (1 MiB + name scratch) is allocated on first use; *sent gets the framed byte count. */
static int32_t open_send_load_chunk(AdmOpenCtx *oc, const char *fname, const int64_t *rq, const uint8_t *buf,
                                    uint8_t **msg, size_t *sent) {
    size_t flen = strlen(fname), mcap = ADM_LOAD_CHUNK_BYTES + flen + 64u, want = (size_t)rq[2];
    int64_t lv[4] = { rq[1], rq[4], rq[2], 0 };
    if (*msg == NULL && (*msg = (uint8_t *)malloc(mcap)) == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    int64_t pre = adm_s_admq_blob_frame(*msg, (int64_t)mcap, 1, lv, (const uint8_t *)fname, (int64_t)flen);
    if (pre < 17) return ADM_ERR_CAPACITY_EXCEEDED;
    *sent = want;
    if (rq[3] == 2) {
        memcpy(*msg + (size_t)lv[3], buf + (size_t)rq[1], want);
    } else {
        int32_t st = (int32_t)adm_store_handle_read_file(oc->h, fname, (uint64_t)rq[1], *msg + (size_t)lv[3], want,
                                                         sent);
        if (st != ADM_OK || *sent == 0u) return (st != ADM_OK) ? st : ADM_ERR_CORRUPT;
        if (*sent != want) {
            lv[2] = (int64_t)*sent;
            pre = adm_s_admq_blob_frame(*msg, (int64_t)mcap, 1, lv, (const uint8_t *)fname, (int64_t)flen);
        }
    }
    uint8_t *resp = NULL; size_t rlen = 0u; AdmMvCur cur;
    int32_t st = engine_send_admq_crc(oc->shell, oc->eh, *msg, pre, oc->db->sealed, &resp, &rlen, &cur);
    if (st == ADM_OK) free(resp);
    return st;
}

/* Shared host mmap attach + mapped_segs recording + unpin/revoke-on-OOM helper for open and checkpoint. */
static int32_t db_attach_mapped_seg_locked(AdmShell *sh, AdmDbHandle *db, AdmStoreHandle *h, int64_t eh,
                                           const char *fname, uint64_t map_len, int seg_kind,
                                           bool is_ckpt, bool *did_mmap) {
    if (did_mmap != NULL) *did_mmap = false;
    ExtMapAttachArg marg = {
        .store_h = h, .engine_handle = eh, .seg_name = fname, .expected_len = map_len,
        .seg_kind = seg_kind, .owner_tag = db->db_incarnation_tag, .is_ckpt_attach = is_ckpt
    };
    int64_t mrc = 0;
    int32_t est = shell_call_ext(sh, ext_cb_map_register_attach, &marg, &mrc);
    int64_t av[6] = { 1, est, marg.out_status, sh->trapped, marg.out_slot_tok, is_ckpt };
    int64_t ar = adm_s_core_lifecycle_plan(2, av, NULL);
    if (ar <= 0) return (int32_t)ar;
    if (!db_record_mapped_seg(db, fname, marg.out_slot_tok)) {
        ExtRevokeOneArg rarg = { marg.out_slot_tok }; int64_t rrc = -1;
        if (shell_call_ext(sh, ext_cb_unpin_and_revoke, &rarg, &rrc) != ADM_OK || rrc != 0) { db_mark_unmap_quar(h, &sh->store); return ADM_ERR_UNMAP_FAILED; }
        return ADM_ERR_CAPACITY_EXCEEDED;
    }
    if (!is_ckpt && marg.out_adapt_base != NULL) { db->lazy_adapt_base = marg.out_adapt_base; db->lazy_adapt_len = marg.out_adapt_len; db->lazy_adapt_reads = 0u; }
    if (did_mmap != NULL) *did_mmap = true;
    return ADM_OK;
}

/* Load one engine file: adm_s_load_walk (adm_core_s.aln) owns the host mmap / 4 KiB small-read / size / chunk-stream /
 * sealed-open / read / unseal plan and re-validates every request; C performs each store, seal, or engine call.
 * k == 2 means host-mapped or fully streamed; k == 0 frames the buffered bytes as one inline OP-LOAD. */
static int32_t open_phase_load_one(AdmOpenCtx *oc, const char *fname, bool do_fin, bool *any_non_inline) {
    AdmDbHandle *db = oc->db;
    int64_t fk = (strncmp(fname, "log-", 4u) == 0) ? 1 : 0, skind = 0;
    uint64_t exp_len = 0u, fsz = 0u;
    if (fk == 0) seal_lookup_seg_meta(oc, fname, &skind, &exp_len);
    int64_t lp_in[4] = { db->sealed ? 1 : 0, fk, skind, (int64_t)db->manifest_feat_flags }, lp_out[2] = {0};
    (void)adm_s_core_policy(4, lp_in, lp_out);
    int64_t om[5] = { fk, db->mmap_active, db->sealed,
                      (int64_t)atomic_load_explicit(&db->mapped_seg_count, memory_order_relaxed), skind };
    bool want_random = false, did_mmap = false;
#ifdef ADM_ENABLE_TEST_HOOKS
    const char *env = getenv("ADM_BENCH_MADV_RANDOM");
    want_random = (skind == ADM_SEG_KIND_ROWS && env != NULL && env[0] == '1');
#endif
    int sk = (int)skind | ((lp_out[0] != 0) ? ADM_MMAP_FLAG_V2_CAP : 0) | (want_random ? ADM_MMAP_FLAG_RANDOM : 0);
    int64_t ws[14] = { 0, fk | (db->sealed ? 2 : 0) | ((adm_s_core_op_guard(3, om, NULL) != 0) ? 4 : 0),
                       (int64_t)exp_len, lp_out[1], skind }, rq[5] = { 0 }, rc = 0, k = 0;
    uint8_t small_buf[4096], *fbuf = NULL, *cmsg = NULL, smsg[4224], *resp = NULL;
    size_t got = 0u, rlen = 0u, sent = 0u;
    while ((k = adm_s_load_walk(ws, rc, rq)) == 1) {
        if (rq[0] == 0) {
            rc = (int64_t)adm_store_handle_file_size(oc->h, fname, &fsz);
        } else if (rq[0] == 1) {
            rc = db_attach_mapped_seg_locked(oc->shell, db, oc->h, oc->eh, fname, (uint64_t)rq[1], sk, false,
                                             &did_mmap);
            if (rc == ADM_OK && did_mmap) rc = 1;
        } else if (rq[0] == 2) {
            rc = (int64_t)adm_store_handle_read_small_ro(oc->h, fname, (uint64_t)lp_out[1], small_buf,
                                                         sizeof(small_buf), &fsz, &got);
            if (rc == ADM_OK) fbuf = small_buf;
        } else if (rq[0] == 3) {
            rc = open_send_load_chunk(oc, fname, rq, fbuf, &cmsg, &sent);
            ws[12] = (int64_t)sent;
        } else if (rq[0] == 4) {
            rc = seal_open_segment_from_file(oc->shell, oc->h, db->seal_kr, skind, fname, fsz, false, &fbuf, &got);
            if (rc == ADM_OK && adm_s_admq_check_op(fbuf, (int64_t)got, 2, 0, 0) == 0) rc = ADM_ERR_CORRUPT;
        } else if (rq[0] == 5) {
            fbuf = (rq[1] == 1) ? small_buf : (uint8_t *)malloc((size_t)(fsz > 0u ? fsz : 1u));
            rc = (fbuf == NULL) ? ADM_ERR_CAPACITY_EXCEEDED
                                : (int64_t)adm_store_handle_read_file(oc->h, fname, 0u, fbuf, (size_t)fsz, &got);
        } else { /* op 6: open_unseal_log_buf always consumes (frees) the heap ciphertext. */
            int64_t lv[3] = { eng_name(2, fname), (int64_t)oc->seal_cut_lsn, (int64_t)oc->seal_durable_frontier };
            uint8_t *ct = fbuf;
            fbuf = NULL;
            rc = open_unseal_log_buf(oc, lv, (int64_t)db->seal_log_count, ct, got, got + 4096u, &fbuf, &got);
        }
        ws[5] = (int64_t)fsz; ws[6] = (int64_t)got;
    }
    int32_t st = (k < 0) ? (int32_t)k : ADM_OK;
    if (k == 2) *any_non_inline = true;
    if (k == 0 && fk == 1 && eng_name(2, fname) == oc->active_log_seq) oc->loaded_active_log_size = (uint64_t)got;
    size_t flen = strlen(fname), mcap = 45u + flen + got;
    uint8_t *msg = (k != 0) ? NULL : (mcap <= sizeof(smsg)) ? smsg : (uint8_t *)malloc(mcap);
    if (msg != NULL) {
        int64_t lv[4] = { fk, (int64_t)got, do_fin ? 1 : 0, 0 };
        int64_t pre = adm_s_admq_blob_frame(msg, (int64_t)mcap, 2, lv, (const uint8_t *)fname, (int64_t)flen);
        if (pre >= 17 && got > 0u) memcpy(msg + (size_t)lv[3], fbuf, got);
        AdmMvCur cur;
        st = engine_send_admq_crc(oc->shell, oc->eh, msg, pre, db->sealed, &resp, &rlen, &cur);
        if (msg != smsg) free(msg);
        if (st == ADM_OK) {
            if (do_fin) {
                *any_non_inline = false; int64_t flsn = 0;
                if (adm_s_parse_pub_or_load(cur.p, (int64_t)cur.len, 1, &flsn) != 0) oc->loaded_final_lsn = (uint64_t)flsn;
            }
            free(resp);
        }
    } else if (k == 0) st = ADM_ERR_CAPACITY_EXCEEDED;
    free(cmsg);
    if (db->sealed && fbuf != NULL) adm_seal_wipe_bytes(fbuf, got);
    if (fbuf != small_buf) free(fbuf);
    return st;
}

static void db_set_active_log_fields(AdmDbHandle *db, uint64_t seq, uint64_t next_seq, const char *opt_name, bool set_store) {
    db->active_log_seq = seq; db->next_log_seq = next_seq;
    if (opt_name != NULL) snprintf(db->active_log_name, sizeof(db->active_log_name), "%s", opt_name);
    else (void)adm_s_fmt_log_name((int64_t)seq, (uint8_t *)db->active_log_name, (int64_t)sizeof(db->active_log_name));
    if (set_store) adm_store_handle_set_active_log(&db->store_h, seq);
}

static int32_t open_phase_end(AdmOpenCtx *oc, int32_t require_writable) {
    AdmDbHandle *db = oc->db;
    AdmStoreHandle *h = oc->h;
    uint64_t next_seq = (oc->max_log_seq > 0) ? ((uint64_t)oc->max_log_seq + 1u) : 2u;
    int64_t df_fl = (h->writable ? 1 : 0) | (db->sealed ? 2 : 0) | (oc->shell->use_r1_direct ? 4 : 0) |
                    (h->was_unstable ? 8 : 0) | (h->stable_valid ? 16 : 0) | (h->had_diff_boot_wf ? 32 : 0) |
                    (h->had_garbage_eds ? 64 : 0) | (oc->inspect_has_more ? 128 : 0);
    int64_t df_v[9] = { (int64_t)oc->open_obs.cnt, (int64_t)db->manifest_gen, (int64_t)oc->sel_logs_cnt,
                        oc->sel_cut_lsn, (int64_t)next_seq, oc->sel_df_lsn, (int64_t)oc->loaded_final_lsn,
                        oc->sel_log0_first_lsn, (int64_t)oc->loaded_active_log_size };
    bool can_defer = adm_s_open_can_defer(df_fl, df_v) != 0;
    uint8_t *resp = NULL; size_t rlen = 0u; AdmMvCur cur;
    int32_t st = ADM_OK;
    if (can_defer) {
        int64_t ov[3] = { (int64_t)next_seq, 1, 0 };
        st = engine_send_enc_op(oc->shell, oc->eh, ADM_OP_OPEN_END, 1, ov, NULL, 0u, &resp, &rlen, &cur);
        if (st == ADM_ERR_BUSY) can_defer = false; else if (st != ADM_OK) return st;
    }
    if (!can_defer) {
        uint8_t nsalt[8] = {0u};
        if (h->writable && (st = adm_shell_random_bytes(nsalt, sizeof(nsalt))) != ADM_OK) return st;
        int64_t ov[3] = { (int64_t)next_seq, 0, 0 };
        if ((st = engine_send_enc_op(oc->shell, oc->eh, ADM_OP_OPEN_END, 1, ov, nsalt, sizeof(nsalt), &resp, &rlen, &cur)) != ADM_OK) return st;
    }

    int64_t ev[10] = {0}, oseq = 0;
    if (adm_s_parse_open_end_resp(cur.p, (int64_t)cur.len, ev) == 0) { free(resp); return ADM_ERR_BAD_RECORD; }
    const uint8_t *mb = cur.p + (size_t)ev[3], *lname = cur.p + (size_t)ev[5], *lhdr = cur.p + (size_t)ev[7];
    size_t mb_n = (size_t)ev[4], lname_n = (size_t)ev[6], lhdr_n = (size_t)ev[8];
    int64_t oev[8] = { 0, ev[0], ev[1], ev[9], ev[2], (int64_t)mb_n, h->writable ? 1 : 0, can_defer ? 1 : 0 };
    int64_t oer = adm_s_open_flow_plan(3, lname, (int64_t)lname_n, oev, &oseq);
    if (oer < 0) { free(resp); return (int32_t)oer; }
    uint64_t aseq = (oc->active_log_seq > 0) ? (uint64_t)oc->active_log_seq : 1u;

    if (oer == 2) {
        db->open_end_deferred = true; db->def_next_log_seq = next_seq;
        db_set_active_log_fields(db, aseq, next_seq + 1u, NULL, false);
        free(resp);
    } else if (oer == 1) {
        char lstr[64]; AdmSlotHeader shdr;
        if (adm_s_eng_name(0, lname, (int64_t)lname_n, (uint8_t *)lstr, (int64_t)sizeof(lstr)) != 1 ||
            adm_admn_slot_header(mb, mb_n, &shdr) != ADM_OK) { free(resp); return ADM_ERR_BAD_RECORD; }
        db->dur_mode = (int32_t)h->dur_mode;
        st = (int32_t)adm_store_handle_prepare_mutation(h);
        if (st == ADM_OK) st = rotate_write_log_and_manifest_locked(db, (uint64_t)oseq, lstr, lhdr, lhdr_n, mb, (int)ev[2]);
        free(resp);
        if (st != ADM_OK) return st;
        if ((st = engine_send_small(oc->shell, oc->eh, ADM_OP_MANIFEST_PUBLISHED, 1, (int64_t)shdr.generation, 0, &resp, &rlen, &cur)) != ADM_OK) return st;
        int64_t pv[2] = {0};
        if (adm_s_parse_pub_or_load(cur.p, (int64_t)cur.len, 0, pv) != 0) (void)obs_set_add_mv_list(&oc->open_obs, &cur, pv[1], pv[0], false);
        free(resp);
        db->manifest_gen = shdr.generation;
        db_set_active_log_fields(db, (uint64_t)oseq, (uint64_t)oseq + 1u, lstr, true);
        if (oc->open_obs.cnt > 0u || oc->inspect_has_more) {
            uint64_t deleted_bytes = 0u; bool any_del_failed = false;
            for (uint32_t i = 0u; i < oc->open_obs.cnt; i++) db_delete_or_retry_obsolete(db, oc->open_obs.items[i], strlen(oc->open_obs.items[i]), &deleted_bytes, &any_del_failed);
            oc->inspect_has_more = oc->inspect_has_more || any_del_failed;
            if ((st = engine_send_small(oc->shell, oc->eh, ADM_OP_MAINTAIN, 3, (int64_t)deleted_bytes, oc->inspect_has_more ? 1 : 0, &resp, &rlen, &cur)) != ADM_OK) return st;
            free(resp);
        }
    } else {
        free(resp);
        db_set_active_log_fields(db, aseq, aseq + 1u, NULL, false);
    }

    db->dur_mode = (int32_t)h->dur_mode;
    db->appended_lsn = db->flushed_lsn = oc->loaded_final_lsn;
    db->next_ckpt_id = (oc->max_ckpt_id > 0) ? ((uint64_t)oc->max_ckpt_id + 1u) : 1u;
    db->has_more_obsolete = oc->inspect_has_more;
    h->writable = h->writable && (ev[0] != 0); h->dur_degraded = (ev[1] != 0);
    if (require_writable && !h->writable) return ADM_ERR_DURABILITY_UNAVAILABLE;
    if (h->writable && (ev[9] != 0)) {
        uint8_t fence_resp[4096]; size_t fence_rlen = 0u;
        atomic_store_explicit(&db->ckpt_in_flight, true, memory_order_release);
        pthread_mutex_lock(&db->op_mu);
        st = db_maintain_checkpoint_locked(db, fence_resp, sizeof(fence_resp), &fence_rlen);
        clear_pending_pump_resp(db);
        pthread_mutex_unlock(&db->op_mu);
        atomic_store_explicit(&db->ckpt_in_flight, false, memory_order_release);
        if (st != ADM_OK) return st;
    }
    return ADM_OK;
}

static int32_t open_teardown_db(AdmDbHandle *db, int32_t st, bool revoke_maps) {
    AdmShell *shell = db->shell;
    (void)seal_cleanup_db_handle(db);
    if (db->engine_handle > 0) (void)shell_call_cmd(shell, ADM_CMD_CLOSE, db->engine_handle, NULL, 0, false, NULL);
    if (revoke_maps && ext_db_force_revoke_all(db) == ADM_ERR_UNMAP_FAILED) st = ADM_ERR_UNMAP_FAILED;
    adm_store_handle_close(&db->store_h);
    admit_release(shell, 1u, db->reserved_bytes);
    pthread_mutex_destroy(&db->op_mu);
    db_free_dyn_tables(db);
    free(db);
    return st;
}

static int32_t open_phase_begin_and_load(AdmOpenCtx *oc, int32_t require_writable, const AdmOpenOpts *open_opts,
                                         int32_t open_verify, int32_t seg_format_override) {
    AdmShell *shell = oc->shell;
    AdmDbHandle *db = oc->db;
    uint8_t adp_cls = (oc->h->dur_mode == ADM_DUR_MODE_NONE) ? ADM_DUR_CLASS_NONE : adm_store_detect_class(&shell->store);
    uint64_t free_b = oc->h->writable ? adm_store_handle_free_space(oc->h) : 0u;
    if (free_b > ADM_U60_MAX) free_b = ADM_U60_MAX;
    if (db->db_incarnation_tag == 0u || db->db_incarnation_tag > (uint64_t)ADM_I61_MAX) return ADM_ERR_CAPACITY_EXCEEDED;
    int64_t bv[10] = { (oc->sel_sv >= 1) ? oc->sel_sv : 1, require_writable != 0 ? 1 : 0, oc->h->writable ? 1 : 0,
                       (int64_t)adp_cls, (int64_t)free_b, 0, (int64_t)db->db_incarnation_tag,
                       (int64_t)open_verify, (int64_t)seg_format_override, (open_verify != 0 || seg_format_override != 0) ? 1 : 0 };
    uint8_t *resp = NULL; size_t rlen = 0u; AdmMvCur cur;
    int32_t st = engine_send_enc_op(shell, oc->eh, ADM_OP_OPEN_BEGIN, 0, bv, NULL, 0u, &resp, &rlen, &cur);
    if (st != ADM_OK) return st;
    free(resp);

    if ((st = open_phase_inspect(oc)) != ADM_OK) return st;
    if (open_opts != NULL && open_opts->open_defs_mv != NULL && open_opts->open_defs_mv_len > 0u) {
        size_t dl = open_opts->open_defs_mv_len;
        if (dl > ADM_ADMQ_MAX_BYTES - 20u) return ADM_ERR_CAPACITY_EXCEEDED;
        uint8_t *dmsg = (uint8_t *)malloc(20u + dl);
        if (dmsg == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        (void)adm_s_admq_write_hdr(dmsg, (int64_t)(20u + dl), (int64_t)(20u + dl), (int64_t)ADM_OP_OPEN_DEFS);
        memcpy(dmsg + 16u, open_opts->open_defs_mv, dl);
        st = engine_send_admq_crc(shell, oc->eh, dmsg, (int64_t)(16u + dl), db->sealed, &resp, &rlen, &cur);
        free(dmsg);
        if (st != ADM_OK) return st;
        free(resp);
    }
    bool any_non_inline = false;
    for (uint32_t i = 0u; i < oc->req_cnt; i++) {
        if ((st = open_phase_load_one(oc, oc->req_files[i], (i + 1u == oc->req_cnt), &any_non_inline)) != ADM_OK) return st;
    }
    if (any_non_inline) {
        if ((st = engine_send_small(shell, oc->eh, ADM_OP_LOAD, 6, 0, 0, &resp, &rlen, &cur)) != ADM_OK) return st;
        int64_t flsn = 0;
        if (adm_s_parse_pub_or_load(cur.p, (int64_t)cur.len, 1, &flsn) != 0) oc->loaded_final_lsn = (uint64_t)flsn;
        free(resp);
    }
    free(oc->req_files); oc->req_files = NULL;
    adm_store_handle_discard_premmap(oc->h);
    return ADM_OK;
}

static int32_t adm_db_open_impl(AdmShell *shell, const char *db_name, int32_t require_writable,
                                const AdmSealKeyConfig *seal_cfg, const AdmOpenOpts *open_opts,
                                int32_t open_verify, int32_t seg_format_override,
                                AdmDbHandle **out_handle, int32_t *out_writable, int32_t *out_dur_degraded) {
    if (shell == NULL || db_name == NULL || out_handle == NULL) return ADM_ERR_BAD_ARG;
    int64_t op_in[8] = {
        (int64_t)open_verify, (int64_t)seg_format_override, seal_cfg != NULL ? 1 : 0,
        shell->use_r1_direct ? 1 : 0, (open_opts != NULL) ? (int64_t)open_opts->mmap_override : 0,
        atomic_load_explicit(&shell->mmap_enabled, memory_order_acquire) ? 1 : 0,
        (int64_t)shell->runtime_overhead_bytes, (int64_t)shell->bootstrap_allowance_bytes
    }, op_out[3] = {0};
    int64_t pol_r = adm_s_core_policy(3, op_in, op_out);
    if (pol_r == -1) return ADM_ERR_BAD_ARG;
    *out_handle = NULL;
    if (out_writable != NULL) *out_writable = 0;
    if (out_dur_degraded != NULL) *out_dur_degraded = 0;
    if (!shell_check_direct_owner(shell)) return ADM_ERR_LOCKED;
    if (!shell->thread_started) return ADM_ERR_UNSUPPORTED_PLATFORM;
    int32_t kst = seal_validate_key_cfg(shell, seal_cfg);
    if (kst != ADM_OK) return kst;
    if (pol_r != 0) return (int32_t)pol_r;
    uint64_t stage1 = (uint64_t)op_out[0];
    int32_t st = admit_reserve(shell, 1u, stage1, stage1, true);
    if (st != ADM_OK) return st;

    AdmDbHandle *db = (AdmDbHandle *)calloc(1u, sizeof(*db));
    if (db == NULL) { admit_release(shell, 1u, stage1); return ADM_ERR_CAPACITY_EXCEEDED; }
    pthread_mutexattr_t mattr;
    if (pthread_mutexattr_init(&mattr) != 0) { admit_release(shell, 1u, stage1); free(db); return ADM_ERR_IO; }
    pthread_mutexattr_settype(&mattr, PTHREAD_MUTEX_RECURSIVE);
    int mrc = pthread_mutex_init(&db->op_mu, &mattr);
    pthread_mutexattr_destroy(&mattr);
    if (mrc != 0) { admit_release(shell, 1u, stage1); free(db); return ADM_ERR_IO; }

    db->shell = shell; db->slot_reserved = true; db->reserved_bytes = stage1;
    db->db_incarnation_tag = atomic_fetch_add_explicit(&g_next_db_incarnation, 1u, memory_order_relaxed) + 1u;
    db->vec_import_seq = 1u; db->mmap_override = (open_opts != NULL) ? open_opts->mmap_override : 0;
    atomic_init(&db->mapped_seg_count, 0u); atomic_init(&db->ckpt_state, 0u); atomic_init(&db->ckpt_in_flight, false);
    db->open_verify = open_verify; db->seg_format = (int32_t)op_out[1]; db->mmap_active = op_out[2] != 0;
    atomic_init(&db->state, (int32_t)ADM_DB_LIVE);

    AdmStoreOpenOpts sopts = { .require_writable = (require_writable != 0), .read_only_requested = false };
    st = (int32_t)adm_store_open_edition_v2(&shell->store, db_name, &sopts,
                                            (seal_cfg == NULL && db->mmap_active && open_verify == ADM_OPEN_VERIFY_LAZY_BLOCK),
                                            &db->store_h);
    if (st == ADM_OK && unmap_quarantine_is_edition_blocked(db->store_h.enc_name, db->store_h.ed_id)) {
        if (require_writable != 0) { adm_store_handle_close(&db->store_h); st = ADM_ERR_UNMAP_FAILED; }
        else { db->store_h.writable = false; db->store_h.dur_degraded = true; }
    }
    if (st != ADM_OK) { admit_release(shell, 1u, stage1); pthread_mutex_destroy(&db->op_mu); free(db); return st; }

    int64_t eh = 0;
    st = shell_call_cmd(shell, ADM_CMD_OPEN, 0, NULL, 0, false, &eh);
    if (st != ADM_OK || eh < 1) return open_teardown_db(db, (st != ADM_OK) ? st : map_abi_error(eh), false);
    db->engine_handle = eh;

    int32_t prof_lvl = (shell->cached_profile_level >= 0) ? shell->cached_profile_level
                     : ((shell->ops.profile_level != NULL) ? (int32_t)shell->ops.profile_level() : -1);
    if (prof_lvl >= 3) {
        int64_t brc = 0; int32_t bst = ADM_OK;
        if (shell->use_r1_direct && shell->r1_vec_bind_inc != NULL) {
            ExtVecBindArg barg = { eh, (int64_t)db->db_incarnation_tag };
            bst = shell_call_ext(shell, ext_cb_vec_bind_inc, &barg, &brc);
            if (bst == ADM_OK && brc == 0) db->vec_api_supported = true;
            else if (bst != ADM_OK || brc != ADM_ABI_ERR_VEC_STUB) return open_teardown_db(db, (bst != ADM_OK) ? bst : map_abi_error(brc), false);
        } else if (!shell->use_r1_direct && shell->thread_started) {
            bst = shell_call_serve_vec(shell, ADM_CMD_VEC_BIND, eh, NULL, (int64_t)db->db_incarnation_tag, NULL, 0, 0, &brc);
            if (bst == ADM_OK && brc == 0) db->vec_api_supported = true;
            else if (bst != ADM_OK || brc != ADM_ABI_ERR_RANGE) return open_teardown_db(db, (bst != ADM_OK) ? bst : map_abi_error(brc), false);
        }
    }

    AdmOpenCtx oc = {
        .shell = shell, .db = db, .h = &db->store_h, .eh = eh, .stage1 = stage1,
        .sel_sv = 1, .active_log_seq = 1, .sel_cut_lsn = -1, .sel_df_lsn = -1, .sel_log0_first_lsn = -1
    };
    bool revoke_maps = false;
    st = open_phase_select(&oc, seal_cfg);
    if (st == ADM_OK) { revoke_maps = true; st = open_phase_begin_and_load(&oc, require_writable, open_opts, open_verify, seg_format_override); }
    if (st == ADM_OK) st = open_phase_end(&oc, require_writable);
    free(oc.req_files); free(oc.seal_ht); obs_set_free(&oc.open_obs);
    if (st != ADM_OK) return open_teardown_db(db, st, revoke_maps);

    pthread_mutex_lock(&shell->adm_mu);
    bool registered = adm_s_ptr_table_op((uint8_t *)shell->live_dbs, (int64_t)sizeof(shell->live_dbs), (int64_t)(uintptr_t)db, 1) >= 0;
    pthread_mutex_unlock(&shell->adm_mu);
    if (!registered) return open_teardown_db(db, ADM_ERR_CAPACITY_EXCEEDED, true);
    *out_handle = db;
    if (out_writable != NULL) *out_writable = oc.h->writable ? 1 : 0;
    if (out_dur_degraded != NULL) *out_dur_degraded = oc.h->dur_degraded ? 1 : 0;
    return ADM_OK;
}

int32_t adm_db_open(AdmShell *shell, const char *db_name, int32_t require_writable,
                    AdmDbHandle **out_handle, int32_t *out_writable, int32_t *out_dur_degraded) {
    return adm_db_open_impl(shell, db_name, require_writable, NULL, NULL, 0, 0, out_handle, out_writable, out_dur_degraded);
}
int32_t adm_db_open_with_opts(AdmShell *shell, const char *db_name, const AdmOpenOpts *opts,
                              AdmDbHandle **out_handle, int32_t *out_writable, int32_t *out_dur_degraded) {
    return adm_db_open_impl(shell, db_name, opts ? opts->require_writable : 0, NULL, opts, 0, 0, out_handle, out_writable, out_dur_degraded);
}
int32_t adm_db_open_with_opts2(AdmShell *shell, const char *db_name, const AdmOpenOptsV2 *opts,
                               AdmDbHandle **out_handle, int32_t *out_writable, int32_t *out_dur_degraded) {
    int64_t av[4] = { 0, opts ? (int64_t)opts->struct_size : 0, (int64_t)sizeof(AdmOpenOptsV2), opts ? (int64_t)opts->abi_version : 0 };
    if (opts == NULL || adm_s_core_lifecycle_plan(5, av, NULL) != 0) return ADM_ERR_BAD_ARG;
    AdmOpenOpts v1 = { opts->require_writable, opts->mmap_override, opts->open_defs_mv, opts->open_defs_mv_len };
    return adm_db_open_impl(shell, db_name, opts->require_writable, NULL, &v1, opts->open_verify, opts->seg_format_override, out_handle, out_writable, out_dur_degraded);
}
int32_t adm_db_open_sealed(AdmShell *shell, const char *db_name, int32_t require_writable,
                           const AdmSealKeyConfig *seal_cfg, AdmDbHandle **out_handle,
                           int32_t *out_writable, int32_t *out_dur_degraded) {
    return (seal_cfg == NULL) ? ADM_ERR_BAD_ARG
        : adm_db_open_impl(shell, db_name, require_writable, seal_cfg, NULL, 0, 0, out_handle, out_writable, out_dur_degraded);
}

int32_t adm_db_manifest_generation(AdmDbHandle *h, uint64_t *out_gen) {
    if (h == NULL || h->shell == NULL || out_gen == NULL) return ADM_ERR_BAD_ARG;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    pthread_mutex_lock(&h->op_mu);
    int32_t st = db_check_live(h);
    if (st == ADM_OK) *out_gen = h->manifest_gen;
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

/* --------------------------------------------------------------------------
 * Raw ADMQ/ADMR execution & non-wedging response read (H1 / H3 / Sol H4)
 * -------------------------------------------------------------------------- */

static int32_t deliver_pump_resp(AdmDbHandle *h, const uint8_t *src, size_t src_len,
                                 uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len);

/* Deliver a canonical 21-byte ADMR error reply (e.g. 914 STATUS-CORRUPT or 110 EngAdmitStorageFull) via
 * deliver_pump_resp so undersized buffers stash the reply in pending_pump_resp for adm_db_read_response. */
static int32_t deliver_admr_status_locked(AdmDbHandle *h, uint32_t status, uint8_t *resp_buf,
                                          size_t resp_cap, size_t *out_resp_len) {
    uint8_t msg[21];
    (void)adm_s_admq_enc_small(msg, (int64_t)sizeof(msg), (int64_t)status, 5, 0, 0);
    adm_put_le32(msg + 17u, adm_crc32c(msg, 17u));
    return deliver_pump_resp(h, msg, 21u, resp_buf, resp_cap, out_resp_len);
}

static int32_t decode_r1_read_rc(int64_t got, int64_t bias, int64_t short_thresh,
                                 size_t eff_cap, size_t min_len, size_t *out_len) {
    int64_t rv[5] = { got, bias, short_thresh, (int64_t)eff_cap, (int64_t)min_len }, olen = 0;
    int32_t st = (int32_t)adm_s_classify_abi_reply(0, rv, &olen);
    if (st == ADM_OK || st == ADM_ERR_CAPACITY_EXCEEDED) *out_len = (size_t)olen;
    return st;
}

static int32_t db_read_response_locked(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap,
                                       size_t *out_resp_len) {
    AdmShell *sh = h->shell;
    if (atomic_load_explicit(&h->state, memory_order_acquire) != (int32_t)ADM_DB_LIVE) return ADM_ERR_POISONED;
    if (!sh->thread_started || h->engine_handle < 1) return ADM_ERR_UNSUPPORTED_PLATFORM;
    if (h->pending_pump_resp != NULL) {
        *out_resp_len = h->pending_pump_len;
        if (h->pending_pump_len > resp_cap) return ADM_ERR_CAPACITY_EXCEEDED;
        if (resp_buf == NULL && h->pending_pump_len > 0u) return ADM_ERR_BAD_ARG;
        if (h->pending_pump_len > 0u) memcpy(resp_buf, h->pending_pump_resp, h->pending_pump_len);
        clear_pending_pump_resp(h);
        return ADM_OK;
    }
    size_t eff_cap = (resp_cap > ADM_ADMR_MAX_BYTES) ? ADM_ADMR_MAX_BYTES : resp_cap;
    int64_t got = 0;
    int32_t st = shell_call_cmd(sh, ADM_CMD_READ, h->engine_handle, resp_buf, (int64_t)eff_cap, false, &got);
    return (st != ADM_OK) ? st : decode_r1_read_rc(got, 0, -(int64_t)ADM_ADMP_MIN_BYTES + 1, eff_cap, 16u, out_resp_len);
}

static int32_t db_req_precheck(AdmDbHandle *h, const uint8_t *req_buf, size_t req_len, bool need_req,
                               uint8_t *resp_buf, size_t resp_cap, size_t *out_len) {
    int64_t v[8] = { (h != NULL && h->shell != NULL), need_req ? (req_buf != NULL) : 0, (int64_t)req_len,
                     (int64_t)ADM_ADMP_MIN_BYTES, (int64_t)ADM_ADMQ_MAX_BYTES, out_len != NULL,
                     resp_buf != NULL, (int64_t)resp_cap };
    if ((need_req && req_buf == NULL) || adm_s_core_op_guard(4, v, NULL) != 0) return ADM_ERR_BAD_ARG;
    *out_len = 0u;
    return shell_check_direct_owner(h->shell) ? ADM_OK : ADM_ERR_LOCKED;
}

int32_t adm_db_read_response(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len) {
    int32_t pst = db_req_precheck(h, NULL, 0u, false, resp_buf, resp_cap, out_resp_len);
    if (pst != ADM_OK) return pst;
    pthread_mutex_lock(&h->op_mu);
    int32_t st = db_read_response_locked(h, resp_buf, resp_cap, out_resp_len);
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

static bool adm_admq_v1_valid(const uint8_t *buf, size_t len, uint32_t *out_op) {
    if (buf == NULL || len < ADM_ADMP_MIN_BYTES || len > ADM_ADMQ_MAX_BYTES) { if (out_op != NULL) *out_op = 0u; return false; }
    int64_t op64 = 0;
    int64_t m = adm_s_admq_policy(0, buf, (int64_t)len, (int64_t)adm_crc32c(buf, len - 4u), &op64);
    if (out_op != NULL) *out_op = (uint32_t)op64;
    return m >= 0 && (m & 8) != 0;
}

static inline void db_maybe_promote_lazy_readahead(AdmDbHandle *h, bool immediate) {
    if (h == NULL || h->lazy_adapt_base == NULL || (!immediate && ++h->lazy_adapt_reads < 2u)) return;
#if defined(MADV_NORMAL)
    (void)madvise(h->lazy_adapt_base, h->lazy_adapt_len, MADV_NORMAL);
#endif
    h->lazy_adapt_base = NULL; h->lazy_adapt_len = 0u;
}

int32_t adm_db_exec_raw(AdmDbHandle *h, const uint8_t *req_buf, size_t req_len, uint8_t *resp_buf,
                        size_t resp_cap, size_t *out_resp_len) {
    int32_t pst = db_req_precheck(h, req_buf, req_len, true, resp_buf, resp_cap, out_resp_len);
    if (pst != ADM_OK) return pst;
    AdmShell *sh = h->shell;
    int64_t req_op64 = 0;
    int64_t pol = adm_s_admq_policy(sh->cached_profile_level, req_buf, (int64_t)req_len,
                                    (int64_t)adm_crc32c(req_buf, req_len - 4u), &req_op64);
    if (pol < 0 || (pol & 1) != 0) return ADM_ERR_BAD_ARG;
    uint32_t req_op = (uint32_t)req_op64;

    pthread_mutex_lock(&h->op_mu);
    int32_t st = db_check_live(h);
    if (st == ADM_OK && (pol & 2) != 0 && db_has_host_mapped_vec_locked(h)) st = ADM_ERR_BAD_ARG;
    if (st != ADM_OK) { pthread_mutex_unlock(&h->op_mu); return st; }
    if (req_op == 19u) db_maybe_promote_lazy_readahead(h, true);
    else if (req_op == 18u || req_op == 20u) db_maybe_promote_lazy_readahead(h, false);
    if (h->open_end_deferred && (pol & 4) != 0) {
        bool wrote_admr = false;
        st = db_ensure_materialized_admr_locked(h, resp_buf, resp_cap, out_resp_len, &wrote_admr);
        if (st != ADM_OK || wrote_admr) { pthread_mutex_unlock(&h->op_mu); return st; }
    }

    if (sh->use_r1_direct) {
        clear_pending_pump_resp(h);
        size_t eff_cap = (resp_cap > ADM_ADMR_MAX_BYTES) ? ADM_ADMR_MAX_BYTES : resp_cap;
        int64_t got = 0;
        st = shell_call_r1(sh, ADM_CMD_EXEC_READ, h->engine_handle, (void *)(uintptr_t)req_buf, (int64_t)req_len,
                           resp_buf, (int64_t)eff_cap, false, &got);
        pthread_mutex_unlock(&h->op_mu);
        return (st != ADM_OK) ? st : decode_r1_read_rc(got, ADM_ABI_SHORT_BUF_BIAS, -ADM_ABI_SHORT_BUF_BIAS, eff_cap, 16u, out_resp_len);
    }

    int64_t rlen = 0;
    st = shell_call_cmd(sh, ADM_CMD_EXEC, h->engine_handle, (void *)(uintptr_t)req_buf, (int64_t)req_len, false, &rlen);
    if (st == ADM_OK) {
        if (rlen < 0) st = map_abi_error(rlen);
        else if (rlen < 16 || rlen > (int64_t)ADM_ADMR_MAX_BYTES) st = ADM_ERR_BAD_RECORD;
        else { clear_pending_pump_resp(h); st = db_read_response_locked(h, resp_buf, resp_cap, out_resp_len); }
    }
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

/* Shared direct R1 read dispatch for adm_db_get_pk and adm_db_range_pk (inlined at -O2). */
static inline int32_t db_r1_direct_read(AdmDbHandle *h, int32_t cmd, int64_t a0, int64_t a1, int64_t a2,
                                        int64_t a3, bool immediate_promote, uint8_t *out_buf, size_t out_cap,
                                        size_t *out_len) {
    AdmShell *sh = h->shell;
    size_t eff_cap = (out_cap > ADM_ADMR_MAX_BYTES) ? ADM_ADMR_MAX_BYTES : out_cap;
    int64_t got = 0;
    if (sh->direct_caller_mode) {
        if (atomic_load_explicit(&h->state, memory_order_acquire) != (int32_t)ADM_DB_LIVE) return ADM_ERR_POISONED;
        if (h->engine_handle < 1) return ADM_ERR_UNSUPPORTED_PLATFORM;
        db_maybe_promote_lazy_readahead(h, immediate_promote);
        int32_t st = shell_exec_r1_inline(sh, cmd, h->engine_handle, NULL, 0,
                                          out_buf, (int64_t)eff_cap, a0, a1, a2, a3, &got);
        if (st != ADM_OK) return st;
    } else {
        pthread_mutex_lock(&h->op_mu);
        if (atomic_load_explicit(&h->state, memory_order_acquire) != (int32_t)ADM_DB_LIVE) {
            pthread_mutex_unlock(&h->op_mu); return ADM_ERR_POISONED;
        }
        bool fn_ok = (cmd == ADM_CMD_GET_PK) ? (sh->r1_get_pk != NULL) : (sh->r1_range_pk != NULL);
        if (!sh->thread_started || h->engine_handle < 1 || !sh->use_r1_direct || !fn_ok) {
            pthread_mutex_unlock(&h->op_mu); return ADM_ERR_UNSUPPORTED_PLATFORM;
        }
        db_maybe_promote_lazy_readahead(h, immediate_promote);
        pthread_mutex_lock(&sh->call_mu);
        if (atomic_load_explicit(&sh->r1_dead, memory_order_acquire) != 0u) {
            pthread_mutex_unlock(&sh->call_mu); pthread_mutex_unlock(&h->op_mu);
            return ADM_ERR_UNKNOWN_OUTCOME;
        }
        sh->q_op = cmd; sh->q_h = h->engine_handle;
        sh->q_arg0 = a0; sh->q_arg1 = a1; sh->q_arg2 = a2; sh->q_arg3 = a3;
        sh->q_dst = out_buf; sh->q_cap = (int64_t)eff_cap; sh->q_shutdown = false;
        int32_t rst = shell_r1_finish_rpc_locked(sh, true, &h->op_mu, &got);
        if (rst != ADM_OK) return rst;
    }
    return decode_r1_read_rc(got, ADM_ABI_SHORT_BUF_BIAS, -ADM_ABI_SHORT_BUF_BIAS, eff_cap, 0u, out_len);
}

/* Direct in-process point PK lookup (writes raw Mv [found, row-or-null] into out_buf[0..out_cap)). */
int32_t adm_db_get_pk(AdmDbHandle *h, int64_t tid, int64_t pk, uint8_t *out_buf, size_t out_cap,
                      size_t *out_len) {
    if (h == NULL || h->shell == NULL || out_len == NULL || (out_buf == NULL && out_cap > 0u) ||
        adm_s_pk_args_ok(tid, pk, 0, 0, 0) == 0) return ADM_ERR_BAD_ARG;
    *out_len = 0u;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    return db_r1_direct_read(h, ADM_CMD_GET_PK, tid, pk, 0, 0, false, out_buf, out_cap, out_len);
}

/* Direct in-process PK range scan (writes raw Mv [rows...] into out_buf[0..out_cap)). */
int32_t adm_db_range_pk(AdmDbHandle *h, int64_t tid, int64_t lo, int64_t hi, int64_t limit,
                        uint8_t *out_buf, size_t out_cap, size_t *out_len) {
    if (h == NULL || h->shell == NULL || out_len == NULL || (out_buf == NULL && out_cap > 0u) ||
        adm_s_pk_args_ok(tid, lo, hi, limit, 1) == 0) return ADM_ERR_BAD_ARG;
    *out_len = 0u;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    return db_r1_direct_read(h, ADM_CMD_RANGE_PK, tid, lo, hi, limit, true, out_buf, out_cap, out_len);
}

/* --------------------------------------------------------------------------
 * Durable Storage-Command Pump: write, flush, maintain checkpoint, sync step
 * -------------------------------------------------------------------------- */

static int32_t db_check_live(AdmDbHandle *h) {
    if (h == NULL || h->shell == NULL) return ADM_ERR_BAD_ARG;
    int64_t lv[7] = { 0, atomic_load_explicit(&h->state, memory_order_acquire), h->shell->thread_started, h->engine_handle, 1, 0, 0 };
    return (int32_t)adm_s_core_op_plan(5, NULL, 0, lv, NULL);
}

static void clear_pending_pump_resp(AdmDbHandle *h) {
    if (h->scratch_sensitive && h->pending_pump_resp != NULL && h->pending_pump_len > 0u) adm_seal_wipe_bytes(h->pending_pump_resp, h->pending_pump_len);
    free(h->pending_pump_resp); h->pending_pump_resp = NULL; h->pending_pump_len = 0u;
}

static int32_t deliver_pump_resp(AdmDbHandle *h, const uint8_t *src, size_t src_len,
                                 uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len) {
    clear_pending_pump_resp(h); *out_resp_len = src_len;
    if (src_len > resp_cap) {
        uint8_t *copy = (src_len > 0u) ? (uint8_t *)malloc(src_len) : NULL;
        if (copy != NULL) { memcpy(copy, src, src_len); h->pending_pump_resp = copy; h->pending_pump_len = src_len; }
        return ADM_ERR_CAPACITY_EXCEEDED;
    }
    if (resp_buf != NULL && src_len > 0u) memcpy(resp_buf, src, src_len);
    return ADM_OK;
}

static int32_t engine_exec_and_read_scratch(AdmDbHandle *db, const uint8_t *req, size_t req_len,
                                            uint8_t **out_buf, size_t *out_len) {
    return engine_exec_and_read_impl(db->shell, db, db->engine_handle, req, req_len, out_buf, out_len);
}

static void invoke_dur_lost_cb(AdmDbHandle *h, uint64_t from_lsn, uint64_t to_lsn) {
    if (h == NULL || h->shell == NULL || from_lsn > to_lsn) return;
    AdmShell *sh = h->shell;
    pthread_mutex_lock(&sh->adm_mu);
    AdmDurabilityLostFn cb = h->dur_lost_cb;
    void *ctx = h->dur_lost_ctx;
    if (cb != NULL) { h->dur_cb_inflight++; h->dur_cb_tid = pthread_self(); }
    pthread_mutex_unlock(&sh->adm_mu);
    if (cb != NULL) { cb(ctx, from_lsn, to_lsn); dur_cb_finish(sh, h); }
}

static int32_t send_raw_scratch(AdmDbHandle *h, const uint8_t *send_p, size_t send_n,
                                uint8_t **out_resp, size_t *out_len, uint32_t *out_status, AdmMvCur *out_cur) {
    uint8_t *resp = NULL; size_t rlen = 0u;
    int32_t st = engine_exec_and_read_scratch(h, send_p, send_n, &resp, &rlen);
    if (st != ADM_OK) return st;
    uint32_t admr_st = 999u;
    if (!parse_admr_header(resp, rlen, &admr_st, out_cur)) return ADM_ERR_BAD_RECORD;
    *out_resp = resp; *out_len = rlen; *out_status = admr_st;
    return ADM_OK;
}

static int32_t send_crc_scratch(AdmDbHandle *h, uint8_t *sbuf, int64_t n,
                                uint8_t **out_resp, size_t *out_len, uint32_t *out_status, AdmMvCur *out_cur) {
    if (n < 17) return ADM_ERR_CAPACITY_EXCEEDED;
    adm_put_le32(sbuf + (size_t)n, adm_crc32c(sbuf, (size_t)n));
    return send_raw_scratch(h, sbuf, (size_t)n + 4u, out_resp, out_len, out_status, out_cur);
}

static int32_t send_op_small_scratch(AdmDbHandle *h, uint32_t op, int64_t kind, int64_t a0, int64_t a1,
                                     uint8_t **out_resp, size_t *out_len, uint32_t *out_status, AdmMvCur *out_cur) {
    uint8_t sbuf[64];
    return send_crc_scratch(h, sbuf, adm_s_admq_enc_small(sbuf, (int64_t)sizeof(sbuf), (int64_t)op, kind, a0, a1), out_resp, out_len, out_status, out_cur);
}

static int32_t send_enc_op_scratch(AdmDbHandle *h, uint32_t op, int64_t mode, const int64_t *vals,
                                   const uint8_t *s, size_t slen, uint8_t **out_resp, size_t *out_len,
                                   uint32_t *out_status, AdmMvCur *out_cur) {
    uint8_t sbuf[256];
    return send_crc_scratch(h, sbuf, adm_s_admq_enc_op(sbuf, (int64_t)sizeof(sbuf), ((int64_t)op << 16) | mode, vals, s, (int64_t)slen), out_resp, out_len, out_status, out_cur);
}

/* Send one small ADMQ storage notification best-effort via scratch buffer, ignoring the ADMR reply. */
static void send_small_best_effort(AdmDbHandle *h, uint32_t op, int64_t kind, int64_t a0, int64_t a1) {
    uint8_t *tmp = NULL; size_t tlen = 0u; uint32_t st = 999u; AdmMvCur cur;
    (void)send_op_small_scratch(h, op, kind, a0, a1, &tmp, &tlen, &st, &cur);
}

static void notify_persist_failed(AdmDbHandle *h) {
    if (h == NULL || h->shell == NULL || h->engine_handle < 1) return;
    send_small_best_effort(h, ADM_OP_PERSIST_FAILED, 0, 0, 0);
}

/* Flush the active WAL and store the planned new flushed LSN (capped at cap_lsn) in *out_fl, or report the
 * (flushed, appended] loss (after OP-PERSIST-FAILED when notify) and return ADM_ERR_DURABILITY_LOST. */
static int32_t db_flush_active_log(AdmDbHandle *h, int64_t cap_lsn, bool notify, int64_t *out_fl) {
    uint64_t prev_fl = h->flushed_lsn, new_fl = prev_fl;
    if (adm_store_handle_flush_log(&h->store_h, h->active_log_seq, &new_fl) != ADM_OK) {
        if (notify) notify_persist_failed(h);
        if (prev_fl < h->appended_lsn) invoke_dur_lost_cb(h, prev_fl + 1u, h->appended_lsn);
        return ADM_ERR_DURABILITY_LOST;
    }
    int64_t dv1[7] = { 1, h->dur_mode, 0, 0, cap_lsn, (int64_t)prev_fl, (int64_t)new_fl };
    (void)adm_s_core_lifecycle_plan(1, dv1, out_fl);
    return ADM_OK;
}

/* Poison h (clearing a deferred open-end first when clear_deferred) and return rc. */
static int32_t db_poison_rc(AdmDbHandle *h, bool clear_deferred, int32_t rc) {
    if (clear_deferred) h->open_end_deferred = false;
    atomic_store_explicit(&h->state, (int32_t)ADM_DB_POISONED, memory_order_release);
    return rc;
}

static int32_t pump_seal_frame_alloc(AdmDbHandle *h, int64_t lsn, const uint8_t *frame_p, size_t frame_n,
                                     uint8_t **out_buf, size_t *out_len) {
    if (frame_n < 24u) return ADM_ERR_BAD_RECORD;
    int64_t pv[3] = { (int64_t)frame_n, (int64_t)adm_get_le32(frame_p), 0 }, po[3] = {0}, sfrc = 0;
    uint8_t *req = NULL, *dst = NULL;
    if (adm_s_seal_io_plan(2, pv, po) != 0) return ADM_ERR_BAD_RECORD;
    if (!seal_alloc_pair((size_t)po[0], (size_t)po[1], &req, &dst)) return ADM_ERR_CAPACITY_EXCEEDED;
    memcpy(req + 8u, h->active_log_salt, ADM_SEAL_SALT_BYTES);
    int64_t meta[3] = { lsn, (int64_t)h->active_log_seq, (int64_t)h->active_log_offset };
    int32_t st = (adm_s_seal_pack_frame_req(frame_p, (int64_t)frame_n, meta, req, po[0]) == po[0])
        ? seal_call_buf(h->shell, 6, h->seal_kr, 0, 0, req, po[0], dst, po[1], &sfrc) : ADM_ERR_BAD_RECORD;
    adm_seal_wipe_bytes(req, (size_t)po[0]); free(req);
    if (st != ADM_OK) { free(dst); return st; }
    *out_buf = dst; *out_len = (size_t)sfrc; return ADM_OK;
}

static int32_t pump_append_and_flush_lsn(AdmDbHandle *h, int64_t lsn, const uint8_t *frame_p,
                                         size_t frame_n, bool flush_before_publish,
                                         bool explicit_flush, uint8_t **out_pub_resp,
                                         size_t *out_pub_len) {
    if (lsn < 1 || frame_p == NULL || frame_n == 0u) return ADM_ERR_BAD_RECORD;
    const uint8_t *write_ptr = frame_p; size_t write_len = frame_n; uint8_t *sealed_frame = NULL;
    int32_t st = h->sealed ? pump_seal_frame_alloc(h, lsn, frame_p, frame_n, &sealed_frame, &write_len) : ADM_OK;
    if (st == ADM_OK && sealed_frame != NULL) write_ptr = sealed_frame;
    if (st == ADM_OK) st = (int32_t)adm_store_handle_append_log(&h->store_h, h->active_log_seq, (uint64_t)lsn, write_ptr, write_len);
    free(sealed_frame);
    if (st != ADM_OK) {
        notify_persist_failed(h);
        if (h->dur_mode != (int32_t)ADM_DUR_MODE_NONE && h->flushed_lsn < h->appended_lsn) invoke_dur_lost_cb(h, h->flushed_lsn + 1u, h->appended_lsn);
        return st;
    }
    if (h->sealed) h->active_log_offset += (uint64_t)write_len;
    if ((uint64_t)lsn > h->appended_lsn) h->appended_lsn = (uint64_t)lsn;

    uint8_t *pub_resp = NULL; size_t pub_len = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
    st = send_op_small_scratch(h, ADM_OP_PERSISTED, 1, lsn, 0, &pub_resp, &pub_len, &admr_st, &cur);
    if (st != ADM_OK) return st;
    int64_t dv0[7] = { 0, h->dur_mode, flush_before_publish, explicit_flush, lsn, (int64_t)h->flushed_lsn, 0 };
    if (admr_st == ADM_ADMR_STATUS_OK && adm_s_core_lifecycle_plan(1, dv0, NULL) != 0) {
        int64_t nfl = 0;
        if ((st = db_flush_active_log(h, lsn, true, &nfl)) != ADM_OK) return st;
        st = send_op_small_scratch(h, ADM_OP_FLUSHED, 1, lsn, 0, &pub_resp, &pub_len, &admr_st, &cur);
        if (st != ADM_OK) return st;
        if (admr_st == ADM_ADMR_STATUS_OK) h->flushed_lsn = (uint64_t)nfl;
    }
    if (admr_st != ADM_ADMR_STATUS_OK && out_pub_resp != NULL && out_pub_len != NULL) { /* PERSISTED/FLUSHED refusal */
        *out_pub_resp = pub_resp; *out_pub_len = pub_len; return ADM_OK;
    }
    if (admr_st != ADM_ADMR_STATUS_OK) return map_admr_status(admr_st);
    if (out_pub_resp != NULL) *out_pub_resp = pub_resp;
    if (out_pub_len != NULL) *out_pub_len = pub_len;
    return ADM_OK;
}

static int32_t db_flush_locked(AdmDbHandle *h, uint64_t *out_flushed_lsn);

/* True iff the active WAL file is at or past the 8 MiB rotation threshold (avoids rotating on small-WAL
 * storage-reserve status 109 refusals). */
static bool active_log_needs_rotation(AdmDbHandle *h) {
    if (h == NULL || !h->store_h.writable) return false;
    if (h->sealed && h->active_log_offset >= (uint64_t)8u * 1024u * 1024u) return true;
    uint64_t lsz = 0u;
    return adm_store_handle_file_size(&h->store_h, h->active_log_name, &lsz) == ADM_OK && lsz >= (uint64_t)8u * 1024u * 1024u;
}

/* Send OP-MANIFEST-FAILED(gen) best-effort via scratch buffer (caller holds h->op_mu). */
static void db_send_manifest_failed_locked(AdmDbHandle *h, int64_t gen) {
    send_small_best_effort(h, ADM_OP_MANIFEST_FAILED, 1, gen, 0);
}

/* Delete obsolete files returned by OP-MANIFEST-PUBLISHED ([obsolete_files_list]) and report action 5 credit. */
static void db_drain_pub_obsolete_locked(AdmDbHandle *h, AdmMvCur *cur, bool retry_prev) {
    int64_t pv[2] = {0};
    if (adm_s_parse_pub_or_load(cur->p, (int64_t)cur->len, 0, pv) == 0) return;
    int64_t obs_cnt = pv[0], pos = pv[1];
    uint64_t deleted_bytes = 0u;
    if (obs_cnt == 0 && (!retry_prev || (h->retry_obs.cnt == 0u && !h->has_more_obsolete))) return;
    bool any_del_failed = false;
    if (retry_prev) db_retry_pending_obsolete(h, &deleted_bytes, &any_del_failed);
    char nm[64];
    for (int64_t i = 0, n = 0; i < obs_cnt &&
         (n = adm_s_obs_name(1, cur->p, (int64_t)cur->len, NULL, 0, (uint8_t *)nm, 64, &pos)) >= 0; i++)
        db_delete_or_retry_obsolete(h, nm, (size_t)n, &deleted_bytes, &any_del_failed);
    if (obs_cnt > 0 || h->has_more_obsolete || deleted_bytes > 0u || (retry_prev && h->retry_obs.cnt > 0u)) {
        bool still_more = any_del_failed || (h->retry_obs.cnt > 0u);
        h->has_more_obsolete = still_more;
        send_small_best_effort(h, ADM_OP_MAINTAIN, 3, (int64_t)deleted_bytes, still_more ? 1 : 0);
    }
}

/* Materialize a deferred handle for ADMR-returning callers, delivering exact engine ADMR status 914 or 110
 * via deliver_pump_resp (stashing in pending_pump_resp when resp_cap < 21 for adm_db_read_response). */
static int32_t db_ensure_materialized_admr_locked(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap,
                                                  size_t *out_resp_len, bool *out_wrote_admr) {
    *out_wrote_admr = false;
    uint32_t mat_admr_st = 0u;
    int32_t st = db_ensure_writable_materialized_locked(h, &mat_admr_st);
    if (st != ADM_OK && (mat_admr_st == ADM_ADMR_STATUS_CORRUPT || mat_admr_st == ADM_ADMR_STATUS_STORAGE_FULL)) {
        *out_wrote_admr = true;
        return deliver_admr_status_locked(h, mat_admr_st, resp_buf, resp_cap, out_resp_len);
    }
    return st;
}

static int32_t db_publish_rotated_log_locked(AdmDbHandle *h, uint64_t next_seq, const char *lstr,
                                             int64_t mgen, bool retry_obs, bool respect_fatal) {
    uint8_t *rresp = NULL; size_t rrlen = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
    int32_t st = send_op_small_scratch(h, ADM_OP_MANIFEST_PUBLISHED, 1, mgen, 0, &rresp, &rrlen, &admr_st, &cur);
    if (st != ADM_OK || admr_st != ADM_ADMR_STATUS_OK) {
        int32_t pst = (st != ADM_OK) ? st : map_admr_status(admr_st);
        return (!respect_fatal || !adm_s_rotate_err_is_fatal((int64_t)pst))
            ? db_poison_rc(h, true, respect_fatal ? ADM_ERR_POISONED : pst) : pst;
    }
    h->manifest_gen = (uint64_t)mgen;
    db_set_active_log_fields(h, next_seq, (h->next_log_seq <= next_seq) ? next_seq + 1u : h->next_log_seq, lstr, true);
    h->open_end_deferred = false;
    db_drain_pub_obsolete_locked(h, &cur, retry_obs);
    return ADM_OK;
}

/* Materialize a deferred clean writable open-end atomically before the very first mutation on h.
 * Caller MUST hold h->op_mu. Refreshes live statvfs free-space and checks engine OP-OPEN-END (quarantine 914
 * and storage reserve 110) BEFORE invoking prepare_mutation so rejected handles execute zero disk I/O. */
static int32_t db_ensure_writable_materialized_locked(AdmDbHandle *h, uint32_t *out_admr_st) {
    if (out_admr_st != NULL) *out_admr_st = 0u;
    if (h == NULL || !h->open_end_deferred) return ADM_OK;
    int32_t st = db_check_live(h);
    if (st != ADM_OK) return st;
    uint8_t nsalt[8], msg[96];
    if ((st = adm_shell_random_bytes(nsalt, sizeof(nsalt))) != ADM_OK) return st;
    uint64_t live_free_b = adm_store_handle_free_space(&h->store_h);
    if (live_free_b > ADM_U60_MAX) live_free_b = ADM_U60_MAX;
    int64_t ov[3] = { (int64_t)h->def_next_log_seq, 2, (int64_t)live_free_b };
    int64_t mn = adm_s_admq_enc_op(msg, (int64_t)sizeof(msg), ((int64_t)ADM_OP_OPEN_END << 16) | 1, ov, nsalt, (int64_t)sizeof(nsalt));
    if (mn < 17) return ADM_ERR_CAPACITY_EXCEEDED;
    adm_put_le32(msg + (size_t)mn, adm_crc32c(msg, (size_t)mn));
    uint8_t *resp = NULL; size_t rlen = 0u; uint32_t open_admr_st = 999u; AdmMvCur cur;
    if ((st = engine_exec_and_read_alloc(h->shell, h->engine_handle, msg, (size_t)mn + 4u, &resp, &rlen)) != ADM_OK) return st;
    if (!parse_admr_header(resp, rlen, &open_admr_st, &cur)) { free(resp); return ADM_ERR_BAD_RECORD; }
    if (open_admr_st != ADM_ADMR_STATUS_OK) { if (out_admr_st != NULL) *out_admr_st = open_admr_st; free(resp); return map_admr_status(open_admr_st); }

    int64_t ev[10] = {0}, mseq = 0;
    bool ok_ev = adm_s_parse_open_end_resp(cur.p, (int64_t)cur.len, ev) != 0;
    const uint8_t *mb = (ev[4] > 0) ? (cur.p + (size_t)ev[3]) : NULL;
    const uint8_t *lname = ok_ev ? (cur.p + (size_t)ev[5]) : NULL, *lhdr = ok_ev ? (cur.p + (size_t)ev[7]) : NULL;
    size_t mb_n = (size_t)ev[4], lname_n = ok_ev ? (size_t)ev[6] : 0u, lhdr_n = ok_ev ? (size_t)ev[8] : 0u;
    int64_t mv[8] = { 1, ev[0], ev[1], ok_ev ? ev[9] : 1, ev[2], (int64_t)mb_n, 1, 0 };
    int64_t mer = ok_ev ? adm_s_open_flow_plan(3, lname, (int64_t)lname_n, mv, &mseq) : (ev[1] != 0 ? ADM_ERR_DURABILITY_DEGRADED : ADM_ERR_BAD_RECORD);
    if (mer != 1) {
        AdmSlotHeader fhdr;
        bool has_fgen = (ev[0] != 0 && mb != NULL && mb_n == ADM_ADMN_SLOT_BYTES && adm_admn_slot_header(mb, mb_n, &fhdr) == ADM_OK);
        free(resp);
        if (has_fgen) db_send_manifest_failed_locked(h, (int64_t)fhdr.generation);
        return db_poison_rc(h, true, (mer == ADM_ERR_DURABILITY_DEGRADED) ? (int32_t)mer : ADM_ERR_BAD_RECORD);
    }
    char lstr[64]; AdmSlotHeader shdr;
    mseq = adm_s_eng_name(1, lname, (int64_t)lname_n, (uint8_t *)lstr, (int64_t)sizeof(lstr));
    if (mseq <= 0 || adm_admn_slot_header(mb, mb_n, &shdr) != ADM_OK) {
        free(resp); return db_poison_rc(h, true, ADM_ERR_BAD_RECORD);
    }
    st = (int32_t)adm_store_handle_prepare_mutation(&h->store_h);
    if (st == ADM_OK) st = rotate_write_log_and_manifest_locked(h, (uint64_t)mseq, lstr, lhdr, lhdr_n, mb, (int)ev[2]);
    free(resp);
    if (st != ADM_OK) { db_send_manifest_failed_locked(h, (int64_t)shdr.generation); return db_poison_rc(h, true, st); }
    return db_publish_rotated_log_locked(h, (uint64_t)mseq, lstr, (int64_t)shdr.generation, false, false);
}

static int32_t rotate_write_log_and_manifest_locked(AdmDbHandle *h, uint64_t next_seq, const char *lstr,
                                                    const uint8_t *lhdr_copy, size_t lhdr_n,
                                                    const uint8_t *mb_copy, int tslot) {
    bool do_flush = (h->dur_mode != (int32_t)ADM_DUR_MODE_NONE);
    if (!h->sealed) {
        int32_t st = (int32_t)adm_store_handle_write_file(&h->store_h, lstr, 0u, lhdr_copy, lhdr_n, true);
        if (st == ADM_OK && do_flush) st = (int32_t)adm_store_handle_flush_file(&h->store_h, lstr);
        if (st == ADM_OK) st = (int32_t)adm_store_handle_write_manifest_slot(&h->store_h, tslot, mb_copy, ADM_ADMN_SLOT_BYTES);
        return st;
    }
    uint64_t new_first_lsn = (lhdr_n >= ADM_ADML_HEADER_BYTES) ? adm_get_le64(lhdr_copy + 24u) : 1u;
    uint8_t new_lsalt[ADM_SEAL_SALT_BYTES], sealed_lhdr[ADM_ADME_LOG_HEADER_BYTES];
    int32_t st = seal_random_nonzero_salt(new_lsalt);
    if (st == ADM_OK) {
        int64_t lhrc = 0;
        st = seal_call_buf(h->shell, 4, h->seal_kr, (int64_t)next_seq, (int64_t)new_first_lsn,
                           new_lsalt, (int64_t)sizeof(new_lsalt), sealed_lhdr, sizeof(sealed_lhdr), &lhrc);
        if (st == ADM_OK && lhrc != (int64_t)ADM_ADME_LOG_HEADER_BYTES) st = ADM_ERR_CORRUPT;
    }
    if (st == ADM_OK) {
        uint8_t pairs[ADM_MAX_LOGS * 32u]; uint32_t scnt = 0u; uint8_t *sealed_mb = NULL;
        st = seal_build_manifest_salts_from_mb(h, mb_copy, next_seq, new_lsalt, pairs, &scnt);
        if (st == ADM_OK) st = seal_manifest_alloc(h->shell, h->seal_kr, mb_copy, pairs, scnt, &sealed_mb);
        if (st == ADM_OK) {
            st = (int32_t)adm_store_handle_write_file(&h->store_h, lstr, 0u, sealed_lhdr, sizeof(sealed_lhdr), true);
            if (st == ADM_OK && do_flush) st = (int32_t)adm_store_handle_flush_file(&h->store_h, lstr);
            if (st == ADM_OK) st = (int32_t)adm_store_handle_write_manifest_slot(&h->store_h, tslot, sealed_mb, ADM_ADMN_SLOT_BYTES);
            free(sealed_mb);
        }
        if (st == ADM_OK) seal_commit_manifest_salts(h, pairs, scnt, next_seq, new_first_lsn, new_lsalt);
        adm_seal_wipe_bytes(pairs, sizeof(pairs));
    }
    adm_seal_wipe_bytes(new_lsalt, sizeof(new_lsalt));
    return st;
}

static int32_t pump_rotate_log_locked(AdmDbHandle *h) {
    if (h == NULL || h->shell == NULL || !h->store_h.writable) return ADM_ERR_DURABILITY_UNAVAILABLE;
    int32_t st = ADM_OK;
    if (h->dur_mode != (int32_t)ADM_DUR_MODE_NONE && h->appended_lsn > h->flushed_lsn && (st = db_flush_locked(h, NULL)) != ADM_OK) return st;
    uint64_t next_seq = (h->next_log_seq > h->active_log_seq) ? h->next_log_seq : (h->active_log_seq + 1u);
    h->next_log_seq = next_seq + 1u;
    uint8_t nsalt8[8], *rresp = NULL;
    if ((st = adm_shell_random_bytes(nsalt8, sizeof(nsalt8))) != ADM_OK || (st = db_ensure_scratch_cap(h, 73728u)) != ADM_OK) return st;
    size_t rlen = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
    int64_t rot_v[1] = { (int64_t)next_seq }, rv[8] = {0};
    st = send_enc_op_scratch(h, ADM_OP_MAINTAIN, 2, rot_v, nsalt8, sizeof(nsalt8), &rresp, &rlen, &admr_st, &cur);
    if (st != ADM_OK || admr_st != ADM_ADMR_STATUS_OK) {
        if (st == ADM_OK) return map_admr_status(admr_st);
        return adm_s_rotate_err_is_fatal((int64_t)st) ? st : db_poison_rc(h, false, ADM_ERR_POISONED);
    }
    /* Bounds-checked reply spans stay in h->scratch_buf (unused until publish); name must be log-<next_seq>.adml. */
    char lstr[64];
    int64_t rok = adm_s_parse_rotate_resp(cur.p, (int64_t)cur.len, rv);
    if (rok == 1 && (adm_s_eng_name(1, cur.p + rv[0], rv[1], (uint8_t *)lstr, 64) != (int64_t)next_seq ||
                     strlen(lstr) != (size_t)rv[1])) rok = -2;
    if (rok != 1) {
        db_send_manifest_failed_locked(h, (rok == -2) ? rv[5] : (int64_t)(h->manifest_gen + 1u));
        return db_poison_rc(h, false, ADM_ERR_POISONED);
    }
    st = rotate_write_log_and_manifest_locked(h, next_seq, lstr, cur.p + (size_t)rv[2], (size_t)rv[3],
                                              cur.p + (size_t)rv[6], (int)rv[4]);
    if (st != ADM_OK) {
        db_send_manifest_failed_locked(h, rv[5]);
        return adm_s_rotate_err_is_fatal((int64_t)st) ? st : db_poison_rc(h, false, ADM_ERR_POISONED);
    }
    return db_publish_rotated_log_locked(h, next_seq, lstr, rv[5], true, true);
}

/* Shared locked enter + materialize + ADMQ exec + MAINT_REQ rotation retry for write & sync durable pumps.
 * Caller holds h->op_mu; sets *out_done=true when response was already delivered to resp_buf or error occurred. */
static int32_t db_exec_durable_rot_locked(AdmDbHandle *h, const uint8_t *req_buf, size_t req_len, bool use_alloc,
                                          uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len,
                                          uint8_t **out_admr, size_t *out_alen, AdmMvCur *out_cur, bool *out_done) {
    *out_admr = NULL; *out_alen = 0u; *out_done = true;
    int32_t st = db_check_live(h);
    if (st != ADM_OK) return st;
    if (h->open_end_deferred && adm_admq_v1_valid(req_buf, req_len, NULL)) {
        bool wrote_admr = false;
        st = db_ensure_materialized_admr_locked(h, resp_buf, resp_cap, out_resp_len, &wrote_admr);
        if (st != ADM_OK || wrote_admr) return st;
    }
    clear_pending_pump_resp(h);
    uint8_t *rb = NULL; size_t rl = 0u; uint32_t admr_st = 999u;
    st = use_alloc ? engine_exec_and_read_impl(h->shell, NULL, h->engine_handle, req_buf, req_len, &rb, &rl)
                   : send_raw_scratch(h, req_buf, req_len, &rb, &rl, &admr_st, out_cur);
    if (st != ADM_OK) return st;
    if (use_alloc && !parse_admr_header(rb, rl, &admr_st, out_cur)) { *out_admr = rb; *out_alen = rl; return ADM_ERR_BAD_RECORD; }
    if (admr_st == ADM_ADMR_STATUS_MAINT_REQ && active_log_needs_rotation(h)) {
        uint8_t *saved = use_alloc ? rb : (uint8_t *)malloc(rl);
        size_t slen = rl;
        if (saved == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        if (!use_alloc) memcpy(saved, rb, rl);
        int32_t rot_st = pump_rotate_log_locked(h);
        if (rot_st == ADM_OK) {
            if (use_alloc && h->sealed) adm_seal_wipe_bytes(saved, slen);
            free(saved); rb = NULL; rl = 0u;
            st = use_alloc ? engine_exec_and_read_impl(h->shell, NULL, h->engine_handle, req_buf, req_len, &rb, &rl)
                           : send_raw_scratch(h, req_buf, req_len, &rb, &rl, &admr_st, out_cur);
            if (st != ADM_OK) return st;
            if (use_alloc && !parse_admr_header(rb, rl, &admr_st, out_cur)) { *out_admr = rb; *out_alen = rl; return ADM_ERR_BAD_RECORD; }
        } else if (adm_s_rotate_err_is_fatal((int64_t)rot_st) != 0) {
            if (use_alloc) { *out_admr = saved; *out_alen = slen; } else free(saved);
            return rot_st;
        } else {
            st = deliver_pump_resp(h, saved, slen, resp_buf, resp_cap, out_resp_len);
            if (use_alloc) { *out_admr = saved; *out_alen = slen; } else free(saved);
            return st;
        }
    }
    *out_admr = rb; *out_alen = rl;
    if (admr_st != ADM_ADMR_STATUS_OK) return deliver_pump_resp(h, rb, rl, resp_buf, resp_cap, out_resp_len);
    *out_done = false;
    return ADM_OK;
}

int32_t adm_db_write_raw(AdmDbHandle *h, const uint8_t *write_req_buf, size_t write_req_len,
                         int32_t explicit_flush, uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len) {
    int32_t pst = db_req_precheck(h, write_req_buf, write_req_len, true, resp_buf, resp_cap, out_resp_len);
    if (pst != ADM_OK) return pst;
    if (adm_s_admq_check_op(write_req_buf, (int64_t)write_req_len, 0, 0, 0) != 0) return ADM_ERR_BAD_ARG;
    pthread_mutex_lock(&h->op_mu);
    uint8_t *wresp = NULL, *pub_resp = NULL; size_t wlen = 0u, pub_len = 0u; AdmMvCur cur; bool done = false;
    int32_t st = db_exec_durable_rot_locked(h, write_req_buf, write_req_len, false, resp_buf, resp_cap, out_resp_len, &wresp, &wlen, &cur, &done);
    if (!done) {
        int64_t wv[4] = {0};
        if (adm_s_parse_write_resp(cur.p, (int64_t)cur.len, wv) == 0) st = ADM_ERR_BAD_RECORD;
        else st = pump_append_and_flush_lsn(h, wv[0], cur.p + (size_t)wv[1], (size_t)wv[2], wv[3] != 0, explicit_flush != 0, &pub_resp, &pub_len);
        if (st == ADM_OK) st = deliver_pump_resp(h, pub_resp, pub_len, resp_buf, resp_cap, out_resp_len);
    }
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

static int32_t db_flush_locked(AdmDbHandle *h, uint64_t *out_flushed_lsn) {
    int32_t st = db_check_live(h);
    if (st != ADM_OK) return st;
    int64_t dv2[7] = { 2, h->dur_mode, 1, 0, (int64_t)h->appended_lsn, (int64_t)h->flushed_lsn, 0 };
    if (adm_s_core_lifecycle_plan(1, dv2, NULL) == 0) {
        if (out_flushed_lsn != NULL) *out_flushed_lsn = (h->dur_mode == (int32_t)ADM_DUR_MODE_NONE) ? 0u : h->flushed_lsn;
        return ADM_OK;
    }
    int64_t tgt = 0;
    if ((st = db_flush_active_log(h, (int64_t)h->appended_lsn, true, &tgt)) != ADM_OK) return st;
    uint8_t *resp = NULL; size_t rlen = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
    st = send_op_small_scratch(h, ADM_OP_FLUSHED, 1, tgt, 0, &resp, &rlen, &admr_st, &cur);
    if (st != ADM_OK) return st;
    if (admr_st != ADM_ADMR_STATUS_OK) return map_admr_status(admr_st);
    h->flushed_lsn = (uint64_t)tgt;
    if (out_flushed_lsn != NULL) *out_flushed_lsn = h->flushed_lsn;
    return ADM_OK;
}

int32_t adm_db_flush(AdmDbHandle *h, uint64_t *out_flushed_lsn) {
    if (h == NULL || h->shell == NULL) return ADM_ERR_BAD_ARG;
    if (out_flushed_lsn != NULL) *out_flushed_lsn = 0u;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    pthread_mutex_lock(&h->op_mu);
    int32_t st = db_flush_locked(h, out_flushed_lsn);
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

/* Abandon an in-flight pre-manifest checkpoint (actions 3 + 4) so engine state &
 * storage-ledger accounting never wedge. Enforces S6 revoke-before-unlink (Opus H9, M10, M11; Sol #2, #15). */
static void abandon_checkpoint_locked_ex(AdmDbHandle *h, const char *seg_name, const char *reg_name,
                                         const char *new_log_name, bool skip_unlink) {
    if (db_check_live(h) != ADM_OK) return;
    uint8_t *ab_resp = NULL; size_t ab_len = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
    if (send_op_small_scratch(h, ADM_OP_MAINTAIN, 1, 3, 0, &ab_resp, &ab_len, &admr_st, &cur) != ADM_OK || db_check_live(h) != ADM_OK) return;
    uint64_t reclaimed = 0u;
    if (!skip_unlink && !h->store_h.poisoned && !unmap_quarantine_is_edition_blocked(h->store_h.enc_name, h->store_h.ed_id)) {
        if (eng_name(0, seg_name) == 1) (void)db_revoke_delete_credit(h, seg_name, false, &reclaimed);
        if (eng_name(0, reg_name) == 1) (void)db_revoke_delete_credit(h, reg_name, false, &reclaimed);
        if (eng_name(0, new_log_name) == 1) (void)adm_store_handle_delete_file(&h->store_h, new_log_name);
    }
    send_small_best_effort(h, ADM_OP_MAINTAIN, 2, 4, (int64_t)reclaimed);
}

#ifdef ADM_ENABLE_TEST_HOOKS
/* Optional test-only hook for barrier-controlled mid-flight ckpt_in_flight & post-flush readback tamper tests. */
static AdmCkptTestHookFn g_ckpt_post_flush_hook = NULL;
static void *g_ckpt_post_flush_ctx = NULL;

void adm_test_set_ckpt_post_flush_hook(AdmCkptTestHookFn fn, void *ctx) {
    g_ckpt_post_flush_hook = fn;
    g_ckpt_post_flush_ctx = ctx;
}
#endif

/* Read exact count bytes at file offset via pread loop; returns true iff exact n bytes were read. */
static bool pread_exact_fd(int fd, uint8_t *buf, size_t n, uint64_t off) {
    for (size_t done = 0u; done < n; ) {
        ssize_t r = pread(fd, buf + done, n - done, (off_t)(off + done));
        if (r < 0) { if (errno == EINTR) continue; return false; }
        if (r == 0) return false;
        done += (size_t)r;
    }
    return true;
}

/* Execute one adm_s_ckpt_rb_walk request rq[0..7) over fd and slots sl[0..4) = {hdr[80], chunk[64 KiB],
 * footer[4116], tail[4]}; the walker (adm_core_s.aln) re-validates every span against its slot capacity. */
static int64_t ckpt_rb_exec(int fd, const int64_t *rq, uint8_t *const *sl, int64_t *ws) {
    int64_t op = rq[0], s = rq[1], a = rq[2], n = rq[3];
    if (op == 5) { /* EOF probe at file offset a >= 0 (slot unused). */
        uint8_t extra = 0u; ssize_t er = 0;
        do { er = pread(fd, &extra, 1u, (off_t)a); } while (er < 0 && errno == EINTR);
        return (er == 0) ? 1 : 0;
    }
    if ((uint64_t)s > 3u || sl[s] == NULL) return -1;
    if (op == 4) /* ADRS v2 step in slot 1: rq[2..7) = {mode, off, n0, n1, io}, io span ws[io..io+6) of ws[0..32). */
        return (pread_exact_fd(fd, sl[1], (size_t)(rq[4] + rq[5]), (uint64_t)n) &&
                adm_s_adrs_verify_step(a, sl[1], rq[4], sl[1] + rq[4], rq[5], ws + rq[6]) == 1) ? 1 : 0;
    if (op == 0) return pread_exact_fd(fd, sl[s], (size_t)n, (uint64_t)a) ? 1 : 0;
    if (op == 1) return (int64_t)adm_crc32c_update((uint32_t)rq[4], sl[s] + a, (size_t)n);
    return (op == 2) ? adm_s_validate_adms_hdr(sl[0], 80, rq[4], rq[5], rq[6], (uint64_t *)&ws[39])
                     : adm_s_validate_adms_v2_footer(sl[2], n, rq[4]);
}

/* Unsealed checkpoint readback over a fresh O_NOFOLLOW fd: the Typed Alien-S walker adm_s_ckpt_rb_walk owns the
 * stat preflight, ADMS v1/v2 header + CRC32C chunk/footer/block plan, ADRS v2 walk, and trailing EOF probe.
 * The 64 KiB chunk slot is allocated lazily on the first slot-1 request (after stat + header validation). */
static int32_t verify_unsealed_ckpt_readback(AdmStoreHandle *sh, const char *seg_name,
                                             int32_t exp_kind, uint32_t exp_fmt,
                                             uint64_t exp_len, uint32_t exp_crc) {
    if (sh == NULL || sh->ed_fd < 0 || seg_name == NULL) return ADM_ERR_CORRUPT;
    int fd = openat(sh->ed_fd, seg_name, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK);
    if (fd < 0) return ADM_ERR_CORRUPT;
    struct stat st;
    uint8_t hdr[80], footer[4116], tail[4], *sl[4] = { hdr, NULL, footer, tail };
    int64_t ws[48] = { [33] = exp_kind, [34] = (int64_t)exp_fmt, [35] = (int64_t)exp_len, [36] = (int64_t)exp_crc };
    int64_t rq[7] = { 0 }, rc = 1, k = -1;
    int32_t res = ADM_ERR_CORRUPT;
    if (fstat(fd, &st) == 0) {
        ws[37] = S_ISREG(st.st_mode) ? 1 : 0; ws[38] = (int64_t)st.st_size;
        while ((k = adm_s_ckpt_rb_walk(ws, rc, rq, footer, (int64_t)sizeof(footer), tail, (int64_t)sizeof(tail))) == 1) {
            if ((rq[0] == 4 || rq[1] == 1) && sl[1] == NULL && (sl[1] = (uint8_t *)malloc(ADM_ADRS_CHUNK_CAP)) == NULL) {
                res = ADM_ERR_CAPACITY_EXCEEDED; break;
            }
            rc = ckpt_rb_exec(fd, rq, sl, ws);
        }
    }
    if (k == 0) res = ADM_OK;
    free(sl[1]); (void)close(fd);
    return res;
}

/* Atomic runtime seg-format setter (spec §3.3): checks atomic ckpt_in_flight BEFORE direct-owner & op_mu (-> BUSY),
 * blocks sealed handles from switching to v2, samples trusted free_bytes, and sends OP-MAINTAIN [30, fmt, free_b]. */
int32_t adm_db_set_seg_format(AdmDbHandle *h, int32_t seg_format) {
    if (h == NULL || h->shell == NULL || (seg_format != 1 && seg_format != 2)) return ADM_ERR_BAD_ARG;
    if (atomic_load_explicit(&h->ckpt_in_flight, memory_order_acquire)) return ADM_ERR_BUSY;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    pthread_mutex_lock(&h->op_mu);
    int32_t st = db_check_live(h);
    if (st == ADM_OK && h->sealed && seg_format == 2) st = ADM_ERR_BAD_ARG;
    if (st == ADM_OK && atomic_load_explicit(&h->ckpt_in_flight, memory_order_acquire)) st = ADM_ERR_BUSY;
    if (st == ADM_OK && h->open_end_deferred) st = db_ensure_writable_materialized_locked(h, NULL);
    if (st == ADM_OK) {
        uint64_t free_b = adm_store_handle_free_space(&h->store_h);
        if (free_b > ADM_U60_MAX) free_b = ADM_U60_MAX;
        uint8_t *resp = NULL; size_t rlen = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
        st = send_op_small_scratch(h, ADM_OP_MAINTAIN, 4, (int64_t)seg_format, (int64_t)free_b, &resp, &rlen, &admr_st, &cur);
        if (st == ADM_OK && admr_st != ADM_ADMR_STATUS_OK) st = map_admr_status(admr_st);
        if (st == ADM_OK) h->seg_format = seg_format;
    }
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

/* Wipe the *fill initialized bytes of checkpoint heap plaintext *p, free it, and zero its capacity *cap and fill. */
static void ckpt_heap_drop(uint8_t **p, size_t *cap, size_t *fill) {
    if (*p != NULL) adm_seal_wipe_bytes(*p, *fill);
    free(*p);
    *p = NULL;
    *cap = 0u;
    *fill = 0u;
}

/* Persist one parsed checkpoint as planned and re-validated by adm_s_ckpt_persist_walk (adm_core_s.aln): C runs each
 * request rq = {op, f, a, b, c, d} on files nm[f] with inline sources src[f] of srcn[f] bytes (0 streams) and one heap
 * plaintext hp of hcap bytes whose first hfill bytes are initialized (wiped on release). */
static int32_t ckpt_persist_locked(AdmDbHandle *h, char nm[3][64], const uint8_t *const src[3], const size_t srcn[3],
                                   const int64_t *mo, uint8_t **man, bool do_flush) {
    int64_t ws[18] = { 0, (h->sealed ? 1 : 0) | (do_flush ? 2 : 0) | (h->mmap_active ? 4 : 0) |
                          (nm[1][0] != '\0' ? 8 : 0) | (nm[2][0] != '\0' ? 16 : 0) |
                          ((((uint16_t)mo[4] & ADM_ADMN_FEAT_ADMS_V2) != 0u) ? 32 : 0),
                       (int64_t)srcn[0], (int64_t)srcn[1], mo[0], mo[1], mo[2], mo[3], mo[5],
                       (int64_t)atomic_load_explicit(&h->mapped_seg_count, memory_order_relaxed) };
    int64_t rq[6] = { 0 }, rc = 0, k = 0;
    uint8_t *hp = NULL, *sb = NULL;
    size_t hcap = 0u, hfill = 0u, sn = 0u;
    while ((k = adm_s_ckpt_persist_walk(ws, rc, rq)) == 1) {
        const char *name = nm[rq[1]];
        const uint8_t *s = (rq[2] == 0) ? src[rq[1]] : hp;
        size_t n = (rq[2] == 0) ? srcn[rq[1]] : hfill;
        switch (rq[0]) {
        case 0:
            rc = db_ckpt_cancel_requested(h) ? 1 : 0;
            break;
        case 1:
            rc = (int64_t)adm_store_handle_write_file(&h->store_h, name, 0u, s, n, true);
            break;
        case 2: { /* One OP-CHECKPOINT-READ-CHUNK at offset rq[3] into the file (a = 0) or the heap (a = 1). */
            int64_t rv[2] = { rq[3], (int64_t)ADM_LOAD_CHUNK_BYTES }, cv[4] = { 0 };
            uint8_t *resp = NULL;
            size_t rlen = 0u;
            uint32_t admr_st = 999u;
            AdmMvCur cur;
            rc = send_enc_op_scratch(h, ADM_OP_CHECKPOINT_READ_CHUNK, 4, rv, (const uint8_t *)name, strlen(name),
                                     &resp, &rlen, &admr_st, &cur);
            if (rc == ADM_OK && admr_st != ADM_ADMR_STATUS_OK) rc = map_admr_status(admr_st);
            if (rc == ADM_OK && adm_s_parse_ckpt_chunk_resp(cur.p, (int64_t)cur.len, rq[4], rq[3], rq[5], cv) == 0)
                rc = ADM_ERR_BAD_RECORD;
            if (rc == ADM_OK && rq[2] != 0 && (rq[4] < 0 || hcap != (size_t)cv[2])) {
                ckpt_heap_drop(&hp, &hcap, &hfill);
                if ((hp = (uint8_t *)malloc((size_t)cv[2])) == NULL) rc = ADM_ERR_CAPACITY_EXCEEDED;
                else hcap = (size_t)cv[2];
            }
            if (rc == ADM_OK && cv[1] > 0 && rq[2] != 0)
                memcpy(hp + (size_t)rq[3], cur.p + (size_t)cv[0], (size_t)cv[1]);
            else if (rc == ADM_OK && cv[1] > 0)
                rc = (int64_t)adm_store_handle_write_file(&h->store_h, name, (uint64_t)rq[3], cur.p + (size_t)cv[0],
                                                          (size_t)cv[1], rq[3] == 0);
            if (rc == ADM_OK && rq[2] != 0) hfill = (size_t)rq[3] + (size_t)cv[1];
            ws[10] = cv[1];
            ws[16] = cv[2];
            ws[17] = cv[3];
            break;
        }
        case 3:
            rc = (int64_t)adm_store_handle_flush_file(&h->store_h, name);
            break;
        case 4:
            if (rq[2] != 0) (void)adm_store_handle_close_file(&h->store_h, name);
#ifdef ADM_ENABLE_TEST_HOOKS
            if (g_ckpt_post_flush_hook != NULL) g_ckpt_post_flush_hook(h, name, g_ckpt_post_flush_ctx);
#endif
            rc = ADM_OK;
            break;
        case 5:
            rc = verify_unsealed_ckpt_readback(&h->store_h, name, (int32_t)rq[3], (uint32_t)rq[2], (uint64_t)rq[4],
                                               (uint32_t)rq[5]);
            break;
        case 6:
            rc = db_attach_mapped_seg_locked(h->shell, h, &h->store_h, h->engine_handle, name, (uint64_t)rq[4],
                                             (int)rq[3], true, NULL);
            break;
        case 7:
            rc = adm_hc_verify_sealed_inner_v1(s, n, (int32_t)rq[3], (uint64_t)rq[4], (uint32_t)rq[5]);
            if (rq[2] == 2) ckpt_heap_drop(&hp, &hcap, &hfill);
            break;
        case 8:
            rc = adm_s_admn_seg_meta_and_seal(2, s, (int64_t)n, NULL, 0, NULL);
            break;
        case 9:
            rc = seal_segment_alloc(h->shell, h->seal_kr, rq[3], name, s, n, &sb, &sn);
            if (rc == ADM_OK) {
                ws[10] = (int64_t)sn;
                rc = (int64_t)adm_store_handle_write_file(&h->store_h, name, 0u, sb, sn, true);
                free(sb);
            }
            ckpt_heap_drop(&hp, &hcap, &hfill);
            break;
        case 10:
            rc = (int64_t)adm_store_handle_file_size(&h->store_h, name, (uint64_t *)&ws[10]);
            break;
        case 11:
            ckpt_heap_drop(&hp, &hcap, &hfill);
            rc = seal_open_segment_from_file(h->shell, &h->store_h, h->seal_kr, rq[3], name, (uint64_t)rq[4], true,
                                             &hp, &hfill);
            hcap = hfill;
            break;
        default: { /* op 12: seal the manifest copy with the 32-byte per-log salt pairs. */
            uint8_t pairs[ADM_MAX_LOGS * 32u];
            uint8_t *sealed_man = NULL;
            int64_t lc = (int64_t)h->seal_log_count;
            rc = (adm_s_seal_pack_req(pairs, (int64_t)sizeof(pairs), 0, &lc, (const uint8_t *)h->seal_logs,
                                      (int64_t)sizeof(h->seal_logs)) >= 0)
                     ? seal_manifest_alloc(h->shell, h->seal_kr, *man, pairs, h->seal_log_count, &sealed_man)
                     : ADM_ERR_CORRUPT;
            adm_seal_wipe_bytes(pairs, sizeof(pairs));
            if (rc == ADM_OK) free(*man);
            if (rc == ADM_OK) *man = sealed_man;
        }
        }
    }
    ckpt_heap_drop(&hp, &hcap, &hfill);
    return (int32_t)k;
}

static int32_t db_maintain_checkpoint_locked(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len) {
    int32_t st = db_check_live(h);
    if (st != ADM_OK) return st;
    if (h->open_end_deferred) {
        bool wrote_admr = false;
        st = db_ensure_materialized_admr_locked(h, resp_buf, resp_cap, out_resp_len, &wrote_admr);
        if (st != ADM_OK || wrote_admr) return st;
    }
    db_maybe_promote_lazy_readahead(h, true);
    clear_pending_pump_resp(h);
    if (db_ckpt_consume_cancel(h)) return ADM_ERR_BUSY;
    if (h->dur_mode != (int32_t)ADM_DUR_MODE_NONE && h->appended_lsn > h->flushed_lsn && (st = db_flush_locked(h, NULL)) != ADM_OK) return st;
    if (db_ckpt_consume_cancel(h)) return ADM_ERR_BUSY;

    int64_t cp_in[5] = { (int64_t)adm_store_handle_free_space(&h->store_h), (int64_t)h->next_ckpt_id,
                         (int64_t)h->next_log_seq, (int64_t)h->active_log_seq, 0 }, cp_out[4] = {0};
    (void)adm_s_core_op_plan(1, NULL, 0, cp_in, cp_out);
    uint64_t ckpt_id = (uint64_t)cp_out[1], cut_log_seq = (uint64_t)cp_out[2];
    bool want_log_cut = (!h->sealed && h->shell->use_r1_direct);
    uint8_t cut_salt[8] = {0}, *ckpt_resp = NULL, *pub_resp = NULL;
    if (want_log_cut && adm_shell_random_bytes(cut_salt, sizeof(cut_salt)) != ADM_OK) want_log_cut = false;
    int64_t ck_v[4] = { want_log_cut ? 1 : 0, (int64_t)ckpt_id, cp_out[0], (int64_t)cut_log_seq }, cv[16] = {0};
    size_t ckpt_len = 0u, pub_len = 0u; uint32_t admr_st = 999u; AdmMvCur cur;
    if ((st = send_enc_op_scratch(h, ADM_OP_MAINTAIN, 3, ck_v, cut_salt, sizeof(cut_salt), &ckpt_resp, &ckpt_len, &admr_st, &cur)) != ADM_OK) return st;
    if (admr_st != ADM_ADMR_STATUS_OK) return deliver_pump_resp(h, ckpt_resp, ckpt_len, resp_buf, resp_cap, out_resp_len);
    h->next_ckpt_id = ckpt_id + 1u;
    if (adm_s_parse_ckpt_resp(cur.p, (int64_t)cur.len, cv) == 0) { abandon_checkpoint_locked_ex(h, NULL, NULL, NULL, false); return ADM_ERR_BAD_RECORD; }

    size_t seg_bytes_n = (size_t)cv[3], man_bytes_n = (size_t)cv[7], reg_name_n = (size_t)cv[9];
    size_t reg_bytes_n = (size_t)cv[11], nlog_name_n = (size_t)cv[13], nlog_hdr_n = (size_t)cv[15];
    const uint8_t *seg_bytes_p = cur.p + (size_t)cv[2], *man_bytes_p = cur.p + (size_t)cv[6], *reg_bytes_p = cur.p + (size_t)cv[10];
    int64_t tslot = cv[4], mgen = cv[5], mo[6] = {0};
    char nm[3][64] = {0}, *seg_name = nm[0], *reg_name = nm[1], *nlog_name = nm[2];
    uint8_t nlog_hdr[ADM_ADML_HEADER_BYTES];
    _Static_assert(sizeof(nm) == 192u && sizeof(nlog_hdr) == 36u && sizeof(cv) == 128u, "adm_s_ckpt_names geometry");
    int64_t nmr = adm_s_ckpt_names(cur.p, (int64_t)cur.len, cv, (uint8_t *)nm, (int64_t)sizeof(nm), nlog_hdr,
                                   (int64_t)sizeof(nlog_hdr));
    if (nlog_name_n > 0u) h->next_log_seq = cut_log_seq + 1u;
    if (nmr != 1) { abandon_checkpoint_locked_ex(h, NULL, NULL, NULL, false); return ADM_ERR_BAD_RECORD; }
    uint8_t *man_copy = (uint8_t *)malloc(man_bytes_n);
    uint8_t *reg_copy = (reg_name_n > 0u && reg_bytes_n > 0u) ? (uint8_t *)malloc(reg_bytes_n) : NULL;
    if (man_copy == NULL || (reg_name_n > 0u && reg_bytes_n > 0u && reg_copy == NULL)) {
        free(man_copy); free(reg_copy); abandon_checkpoint_locked_ex(h, NULL, NULL, NULL, false); return ADM_ERR_CAPACITY_EXCEEDED;
    }
    memcpy(man_copy, man_bytes_p, man_bytes_n);
    if (reg_copy != NULL) memcpy(reg_copy, reg_bytes_p, reg_bytes_n);
    int64_t mv[3] = { (int64_t)man_bytes_n, (int64_t)strlen(seg_name), (int64_t)strlen(reg_name) };
    if (adm_s_ckpt_meta_plan(man_copy, (const uint8_t *)seg_name, reg_name_n ? (const uint8_t *)reg_name : NULL, mv, mo) == 0) {
        free(man_copy); free(reg_copy); abandon_checkpoint_locked_ex(h, NULL, NULL, NULL, false); return ADM_ERR_BAD_RECORD;
    }
    const uint8_t *const srcp[3] = { seg_bytes_p, reg_copy, nlog_hdr };
    const size_t srcn[3] = { seg_bytes_n, reg_bytes_n, nlog_hdr_n };
    st = ckpt_persist_locked(h, nm, srcp, srcn, mo, &man_copy, h->dur_mode != (int32_t)ADM_DUR_MODE_NONE);
    if (h->sealed && reg_copy != NULL && reg_bytes_n > 0u) adm_seal_wipe_bytes(reg_copy, reg_bytes_n);
    free(reg_copy);
    if (st == ADM_OK && db_ckpt_cancel_requested(h)) st = ADM_ERR_BUSY;
    if (st != ADM_OK) {
        free(man_copy); if (st == ADM_ERR_BUSY) (void)db_ckpt_consume_cancel(h);
        abandon_checkpoint_locked_ex(h, seg_name, reg_name_n ? reg_name : NULL, nlog_name_n ? nlog_name : NULL, st == ADM_ERR_UNMAP_FAILED);
        return st;
    }
    st = send_op_small_scratch(h, ADM_OP_WRITTEN, 0, 0, 0, &ckpt_resp, &ckpt_len, &admr_st, &cur);
    if (st != ADM_OK || admr_st != ADM_ADMR_STATUS_OK || !db_ckpt_enter_publish(h)) {
        bool was_cancel = (st == ADM_OK && admr_st == ADM_ADMR_STATUS_OK);
        free(man_copy); abandon_checkpoint_locked_ex(h, seg_name, reg_name_n ? reg_name : NULL, nlog_name_n ? nlog_name : NULL, false);
        return was_cancel ? ADM_ERR_BUSY : ((st != ADM_OK) ? st : map_admr_status(admr_st));
    }
    st = (int32_t)adm_store_handle_write_manifest_slot(&h->store_h, (int)tslot, man_copy, man_bytes_n);
    free(man_copy);
    if (st != ADM_OK) { db_send_manifest_failed_locked(h, mgen); db_ckpt_leave_publish(h); return st; }
    st = send_op_small_scratch(h, ADM_OP_MANIFEST_PUBLISHED, 1, mgen, 0, &pub_resp, &pub_len, &admr_st, &cur);
    if (st == ADM_OK && admr_st != ADM_ADMR_STATUS_OK) st = deliver_pump_resp(h, pub_resp, pub_len, resp_buf, resp_cap, out_resp_len);
    else if (st == ADM_OK) {
        if (mgen >= 1) h->manifest_gen = (uint64_t)mgen;
        if (!h->sealed) h->manifest_feat_flags = (uint16_t)mo[4];
        if (nlog_name_n > 0u)
            db_set_active_log_fields(h, (uint64_t)eng_name(2, nlog_name), h->next_log_seq, nlog_name, true);
        uint8_t *pub_copy = (uint8_t *)malloc(pub_len);
        if (pub_copy == NULL) st = ADM_ERR_CAPACITY_EXCEEDED;
        else { memcpy(pub_copy, pub_resp, pub_len); db_drain_pub_obsolete_locked(h, &cur, true); st = deliver_pump_resp(h, pub_copy, pub_len, resp_buf, resp_cap, out_resp_len); free(pub_copy); }
    }
    db_ckpt_leave_publish(h);
    return st;
}

int32_t adm_db_maintain_checkpoint(AdmDbHandle *h, uint8_t *resp_buf, size_t resp_cap,
                                   size_t *out_resp_len) {
    int32_t pst = db_req_precheck(h, NULL, 0u, false, resp_buf, resp_cap, out_resp_len);
    if (pst != ADM_OK) return pst;
    if (db_ckpt_consume_cancel(h)) return ADM_ERR_BUSY;
    pthread_mutex_lock(&h->op_mu);
    atomic_store_explicit(&h->ckpt_in_flight, true, memory_order_release);
    int32_t st = db_maintain_checkpoint_locked(h, resp_buf, resp_cap, out_resp_len);
    atomic_store_explicit(&h->ckpt_in_flight, false, memory_order_release);
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

static int32_t sync_step_durable_internal(AdmDbHandle *h, const uint8_t *req_buf, size_t req_len,
                                          bool allow_sealed_wire, uint8_t *resp_buf, size_t resp_cap,
                                          size_t *out_resp_len) {
    int32_t pst = db_req_precheck(h, req_buf, req_len, true, resp_buf, resp_cap, out_resp_len);
    if (pst != ADM_OK) return pst;
    int64_t opr = adm_s_admq_check_op(req_buf, (int64_t)req_len, 1, h->sealed ? 1 : 0, allow_sealed_wire ? 1 : 0);
    if (opr < 0) return (int32_t)opr;
    uint32_t op = (uint32_t)opr;
    pthread_mutex_lock(&h->op_mu);
    bool was_sealed = h->sealed, done = false;
    uint8_t *orig_resp = NULL; size_t orig_len = 0u; AdmMvCur cur;
    int32_t st = db_exec_durable_rot_locked(h, req_buf, req_len, true, resp_buf, resp_cap, out_resp_len, &orig_resp, &orig_len, &cur, &done);
    if (!done) {
        int64_t sv[4] = {0};
        if (op >= ADM_OP_SYNC_CREATE_GROUP && op <= ADM_OP_SYNC_STEP) {
            int64_t smode = (op == ADM_OP_SYNC_CREATE_GROUP || op == ADM_OP_SYNC_JOIN) ? 0 : 1;
            if (adm_s_parse_sync_resp(cur.p, (int64_t)cur.len, smode, sv) == 0) st = ADM_ERR_BAD_RECORD;
            else if (sv[0] > 0 && sv[2] > 0) st = pump_append_and_flush_lsn(h, sv[0], cur.p + (size_t)sv[1], (size_t)sv[2], sv[3] != 0, false, NULL, NULL);
        }
        if (st == ADM_OK) st = deliver_pump_resp(h, orig_resp, orig_len, resp_buf, resp_cap, out_resp_len);
    }
    if (was_sealed && orig_resp != NULL) adm_seal_wipe_bytes(orig_resp, orig_len);
    free(orig_resp);
    pthread_mutex_unlock(&h->op_mu);
    return st;
}

int32_t adm_db_sync_step_durable(AdmDbHandle *h, const uint8_t *req_buf, size_t req_len, uint8_t *resp_buf, size_t resp_cap, size_t *out_resp_len) {
    return sync_step_durable_internal(h, req_buf, req_len, false, resp_buf, resp_cap, out_resp_len);
}

static int32_t sync_seal_precheck(AdmDbHandle *h, int32_t dir, const uint8_t *in, size_t in_len,
                                  size_t max_in, uint8_t *out, size_t out_cap, size_t *out_len) {
    int64_t pv[6] = { 0, dir, (int64_t)in_len, (int64_t)max_in, out != NULL, (int64_t)out_cap };
    if (h == NULL || h->shell == NULL || in == NULL || out_len == NULL || adm_s_core_op_plan(4, NULL, 0, pv, NULL) != 0) return ADM_ERR_BAD_ARG;
    *out_len = 0u;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    if (!h->sealed || h->seal_kr < 1 || !h->shell->has_seal_ops) return ADM_ERR_UNSUPPORTED_PROFILE;
    return ADM_OK;
}

static int32_t sync_seal_run_locked(AdmDbHandle *h, int kind, int32_t dir, const uint8_t *in, size_t in_len,
                                    uint8_t *out, size_t out_cap, size_t *out_len) {
    pthread_mutex_lock(&h->op_mu);
    int32_t st = db_check_live(h);
    int64_t rc = 0;
    if (st == ADM_OK) st = seal_call_buf(h->shell, kind, h->seal_kr, (int64_t)dir, 0, in, (int64_t)in_len, out, (int64_t)out_cap, &rc);
    pthread_mutex_unlock(&h->op_mu);
    if (st == ADM_OK) *out_len = (size_t)rc;
    return st;
}

/* Internal helper allowing pre-allocated request workspace so post-commit short-buffer sealing does 0 mallocs. */
static int32_t adm_db_sync_seal_ws(AdmDbHandle *h, int32_t direction, const uint8_t *raw_admc, size_t raw_admc_len,
                                   uint8_t *ws, size_t ws_cap, uint8_t *out_env, size_t out_cap, size_t *out_len) {
    int32_t st = sync_seal_precheck(h, direction, raw_admc, raw_admc_len, ADM_ADME_MAX_SYNC_PT_BYTES, out_env, out_cap, out_len);
    if (st != ADM_OK) return st;
    uint8_t msalt[ADM_SEAL_SALT_BYTES];
    if ((st = seal_random_nonzero_salt(msalt)) != ADM_OK) return st;
    size_t req_len = ADM_SEAL_SALT_BYTES + raw_admc_len;
    bool owned = (ws == NULL || ws_cap < req_len);
    uint8_t *req = owned ? (uint8_t *)malloc(req_len) : ws;
    if (req == NULL) { adm_seal_wipe_bytes(msalt, sizeof(msalt)); return ADM_ERR_CAPACITY_EXCEEDED; }
    memcpy(req, msalt, ADM_SEAL_SALT_BYTES); memcpy(req + ADM_SEAL_SALT_BYTES, raw_admc, raw_admc_len);
    adm_seal_wipe_bytes(msalt, sizeof(msalt));
    st = sync_seal_run_locked(h, 8, direction, req, req_len, out_env, out_cap, out_len);
    adm_seal_wipe_bytes(req, req_len);
    if (owned) free(req);
    return st;
}

int32_t adm_db_sync_seal(AdmDbHandle *h, int32_t direction, const uint8_t *raw_admc, size_t raw_admc_len,
                         uint8_t *out_env, size_t out_cap, size_t *out_len) {
    return adm_db_sync_seal_ws(h, direction, raw_admc, raw_admc_len, NULL, 0u, out_env, out_cap, out_len);
}

int32_t adm_db_sync_open(AdmDbHandle *h, int32_t expected_dir, const uint8_t *sealed_env,
                         size_t sealed_len, uint8_t *out_admc, size_t out_cap, size_t *out_len) {
    int32_t st = sync_seal_precheck(h, expected_dir, sealed_env, sealed_len, ADM_ADME_MAX_SYNC_CT_BYTES, out_admc, out_cap, out_len);
    return (st != ADM_OK) ? st : sync_seal_run_locked(h, 9, expected_dir, sealed_env, sealed_len, out_admc, out_cap, out_len);
}

/* Shared durable sync-step/sync-pass execution, ADMR decoding, and zero-malloc post-commit output sealing. */
static int32_t sync_exec_and_seal_out(AdmDbHandle *h, bool responder_shape, int32_t out_dir,
                                      uint8_t *req_data, size_t req_len, bool wipe_req,
                                      uint8_t *out_sealed_buf, size_t out_sealed_cap, size_t *out_sealed_len,
                                      int32_t *out_kind_or_changed, int32_t *out_skew) {
    uint8_t *resp = (uint8_t *)malloc(ADM_ADMR_MAX_BYTES);
    size_t ws_cap = (size_t)ADM_SEAL_SALT_BYTES + (size_t)ADM_ADME_MAX_SYNC_PT_BYTES, resp_len = 0u;
    uint8_t *pre_ws = (uint8_t *)malloc(ws_cap);
    bool need_saved = (out_sealed_buf == NULL || out_sealed_cap < ADM_ADME_MAX_SYNC_CT_BYTES);
    uint8_t *pre_saved = need_saved ? (uint8_t *)malloc(ADM_ADME_MAX_SYNC_CT_BYTES) : NULL;
    if (resp == NULL || pre_ws == NULL || (need_saved && pre_saved == NULL)) {
        free(resp); free(pre_ws); free(pre_saved);
        if (wipe_req && req_data != NULL) adm_seal_wipe_bytes(req_data, req_len);
        free(req_data); return ADM_ERR_CAPACITY_EXCEEDED;
    }
    pthread_mutex_lock(&h->op_mu);
    int32_t st = sync_step_durable_internal(h, req_data, req_len, true, resp, ADM_ADMR_MAX_BYTES, &resp_len);
    if (wipe_req && req_data != NULL) adm_seal_wipe_bytes(req_data, req_len);
    free(req_data);
    if (st == ADM_OK) {
        uint32_t admr_st = 999u; AdmMvCur cur; int64_t sv[4] = {0};
        if (!parse_admr_header(resp, resp_len, &admr_st, &cur) || admr_st != ADM_ADMR_STATUS_OK)
            st = (admr_st != ADM_ADMR_STATUS_OK) ? map_admr_status(admr_st) : ADM_ERR_BAD_RECORD;
        else if (adm_s_parse_sync_resp(cur.p, (int64_t)cur.len, responder_shape ? 2 : 3, sv) == 0) st = ADM_ERR_BAD_RECORD;
        else {
            if (out_kind_or_changed != NULL) *out_kind_or_changed = (int32_t)sv[2];
            if (out_skew != NULL) *out_skew = (sv[3] != 0) ? 1 : 0;
            if (sv[1] > 0) {
                const uint8_t *raw_p = cur.p + (size_t)sv[0]; size_t raw_n = (size_t)sv[1];
                if (out_sealed_buf == NULL || out_sealed_cap < raw_n + 64u) {
                    size_t saved_n = 0u;
                    if ((st = adm_db_sync_seal_ws(h, out_dir, raw_p, raw_n, pre_ws, ws_cap, pre_saved, ADM_ADME_MAX_SYNC_CT_BYTES, &saved_n)) == ADM_OK) {
                        clear_pending_pump_resp(h); h->pending_pump_resp = pre_saved; h->pending_pump_len = saved_n;
                        pre_saved = NULL; *out_sealed_len = saved_n; st = ADM_ERR_CAPACITY_EXCEEDED;
                    }
                } else st = adm_db_sync_seal_ws(h, out_dir, raw_p, raw_n, pre_ws, ws_cap, out_sealed_buf, out_sealed_cap, out_sealed_len);
            }
        }
    }
    pthread_mutex_unlock(&h->op_mu);
    free(pre_ws); free(pre_saved); adm_seal_wipe_bytes(resp, resp_len); free(resp);
    return st;
}

int32_t adm_db_sync_step_sealed(AdmDbHandle *h, int32_t role, const char *peer_id,
                                const uint8_t *in_sealed_env, size_t in_sealed_len,
                                int64_t pt_ms, int64_t max_resp_rows,
                                uint8_t *out_sealed_buf, size_t out_sealed_cap, size_t *out_sealed_len,
                                int32_t *out_kind_or_changed, int32_t *out_skew) {
    int64_t spv[6] = { 0, (int64_t)role, (int64_t)in_sealed_len, pt_ms, max_resp_rows, 0 }, spo[3] = {0};
    if (h == NULL || h->shell == NULL || peer_id == NULL || in_sealed_env == NULL ||
        out_sealed_len == NULL || (out_sealed_buf == NULL && out_sealed_cap > 0u) ||
        adm_s_core_lifecycle_plan(4, spv, spo) != 0) return ADM_ERR_BAD_ARG;
    *out_sealed_len = 0u;
    if (out_kind_or_changed != NULL) *out_kind_or_changed = 0;
    if (out_skew != NULL) *out_skew = 0;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    if (!h->sealed || h->seal_kr < 1 || !h->shell->has_seal_ops) return ADM_ERR_UNSUPPORTED_PROFILE;

    uint8_t *raw_in = (uint8_t *)malloc(in_sealed_len);
    if (raw_in == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    size_t raw_in_len = 0u;
    int32_t st = adm_db_sync_open(h, (int32_t)spo[0], in_sealed_env, in_sealed_len, raw_in, in_sealed_len, &raw_in_len);
    if (st != ADM_OK) { free(raw_in); return st; }
    size_t plen = strlen(peer_id);
    int64_t cap_v[3] = { 2, (int64_t)plen, (int64_t)raw_in_len };
    int64_t rcap64 = adm_s_core_op_plan(4, NULL, 0, cap_v, NULL);
    uint8_t *req = (rcap64 > 0) ? (uint8_t *)malloc((size_t)rcap64) : NULL;
    if (req == NULL) { adm_seal_wipe_bytes(raw_in, in_sealed_len); free(raw_in); return ADM_ERR_CAPACITY_EXCEEDED; }
    int64_t sv[5] = { (int64_t)role, (int64_t)raw_in_len, pt_ms, max_resp_rows, 0 };
    int64_t pre = adm_s_admq_blob_frame(req, rcap64, 3, sv, (const uint8_t *)peer_id, (int64_t)plen);
    if (pre >= 17 && raw_in_len > 0u) memcpy(req + (size_t)sv[4], raw_in, raw_in_len);
    adm_seal_wipe_bytes(raw_in, in_sealed_len); free(raw_in);
    if (pre < 17) { free(req); return ADM_ERR_CAPACITY_EXCEEDED; }
    adm_put_le32(req + (size_t)pre, adm_crc32c(req, (size_t)pre));
    return sync_exec_and_seal_out(h, role == 0, (int32_t)spo[1], req, (size_t)pre + 4u, true,
                                  out_sealed_buf, out_sealed_cap, out_sealed_len, out_kind_or_changed, out_skew);
}

int32_t adm_db_sync_pass_sealed(AdmDbHandle *h, const char *peer_id, int64_t pass_id, int64_t budget_rts,
                                uint8_t *out_sealed_buf, size_t out_sealed_cap, size_t *out_sealed_len,
                                int32_t *out_kind, int32_t *out_skew) {
    if (h == NULL || h->shell == NULL || peer_id == NULL || pass_id < 0 || budget_rts < 0 ||
        out_sealed_len == NULL || (out_sealed_buf == NULL && out_sealed_cap > 0u)) return ADM_ERR_BAD_ARG;
    *out_sealed_len = 0u;
    if (out_kind != NULL) *out_kind = 0;
    if (out_skew != NULL) *out_skew = 0;
    if (!shell_check_direct_owner(h->shell)) return ADM_ERR_LOCKED;
    if (!h->sealed || h->seal_kr < 1 || !h->shell->has_seal_ops) return ADM_ERR_UNSUPPORTED_PROFILE;
    size_t plen = strlen(peer_id);
    int64_t spv[6] = { 1, 0, 0, pass_id, budget_rts, (int64_t)plen }, spo[3] = {0};
    int32_t vst = (int32_t)adm_s_core_lifecycle_plan(4, spv, spo);
    if (vst != ADM_OK) return vst;
    uint8_t *req = (uint8_t *)malloc((size_t)spo[2]);
    int64_t pv[2] = { pass_id, budget_rts };
    int64_t rn = (req == NULL) ? -1 : adm_s_admq_enc_op(req, spo[2], ((int64_t)ADM_OP_SYNC_PASS << 16) | 4, pv, (const uint8_t *)peer_id, (int64_t)plen);
    if (rn < 17) { free(req); return ADM_ERR_CAPACITY_EXCEEDED; }
    adm_put_le32(req + (size_t)rn, adm_crc32c(req, (size_t)rn));
    return sync_exec_and_seal_out(h, false, (int32_t)spo[1], req, (size_t)rn + 4u, false,
                                  out_sealed_buf, out_sealed_cap, out_sealed_len, out_kind, out_skew);
}

int32_t adm_db_set_durability_lost_cb(AdmDbHandle *h, AdmDurabilityLostFn cb, void *user_ctx) {
    if (h == NULL || h->shell == NULL) return ADM_ERR_BAD_ARG;
    AdmShell *sh = h->shell;
    if (!shell_check_direct_owner(sh)) return ADM_ERR_LOCKED;
    pthread_mutex_lock(&sh->adm_mu);
    h->dur_lost_cb = cb; h->dur_lost_ctx = user_ctx;
    while (h->dur_cb_inflight > 0u && !pthread_equal(h->dur_cb_tid, pthread_self())) pthread_cond_wait(&sh->adm_cv, &sh->adm_mu);
    pthread_mutex_unlock(&sh->adm_mu);
    return ADM_OK;
}

int32_t adm_db_close_with_loss(AdmDbHandle *h, uint64_t *out_from_lsn, uint64_t *out_to_lsn,
                               int32_t *out_had_loss) {
    if (out_from_lsn != NULL) *out_from_lsn = 0u;
    if (out_to_lsn != NULL) *out_to_lsn = 0u;
    if (out_had_loss != NULL) *out_had_loss = 0;
    if (h == NULL || h->shell == NULL) return ADM_ERR_BAD_ARG;
    AdmShell *sh = h->shell;
    if (!shell_check_direct_owner(sh)) return ADM_ERR_LOCKED;

    pthread_mutex_lock(&sh->adm_mu);
    if (h->dur_cb_inflight > 0u && pthread_equal(pthread_self(), h->dur_cb_tid)) {
        pthread_mutex_unlock(&sh->adm_mu); return ADM_ERR_LOCKED;
    }
    while (atomic_load_explicit(&h->state, memory_order_relaxed) == (int32_t)ADM_DB_DRAINING) {
        pthread_cond_wait(&sh->adm_cv, &sh->adm_mu);
    }
    int32_t cur_st = atomic_load_explicit(&h->state, memory_order_relaxed);
    if (cur_st == (int32_t)ADM_DB_CLOSING || cur_st == (int32_t)ADM_DB_CLOSED) {
        pthread_mutex_unlock(&sh->adm_mu); return ADM_ERR_BAD_ARG;
    }
    bool was_drained = (cur_st == (int32_t)ADM_DB_DRAINED);
    atomic_store_explicit(&h->state, (int32_t)ADM_DB_CLOSING, memory_order_release);
    (void)adm_s_ptr_table_op((uint8_t *)sh->live_dbs, (int64_t)sizeof(sh->live_dbs), (int64_t)(uintptr_t)h, 2);
    pthread_mutex_unlock(&sh->adm_mu);

    bool flush_lost = false;
    uint64_t lost_from = 0u, lost_to = 0u;
    int32_t close_err = ADM_OK;
    pthread_mutex_lock(&h->op_mu);
    if (!was_drained) {
        int64_t dv2[7] = { 2, h->dur_mode, h->store_h.writable, h->store_h.poisoned, (int64_t)h->appended_lsn, (int64_t)h->flushed_lsn, 0 };
        if (adm_s_core_lifecycle_plan(1, dv2, NULL) == 1) {
            int64_t nfl = 0;
            lost_from = h->flushed_lsn + 1u; lost_to = h->appended_lsn;
            if (db_flush_active_log(h, (int64_t)h->appended_lsn, false, &nfl) == ADM_OK) h->flushed_lsn = (uint64_t)nfl;
            else flush_lost = true;
        }
        pthread_mutex_lock(&sh->q_mu);
        bool can_close_engine = sh->thread_started && sh->thread_running && !sh->trapped;
        pthread_mutex_unlock(&sh->q_mu);
        bool engine_closed = (h->engine_handle <= 0);
        if (can_close_engine && h->engine_handle > 0) {
            int32_t cst = shell_call_cmd(sh, ADM_CMD_CLOSE, h->engine_handle, NULL, 0, false, NULL);
            if (cst == ADM_OK) { h->engine_handle = 0; engine_closed = true; }
            else close_err = cst;
        }
        int32_t rst = db_teardown_resources_locked(h, !(sh->direct_caller_mode && !engine_closed), false);
        if (close_err == ADM_OK && rst != ADM_OK) close_err = rst;
    }
    int32_t seal_err = seal_cleanup_db_handle(h);
    if (close_err == ADM_OK && seal_err != ADM_OK) close_err = seal_err;
    atomic_store_explicit(&h->state, (int32_t)ADM_DB_CLOSED, memory_order_release);
    pthread_mutex_unlock(&h->op_mu);

    pthread_mutex_lock(&sh->adm_mu);
    h->dur_lost_cb = NULL; h->dur_lost_ctx = NULL;
    while (h->dur_cb_inflight > 0u) pthread_cond_wait(&sh->adm_cv, &sh->adm_mu);
    pthread_mutex_unlock(&sh->adm_mu);
    pthread_mutex_destroy(&h->op_mu);
    db_free_dyn_tables(h);
    free(h);

    if (flush_lost) {
        if (out_from_lsn != NULL) *out_from_lsn = lost_from;
        if (out_to_lsn != NULL) *out_to_lsn = lost_to;
        if (out_had_loss != NULL) *out_had_loss = 1;
        return ADM_ERR_DURABILITY_LOST;
    }
    return close_err;
}

int32_t adm_db_close(AdmDbHandle *h) { return adm_db_close_with_loss(h, NULL, NULL, NULL); }

int32_t adm_db_destroy(AdmShell *shell, const char *db_name) {
    if (shell == NULL || db_name == NULL) return ADM_ERR_BAD_ARG;
    if (!shell_check_direct_owner(shell)) return ADM_ERR_LOCKED;
    char enc_name[ADM_MAX_ENC_NAME_BYTES + 1];
    if (adm_encode_name(db_name, enc_name, sizeof(enc_name)) == ADM_OK &&
        unmap_quarantine_is_edition_blocked(enc_name, NULL)) return ADM_ERR_UNMAP_FAILED;
    int32_t st = admit_reserve(shell, 1u, shell->destroy_allowance_bytes, 0u, false);
    if (st != ADM_OK) return st;
    st = (int32_t)adm_store_destroy_name(&shell->store, db_name);
    admit_release(shell, 1u, shell->destroy_allowance_bytes);
    return st;
}

int32_t adm_db_profile_level(const AdmShell *shell) {
    return (shell == NULL || shell->ops.profile_level == NULL) ? -1 : (int32_t)shell->ops.profile_level();
}

AdmStoreHandle *adm_db_store_handle(AdmDbHandle *h) { return (h != NULL) ? &h->store_h : NULL; }

/* adm_bridge_validate_store_id is exported directly by pure-Alien lib/db_mobile/host_codec_native.aln. */
int32_t adm_bridge_emit_hint(const char *store_id, const char *query_tag, uint64_t gen,
                             AdmLiveHintFn cb, void *user_ctx) {
    int32_t st = adm_bridge_validate_store_id(store_id);
    if (st != ADM_OK) return st;
    if (!adm_bridge_query_tag_valid(query_tag)) return ADM_ERR_BAD_ARG;
    if (cb != NULL) cb(user_ctx, store_id, query_tag, gen);
    return ADM_OK;
}

/* --------------------------------------------------------------------------
 * Standalone ADMH v1 Host Vector Lifecycle APIs (Addendum section 2.5)
 * -------------------------------------------------------------------------- */

static size_t encode_vec_meta(uint8_t *out, size_t cap, uint64_t inc_id, int64_t sid,
                              int64_t tid, uint64_t max_bytes, uint32_t flags, const char *imp_id) {
    if (!out || !imp_id || cap < 36u || cap > 65536u) return 0u;
    size_t max_il = cap - 36u, il = strnlen(imp_id, max_il + 1u);
    int64_t v[5] = { (int64_t)inc_id, sid, tid, (int64_t)max_bytes, (int64_t)flags };
    return (il > max_il) ? 0u : (size_t)adm_s_vec_meta_encode(out, (int64_t)cap, v, (const uint8_t *)imp_id, (int64_t)il);
}

/* Poison handle on malformed/undecodable post-commit receipt so committed backings are never
 * revoked while still referenced by the engine; adm_db_close tears down engine first (Opus M2; Sol #3). */
static void db_poison_handle_locked(AdmDbHandle *h) {
    if (h == NULL) return;
    h->store_h.poisoned = true;
    atomic_store_explicit(&h->state, (int32_t)ADM_DB_POISONED, memory_order_release);
}

typedef struct ExtVecReopenArg {
    AdmDbHandle *db; int fd; uint64_t file_size; const uint8_t *meta, *heap_buf; size_t meta_len, rlen;
    const char *imp_id, *stage_name; bool copy_mode, use_mmap, out_va_fallback, out_poison, out_revoked_clean;
    int64_t out_slot_tok; int32_t out_status; uint8_t rbuf[512];
} ExtVecReopenArg;

/* Classify a vector R1 C-ABI reply: returns 0 on OK ADMR, 1 on trap (must not revoke), -1 on abort/malformed. */
static int vec_classify_admr_reply(AdmShell *sh, int64_t arc, const uint8_t *rbuf, size_t rcap,
                                   size_t *out_rlen, int32_t *out_status, bool *out_poison, bool *out_abort) {
    bool has_err = (sh->ops.last_error != NULL && sh->ops.last_error() != NULL);
    uint32_t admr_st = 999u;
    AdmMvCur chk_cur;
    bool admr_ok = (!has_err && arc >= 0 && arc <= (int64_t)rcap) && parse_admr_header(rbuf, (size_t)arc, &admr_st, &chk_cur);
    int64_t cv[5] = { has_err, arc, (int64_t)rcap, admr_ok, (int64_t)admr_st }, co[3] = {0};
    int cls = (int)adm_s_classify_abi_reply(1, cv, co);
    *out_status = (int32_t)co[0]; *out_poison = (co[1] != 0); *out_abort = (co[2] != 0);
    if (cls == 0) *out_rlen = (size_t)arc;
    return cls;
}

static int64_t ext_cb_vec_reopen(AdmShell *sh, void *varg) {
    ExtVecReopenArg *a = (ExtVecReopenArg *)varg;
    a->out_slot_tok = 0; a->out_status = ADM_ERR_IO;
    a->out_va_fallback = a->out_poison = a->out_revoked_clean = false; a->rlen = 0u;
#ifndef ADM_NO_NATIVE_ENGINE
    if (!a->use_mmap) {
        if (sh->r1_vec_reopen_heap == NULL) { a->out_status = ADM_ERR_UNSUPPORTED_PROFILE; return -1; }
        int64_t arc = sh->r1_vec_reopen_heap(a->db->engine_handle, a->meta, (int64_t)a->meta_len,
                                             a->heap_buf, (int64_t)a->file_size, a->rbuf, (int64_t)sizeof(a->rbuf));
        bool abort_ev = false;
        int cls = vec_classify_admr_reply(sh, arc, a->rbuf, sizeof(a->rbuf), &a->rlen, &a->out_status, &a->out_poison, &abort_ev);
        return (cls >= 0) ? 0 : (arc < 0 ? arc : -1);
    }
    if (sh->r1_vec_reopen_ext == NULL) { a->out_status = ADM_ERR_UNSUPPORTED_PROFILE; return -1; }
    uint64_t res_id = 0u;
    int32_t vrc = alien_ext_bytes_va_reserve(a->file_size, &res_id);
    if (vrc != 0) { a->out_va_fallback = true; a->out_status = ADM_ERR_CAPACITY_EXCEEDED; return (int64_t)vrc; }
    size_t mlen = (size_t)a->file_size;
    int mflags = MAP_PRIVATE;
#if defined(MAP_POPULATE)
    mflags |= MAP_POPULATE;
#endif
    void *base = mmap(NULL, mlen, PROT_READ, mflags, a->fd, 0);
    int saved_errno = errno;
    if (base == MAP_FAILED) {
        (void)alien_ext_bytes_va_release(res_id);
        a->out_va_fallback = (saved_errno == ENOMEM);
        a->out_status = (saved_errno == ENOMEM) ? ADM_ERR_CAPACITY_EXCEEDED : ADM_ERR_IO;
        return -1;
    }
#if defined(MADV_NORMAL)
    (void)madvise(base, mlen, MADV_NORMAL);
#endif
    int64_t tok = alien_ext_bytes_register(base, mlen, a->db->db_incarnation_tag, ADM_EXT_BYTES_UNMAP_MUNMAP, res_id);
    if (tok <= 0) {
        a->out_status = ext_unmap_or_quarantine_raw(base, mlen, res_id, &a->db->store_h, &sh->store);
        a->out_va_fallback = (a->out_status == ADM_ERR_CAPACITY_EXCEEDED);
        return tok;
    }
    vec_pending_bind_set(tok, a->db->db_incarnation_tag, a->imp_id);
    int64_t arc = sh->r1_vec_reopen_ext(a->db->engine_handle, a->meta, (int64_t)a->meta_len, tok, a->rbuf, (int64_t)sizeof(a->rbuf));
    vec_pending_bind_clear();

    bool abort_ev = false;
    int cls = vec_classify_admr_reply(sh, arc, a->rbuf, sizeof(a->rbuf), &a->rlen, &a->out_status, &a->out_poison, &abort_ev);
    if (cls == 0 || cls == 1 || !abort_ev) { a->out_slot_tok = tok; return (cls >= 0) ? 0 : -1; }
    if (vec_revoke_token_and_cleanup(a->db, tok, a->copy_mode, a->stage_name, true) == ADM_OK) a->out_revoked_clean = true;
    else { a->out_slot_tok = tok; a->out_status = ADM_ERR_UNMAP_FAILED; }
    return (arc < 0) ? arc : -1;
#else
    (void)sh; a->out_status = ADM_ERR_UNSUPPORTED_PLATFORM; return -1;
#endif
}

typedef struct { int64_t engine_handle, sid; bool is_rebuild, out_poison; int32_t out_status; uint8_t rbuf[512]; size_t rlen; } ExtVecOpArg;

static int64_t ext_cb_vec_op(AdmShell *sh, void *varg) {
    ExtVecOpArg *a = (ExtVecOpArg *)varg;
    a->out_status = ADM_ERR_IO; a->out_poison = false; a->rlen = 0u;
    int64_t (*fn)(int64_t, int64_t, void *, int64_t) = a->is_rebuild ? sh->r1_vec_rebuild : sh->r1_vec_drop;
    if (fn == NULL) { a->out_status = ADM_ERR_UNSUPPORTED_PROFILE; return -1; }
    int64_t arc = fn(a->engine_handle, a->sid, a->rbuf, (int64_t)sizeof(a->rbuf));
    bool abort_ev = false;
    int cls = vec_classify_admr_reply(sh, arc, a->rbuf, sizeof(a->rbuf), &a->rlen, &a->out_status, &a->out_poison, &abort_ev);
    return (cls >= 0) ? 0 : (arc < 0 ? arc : -1);
}

typedef struct { int64_t engine_handle, sid; uint8_t *dst; size_t cap; int64_t out_rc; } ExtVecExportArg;

static int64_t ext_cb_vec_export(AdmShell *sh, void *varg) {
    ExtVecExportArg *a = (ExtVecExportArg *)varg;
    if (sh == NULL || sh->r1_vec_export == NULL) { a->out_rc = ADM_ABI_ERR_VEC_STUB; return -1; }
    a->out_rc = sh->r1_vec_export(a->engine_handle, a->sid, a->dst, (int64_t)a->cap);
    if (sh->ops.last_error != NULL && sh->ops.last_error() != NULL) a->out_rc = ADM_ABI_ERR_POISONED;
    return a->out_rc;
}

static bool read_all_fd_exact(int fd, uint8_t *buf, size_t len) {
    for (size_t off = 0u; off < len; ) {
        ssize_t r = read(fd, buf + off, len - off);
        if (r < 0) { if (errno == EINTR) continue; return false; }
        if (r == 0) return false;
        off += (size_t)r;
    }
    uint8_t extra = 0u; ssize_t er;
    do { er = read(fd, &extra, 1u); } while (er < 0 && errno == EINTR);
    return (er == 0);
}

static int32_t serve_vec_read_receipt(AdmShell *sh, int64_t eh, int64_t rlen_hint, uint8_t *rbuf, size_t rcap,
                                      size_t *out_rlen, uint32_t *out_admr_st, AdmMvCur *out_cur) {
    if (rlen_hint < (int64_t)ADM_ADMP_MIN_BYTES || rlen_hint > (int64_t)rcap) return ADM_ERR_UNKNOWN_OUTCOME;
    int64_t got = 0;
    int32_t rst = shell_call_cmd(sh, ADM_CMD_READ, eh, rbuf, (int64_t)rcap, false, &got);
    if (rst != ADM_OK) return rst;
    if (got != rlen_hint || !parse_admr_header(rbuf, (size_t)got, out_admr_st, out_cur)) return ADM_ERR_UNKNOWN_OUTCOME;
    *out_rlen = (size_t)got;
    return ADM_OK;
}

static int32_t db_vec_lock_preflight(AdmDbHandle *h, bool materialize, bool reject_sealed);

static int32_t serve_vec_exec_and_read(AdmDbHandle *h, int64_t op, void *ptr, int64_t len,
                                       void *meta, int64_t meta_len, uint8_t *rbuf, size_t rcap, size_t *out_rlen) {
    int64_t srv_rc = 0;
    int32_t cst = shell_call_serve_vec(h->shell, op, h->engine_handle, ptr, len, meta, meta_len, 0, &srv_rc);
    if (cst != ADM_OK) return cst;
    if (srv_rc < 0) return map_abi_error(srv_rc);
    uint32_t admr_st = 999u; AdmMvCur tmp_cur;
    int32_t rst2 = serve_vec_read_receipt(h->shell, h->engine_handle, srv_rc, rbuf, rcap, out_rlen, &admr_st, &tmp_cur);
    if (rst2 != ADM_OK) { db_poison_handle_locked(h); return rst2; }
    return (admr_st != ADM_ADMR_STATUS_OK) ? map_vec_admr_status(admr_st) : ADM_OK;
}

static bool vec_check_retired_id(const AdmDbHandle *h, const uint8_t *ret_ptr, size_t ret_len,
                                 bool had_old_map, const char *expected_old_map, char retired_id[96]) {
    retired_id[0] = '\0';
    if (h == NULL || (ret_ptr == NULL && ret_len > 0u)) return false;
    uint32_t cur_n = atomic_load_explicit(&h->mapped_seg_count, memory_order_relaxed);
    if ((h->mapped_segs == NULL && cur_n > 0u) ||
        adm_s_vec_check_retired((const uint8_t *)h->mapped_segs, (int64_t)((size_t)cur_n * 224u),
                                ret_ptr, (int64_t)ret_len,
                                had_old_map ? (const uint8_t *)expected_old_map : NULL,
                                had_old_map ? (int64_t)strlen(expected_old_map) : 0) == 0) {
        return false;
    }
    if (ret_len > 0u) { memcpy(retired_id, ret_ptr, ret_len); retired_id[ret_len] = '\0'; }
    return true;
}

static int32_t vec_reopen_try_mmap_locked(AdmDbHandle *h, ExtVecReopenArg *rarg, int *mfd, uint8_t mk,
                                          int64_t sid, uint64_t fsz, bool copy_mode, const char *imp_id,
                                          const char *stage_name, bool *want_mmap) {
    int64_t cb_rc = 0, out_st = 0;
    int32_t cst = shell_call_ext(h->shell, ext_cb_vec_reopen, rarg, &cb_rc);
    int64_t v[7] = { cst, rarg->out_va_fallback, rarg->out_poison, rarg->out_status,
                     rarg->out_revoked_clean, rarg->out_slot_tok, stage_name[0] != '\0' };
    int64_t act = adm_s_core_op_guard(5, v, &out_st);
    if (act < 0) { close(*mfd); *mfd = -1; db_poison_handle_locked(h); return ADM_ERR_UNKNOWN_OUTCOME; }
    if ((act & 16) != 0) { *want_mmap = false; return ADM_OK; }
    if ((act & 1) != 0) { close(*mfd); *mfd = -1; }
    if ((act & 2) != 0) (void)db_record_mapped_entry(h, mk, imp_id, copy_mode ? stage_name : NULL, sid, (size_t)fsz, rarg->out_slot_tok);
    if ((act & 4) != 0) db_poison_handle_locked(h);
    if ((act & 8) != 0) adm_store_vec_unlink_staged(&h->store_h, stage_name);
    return (int32_t)out_st;
}

static int32_t vec_reopen_try_heap_locked(AdmDbHandle *h, ExtVecReopenArg *rarg, int *mfd, int64_t sid, uint64_t fsz,
                                          uint64_t max_bytes, uint8_t *meta_buf, size_t meta_len,
                                          char stage_name[96], uint64_t *out_retain, uint64_t *out_reserved) {
    AdmShell *sh = h->shell;
    int64_t bres[2] = {0};
    uint8_t *hbuf = NULL;
    bool reserved = false;
    int32_t err = ADM_ERR_CAPACITY_EXCEEDED;
    if ((h->vec_heap_count >= ADM_MAX_SEG_META && !vec_heap_has_sid(h, sid)) ||
        adm_s_vec_heap_budget_check((int64_t)fsz, (int64_t)max_bytes, (int64_t)h->reserved_bytes,
                                    (int64_t)h->vec_heap_retained_bytes, bres) == 0 ||
        admit_reserve(sh, 0u, (uint64_t)bres[1], (uint64_t)bres[1], true) != ADM_OK) goto fail;
    reserved = true;
    uint64_t new_retain = (uint64_t)bres[0];
    if ((hbuf = (uint8_t *)malloc((size_t)fsz)) == NULL) goto fail;
    bool rok = read_all_fd_exact(*mfd, hbuf, (size_t)fsz);
    close(*mfd); *mfd = -1;
    if (stage_name[0] != '\0') { adm_store_vec_unlink_staged(&h->store_h, stage_name); stage_name[0] = '\0'; }
    if (!rok) { err = ADM_ERR_IO; goto fail; }
    if (sh->use_r1_direct) {
        rarg->use_mmap = false; rarg->heap_buf = hbuf;
        int64_t cb_rc = 0;
        err = shell_call_ext(sh, ext_cb_vec_reopen, rarg, &cb_rc);
        if (err == ADM_OK && rarg->out_poison) { db_poison_handle_locked(h); err = ADM_ERR_UNKNOWN_OUTCOME; }
        else if (err == ADM_OK) err = rarg->out_status;
    } else {
        err = serve_vec_exec_and_read(h, ADM_CMD_VEC_REOPEN_HEAP, hbuf, (int64_t)fsz, meta_buf, (int64_t)meta_len,
                                      rarg->rbuf, sizeof(rarg->rbuf), &rarg->rlen);
    }
    free(hbuf); hbuf = NULL;
    if (err != ADM_OK) goto fail;
    admit_release(sh, 0u, fsz);
    *out_retain = *out_reserved = new_retain;
    return ADM_OK;
fail:
    free(hbuf);
    if (reserved) admit_release(sh, 0u, (uint64_t)bres[1]);
    if (*mfd >= 0) { close(*mfd); *mfd = -1; }
    if (stage_name[0] != '\0') { adm_store_vec_unlink_staged(&h->store_h, stage_name); stage_name[0] = '\0'; }
    return err;
}

static int32_t vec_reopen_commit_receipt_locked(AdmDbHandle *h, const ExtVecReopenArg *rarg, uint8_t mk,
                                                int64_t sid, uint64_t fsz, bool copy_mode, const char *imp_id,
                                                const char *stage_name, bool did_heap, uint64_t heap_retain,
                                                uint64_t heap_res, bool had_old_map, const char *expected_old_map,
                                                int64_t *out_live_count, int64_t *out_shard_count) {
    uint32_t admr_st = 999u;
    AdmMvCur cur;
    int64_t rv[4] = {0};
    char retired_id[96];
    bool body_ok = parse_admr_header(rarg->rbuf, rarg->rlen, &admr_st, &cur) && admr_st == ADM_ADMR_STATUS_OK &&
                   adm_s_parse_vec_receipt(cur.p, (int64_t)cur.len, 0, rv) != 0 &&
                   vec_check_retired_id(h, cur.p + (size_t)rv[2], (size_t)rv[3], had_old_map, expected_old_map, retired_id);
    int64_t live_cnt = rv[0], shard_cnt = rv[1];
    size_t ret_len = (size_t)rv[3];
    int64_t cm_v[5] = { body_ok, rarg->out_slot_tok, shard_cnt, did_heap, ret_len > 0u };
    int64_t act = adm_s_core_op_guard(2, cm_v, NULL);
    if (act < 0) { db_poison_handle_locked(h); return ADM_ERR_UNKNOWN_OUTCOME; }
    if ((act & 1) != 0) {
        if ((act & 2) != 0) (void)db_record_mapped_entry(h, mk, imp_id, copy_mode ? stage_name : NULL, sid, (size_t)fsz, rarg->out_slot_tok);
        if ((act & 32) != 0 && heap_res > 0u) admit_release(h->shell, 0u, heap_res);
        db_poison_handle_locked(h);
        return ADM_ERR_UNKNOWN_OUTCOME;
    }
    int32_t rc = ADM_OK;
    if ((act & 2) != 0 && !db_record_mapped_entry(h, mk, imp_id, copy_mode ? stage_name : NULL, sid, (size_t)fsz, rarg->out_slot_tok)) { db_poison_handle_locked(h); return ADM_ERR_UNKNOWN_OUTCOME; }
    if ((act & 4) != 0) {
        int32_t ust = vec_revoke_token_and_cleanup(h, rarg->out_slot_tok, copy_mode, stage_name, false);
        if (ust != ADM_OK) { (void)db_record_mapped_entry(h, mk, imp_id, copy_mode ? stage_name : NULL, sid, (size_t)fsz, rarg->out_slot_tok); rc = ust; }
    }
    if ((act & 16) != 0 && !vec_heap_record_sid(h, sid, heap_retain)) { admit_release(h->shell, 0u, heap_res); db_poison_handle_locked(h); return ADM_ERR_UNKNOWN_OUTCOME; }
    if ((act & 32) != 0) admit_release(h->shell, 0u, heap_res);
    if ((act & 8) != 0) vec_heap_drop_sid(h, sid);
    if ((act & 64) != 0) { int32_t rst = db_revoke_mapped_seg_by_name(h, retired_id); if (rst != ADM_OK && rc == ADM_OK) rc = rst; }
    if (out_live_count != NULL) *out_live_count = live_cnt;
    if (out_shard_count != NULL) *out_shard_count = shard_cnt;
    return rc;
}

int32_t adm_db_vec_reopen_file(AdmDbHandle *h, int64_t sid, int64_t tid, const char *path,
                               uint64_t max_bytes, uint32_t import_flags,
                               int64_t *out_live_count, int64_t *out_shard_count) {
    int64_t vck[5] = { 0, sid, tid, (int64_t)max_bytes, (int64_t)import_flags };
    if (h == NULL || h->shell == NULL || path == NULL || path[0] == '\0' ||
        adm_s_core_policy(5, vck, NULL) == 0) return ADM_ERR_BAD_ARG;
    if (out_live_count != NULL) *out_live_count = 0;
    if (out_shard_count != NULL) *out_shard_count = 0;
    int32_t pst = db_vec_lock_preflight(h, false, false);
    if (pst != ADM_OK) return pst;

    int32_t rc = ADM_OK;
    AdmShell *sh = h->shell;
    if ((atomic_load_explicit(&h->ckpt_state, memory_order_acquire) & ADM_CKPT_ST_PUBLISH) != 0u) { rc = ADM_ERR_BUSY; goto unlock; }
    if (h->open_end_deferred && (rc = db_ensure_writable_materialized_locked(h, NULL)) != ADM_OK) goto unlock;
    uint32_t cur_mapped_n = atomic_load_explicit(&h->mapped_seg_count, memory_order_relaxed);
    int64_t vp_in[9] = {
        (int64_t)import_flags, 0, h->store_h.writable, h->sealed, sh->use_r1_direct, h->mmap_override,
        atomic_load_explicit(&sh->mmap_enabled, memory_order_acquire), h->mmap_active, (int64_t)cur_mapped_n
    }, vp_out[3] = {0};
    rc = (int32_t)adm_s_core_op_plan(2, NULL, 0, vp_in, vp_out);
    if (rc != ADM_OK) goto unlock;
    bool copy_mode = (vp_out[0] != 0), want_mmap = (vp_out[1] != 0);
    if ((want_mmap && !db_ensure_mapped_cap(h, cur_mapped_n + 1u)) ||
        (!want_mmap && h->vec_heap_count >= ADM_MAX_SEG_META && !vec_heap_has_sid(h, sid)) ||
        (h->vec_heap_count >= h->vec_heap_cap && h->vec_heap_cap < ADM_MAX_SEG_META &&
         !db_ensure_vec_heap_cap(h, h->vec_heap_count + 1u))) { rc = ADM_ERR_CAPACITY_EXCEEDED; goto unlock; }

    char expected_old_map[96], stage_name[96] = {0}, imp_id[96];
    bool had_old_map = db_find_mapped_name_for_sid_locked(h, sid, expected_old_map, sizeof(expected_old_map));
    uint64_t seq = h->vec_import_seq++, fsz = 0u;
    int mfd = -1;
    AdmStatus sst = adm_store_vec_open_and_stage(&h->store_h, path, copy_mode, seq, sid, &fsz, &mfd, stage_name, sizeof(stage_name));
    if (sst != ADM_OK) { rc = (int32_t)sst; goto unlock; }

    int64_t ifv[2] = { (int64_t)seq, sid };
    (void)adm_s_store_fmt_name((uint8_t *)imp_id, (int64_t)sizeof(imp_id), 1, ifv, NULL, 0);
    uint8_t meta_buf[256];
    size_t meta_len = encode_vec_meta(meta_buf, sizeof(meta_buf), h->db_incarnation_tag, sid, tid, max_bytes, import_flags, imp_id);
    if (meta_len == 0u) {
        close(mfd);
        if (stage_name[0] != '\0') adm_store_vec_unlink_staged(&h->store_h, stage_name);
        rc = ADM_ERR_BAD_ARG; goto unlock;
    }

    ExtVecReopenArg rarg = {
        .db = h, .fd = mfd, .file_size = fsz, .meta = meta_buf, .meta_len = meta_len,
        .imp_id = imp_id, .copy_mode = copy_mode, .stage_name = stage_name, .use_mmap = want_mmap
    };
    uint8_t mk = (uint8_t)vp_out[2];
    if (want_mmap) {
        rc = vec_reopen_try_mmap_locked(h, &rarg, &mfd, mk, sid, fsz, copy_mode, imp_id, stage_name, &want_mmap);
        if (rc != ADM_OK) goto unlock;
    }
    bool did_heap = false;
    uint64_t heap_retain = 0u, heap_res = 0u;
    if (!want_mmap) {
        did_heap = true;
        rc = vec_reopen_try_heap_locked(h, &rarg, &mfd, sid, fsz, max_bytes, meta_buf, meta_len, stage_name, &heap_retain, &heap_res);
        if (rc != ADM_OK) goto unlock;
    }
    rc = vec_reopen_commit_receipt_locked(h, &rarg, mk, sid, fsz, copy_mode, imp_id, stage_name,
                                          did_heap, heap_retain, heap_res, had_old_map, expected_old_map,
                                          out_live_count, out_shard_count);
unlock:
    pthread_mutex_unlock(&h->op_mu);
    return rc;
}

/* Shared preflight check + op_mu acquisition for vector rebuild/drop/export operations. */
static int32_t db_vec_lock_preflight(AdmDbHandle *h, bool materialize, bool reject_sealed) {
    AdmShell *sh = h->shell;
    if (!shell_check_direct_owner(sh)) return ADM_ERR_LOCKED;
    if (sh->ops.profile_level == NULL || sh->ops.profile_level() < 3) return ADM_ERR_UNSUPPORTED_PROFILE;
    pthread_mutex_lock(&h->op_mu);
    int64_t lv[7] = { 0, atomic_load_explicit(&h->state, memory_order_acquire), sh->thread_started,
                      h->engine_handle, h->vec_api_supported, reject_sealed, h->sealed };
    int32_t st = (int32_t)adm_s_core_op_plan(5, NULL, 0, lv, NULL);
    if (st == ADM_OK && materialize && h->open_end_deferred) st = db_ensure_writable_materialized_locked(h, NULL);
    if (st != ADM_OK) pthread_mutex_unlock(&h->op_mu);
    return st;
}

static int32_t vec_dispatch_export(AdmShell *sh, int64_t sid, ExtVecExportArg *earg) {
    if (sh->use_r1_direct) {
        int64_t cb_rc = 0;
        return shell_call_ext(sh, ext_cb_vec_export, earg, &cb_rc);
    }
    return shell_call_serve_vec(sh, ADM_CMD_VEC_EXPORT, earg->engine_handle,
                                earg->dst, (int64_t)earg->cap, NULL, 0, sid, &earg->out_rc);
}

static int32_t db_vec_rebuild_or_drop(AdmDbHandle *h, int64_t sid, bool is_rebuild,
                                      uint32_t *out_shards, uint64_t *out_live) {
    int64_t av[4] = { 1, sid, ADM_I61_MAX, 0 };
    if (h == NULL || h->shell == NULL || adm_s_core_lifecycle_plan(5, av, NULL) != 0) return ADM_ERR_BAD_ARG;
    if (out_shards != NULL) *out_shards = 0u;
    if (out_live != NULL) *out_live = 0u;
    int32_t pst = db_vec_lock_preflight(h, true, false);
    if (pst != ADM_OK) return pst;
    AdmShell *sh = h->shell;
    char expected_old_map[96], retired_id[96];
    bool had_old_map = db_find_mapped_name_for_sid_locked(h, sid, expected_old_map, sizeof(expected_old_map));
    ExtVecOpArg arg = { .engine_handle = h->engine_handle, .sid = sid, .is_rebuild = is_rebuild };
    int32_t est = ADM_OK;
    if (sh->use_r1_direct) {
        int64_t cb_rc = 0;
        est = shell_call_ext(sh, ext_cb_vec_op, &arg, &cb_rc);
        if (est == ADM_OK && arg.out_poison) { db_poison_handle_locked(h); est = ADM_ERR_UNKNOWN_OUTCOME; }
        else if (est == ADM_OK) est = arg.out_status;
    } else {
        est = serve_vec_exec_and_read(h, is_rebuild ? ADM_CMD_VEC_REBUILD : ADM_CMD_VEC_DROP,
                                      NULL, sid, NULL, 0, arg.rbuf, sizeof(arg.rbuf), &arg.rlen);
    }
    if (est != ADM_OK) { pthread_mutex_unlock(&h->op_mu); return est; }
    uint32_t admr_st = 999u; AdmMvCur cur; int64_t rv[4] = {0};
    bool body_ok = parse_admr_header(arg.rbuf, arg.rlen, &admr_st, &cur) && admr_st == ADM_ADMR_STATUS_OK &&
                   adm_s_parse_vec_receipt(cur.p, (int64_t)cur.len, is_rebuild ? 1 : 2, rv) != 0;
    const uint8_t *ret_ptr = body_ok ? (cur.p + (size_t)rv[2]) : NULL;
    size_t ret_len = body_ok ? (size_t)rv[3] : 0u;
    if (!body_ok || !vec_check_retired_id(h, ret_ptr, ret_len, had_old_map, expected_old_map, retired_id)) {
        db_poison_handle_locked(h); pthread_mutex_unlock(&h->op_mu); return ADM_ERR_UNKNOWN_OUTCOME;
    }
    vec_heap_drop_sid(h, sid);
    int32_t rc = (ret_len > 0u) ? db_revoke_mapped_seg_by_name(h, retired_id) : ADM_OK;
    if (is_rebuild) { if (out_shards != NULL) *out_shards = (uint32_t)rv[0]; if (out_live != NULL) *out_live = (uint64_t)rv[1]; }
    pthread_mutex_unlock(&h->op_mu);
    return rc;
}

int32_t adm_db_vec_rebuild(AdmDbHandle *h, int64_t sid, uint32_t *out_shards, uint64_t *out_live) { return db_vec_rebuild_or_drop(h, sid, true, out_shards, out_live); }
int32_t adm_db_vec_drop(AdmDbHandle *h, int64_t sid) { return db_vec_rebuild_or_drop(h, sid, false, NULL, NULL); }

int32_t adm_db_vec_export_file(AdmDbHandle *h, int64_t sid, const char *out_path) {
    int64_t av[4] = { 1, sid, (int64_t)UINT32_MAX, 0 };
    if (h == NULL || h->shell == NULL || out_path == NULL || out_path[0] == '\0' || adm_s_core_lifecycle_plan(5, av, NULL) != 0) return ADM_ERR_BAD_ARG;
    int32_t st = db_vec_lock_preflight(h, false, true);
    if (st != ADM_OK) return st;
    AdmShell *sh = h->shell;
    int pfd = -1; char leaf[256];
    AdmStatus pst = adm_store_vec_export_preflight(&h->store_h, out_path, &pfd, leaf, sizeof(leaf));
    if (pst != ADM_OK) { pthread_mutex_unlock(&h->op_mu); return (int32_t)pst; }
    uint32_t cur_n = atomic_load_explicit(&h->mapped_seg_count, memory_order_relaxed);
    int64_t midx = (cur_n > 0u) ? adm_s_mapped_find_sid((const uint8_t *)h->mapped_segs, (int64_t)((size_t)cur_n * 224u), (int64_t)cur_n, sid, 2) : -1;
    int64_t ec_in[3] = { midx >= 0, (midx >= 0) ? (int64_t)h->mapped_segs[(uint32_t)midx].byte_len : (int64_t)vec_heap_find_bytes(h, sid), (int64_t)ADM_ADMH_MAX_FILE_BYTES };
    size_t cap = (size_t)adm_s_core_op_plan(3, NULL, 0, ec_in, NULL);
    if (admit_reserve(sh, 0u, (uint64_t)cap, (uint64_t)cap, true) != ADM_OK) { close(pfd); pthread_mutex_unlock(&h->op_mu); return ADM_ERR_CAPACITY_EXCEEDED; }
    uint64_t res_cap = (uint64_t)cap;
    uint8_t *buf = (uint8_t *)malloc(cap);
    int32_t ret = ADM_ERR_CAPACITY_EXCEEDED;
    if (buf != NULL) {
        ExtVecExportArg earg = { .engine_handle = h->engine_handle, .sid = sid, .dst = buf, .cap = cap };
        int32_t cst = vec_dispatch_export(sh, sid, &earg);
        int64_t er_v[2] = { earg.out_rc, (int64_t)earg.cap }, need64 = 0, add_res = 0;
        int64_t er_c = (cst == ADM_OK) ? adm_s_classify_abi_reply(3, er_v, &need64) : (int64_t)cst;
        int64_t ev[4] = { cst, er_c, need64, (int64_t)res_cap };
        int64_t dec = adm_s_core_lifecycle_plan(3, ev, &add_res);
        if (dec == 1) {
            if (add_res > 0 && admit_reserve(sh, 0u, (uint64_t)add_res, (uint64_t)add_res, true) != ADM_OK) dec = ADM_ERR_CAPACITY_EXCEEDED;
            else {
                res_cap += (uint64_t)add_res;
                uint8_t *nbuf = (uint8_t *)realloc(buf, (size_t)need64);
                if (nbuf == NULL) dec = ADM_ERR_CAPACITY_EXCEEDED;
                else {
                    buf = nbuf; earg.dst = buf; earg.cap = (size_t)need64; earg.out_rc = 0;
                    cst = vec_dispatch_export(sh, sid, &earg);
                    er_v[0] = earg.out_rc; er_v[1] = (int64_t)earg.cap;
                    er_c = (cst == ADM_OK) ? adm_s_classify_abi_reply(3, er_v, &need64) : (int64_t)cst;
                    dec = (cst != ADM_OK) ? (int64_t)cst : ((er_c == 1) ? (int64_t)map_abi_error(earg.out_rc) : er_c);
                }
            }
        }
        ret = (dec == 0) ? (int32_t)adm_store_vec_export_commit(pfd, leaf, buf, (size_t)earg.out_rc) : (int32_t)dec;
        free(buf);
    }
    admit_release(sh, 0u, res_cap); close(pfd); pthread_mutex_unlock(&h->op_mu);
    return ret;
}

/* C-ABI compatibility shims preserving public adm_types.h adm_hc_* exports via hidden Typed Alien-S leaves. */
int32_t adm_hc_classify_edition_state(bool u, bool hc, uint32_t cm, uint32_t cc, uint64_t chb, bool hs, uint32_t sm, uint32_t sc, uint64_t shb, bool ev) {
    int64_t v[10] = { u, hc, cm, cc, (int64_t)chb, hs, sm, sc, (int64_t)shb, ev }; return (int32_t)adm_s_ed_classify_state(v);
}
int32_t adm_hc_map_err(int32_t kind, int64_t code) { return (kind == 2) ? -6 : (int32_t)adm_s_map_status(kind, code); }
int32_t adm_hc_map_abi_err(int64_t code) { return (int32_t)adm_s_map_status(2, code); }
int32_t adm_hc_seal_validate_key_cfg(bool hd, uint64_t dl, bool ha, uint64_t al, uint64_t g, bool hs, uint64_t sl, uint64_t mg) {
    int64_t v[8] = { hd, (int64_t)dl, ha, (int64_t)al, (int64_t)g, hs, (int64_t)sl, (int64_t)mg }; return (int32_t)adm_s_seal_key_cfg_check(v);
}
int64_t adm_hc_seal_inspect(int32_t mode, const uint8_t *buf, uint64_t len) {
    if (buf == NULL || len > ADM_ADMS_MAX_FILE_BYTES || (mode != 0 && mode != 1)) return 0;
    int64_t c = (mode == 0 && len == ADM_ADMN_SLOT_BYTES) ? (int64_t)adm_crc32c(buf, ADM_ADMN_SLOT_BYTES - 4u) : 0;
    return adm_s_admn_seg_meta_and_seal(mode + 1, buf, (int64_t)len, NULL, 0, &c);
}
int64_t adm_hc_mv_skip(const uint8_t *buf, uint64_t len, uint64_t pos) {
    return (len > ADM_ADMQ_MAX_BYTES || pos >= len) ? -1 : adm_s_mv_skip_one(buf, (int64_t)len, (int64_t)pos);
}
int32_t adm_hc_admr_header(const uint8_t *buf, uint32_t len, uint32_t crc, uint32_t *out_status) {
    int64_t st = 0, r = (out_status != NULL) ? adm_s_admr_verify_hdr(buf, (int64_t)len, (int64_t)crc, &st) : 0;
    if (r != 0) *out_status = (uint32_t)st;
    return (int32_t)r;
}
int32_t adm_hc_admq_policy(int32_t prof, const uint8_t *buf, uint32_t len, uint32_t crc, uint32_t *out_op) {
    int64_t op = 0, r = adm_s_admq_policy(prof, buf, (int64_t)len, (int64_t)crc, &op);
    if (out_op != NULL && r >= 0) *out_op = (uint32_t)op;
    return (int32_t)r;
}
int32_t adm_hc_find_manifest_seg_meta(const uint8_t *slot, uint64_t slen, const char *nm, uint64_t *ol, uint32_t *oc) {
    int64_t o[2] = {0};
    if (!slot || !nm || !ol || !oc || slen != ADM_ADMN_SLOT_BYTES) return 0;
    size_t nlen = strnlen(nm, 33u);
    if (nlen < 1u || nlen > 32u || !adm_s_admn_seg_meta_and_seal(0, slot, (int64_t)slen, (const uint8_t *)nm, (int64_t)nlen, o)) return 0;
    *ol = (uint64_t)o[0]; *oc = (uint32_t)o[1]; return 1;
}
int32_t adm_hc_verify_adrs_step(int32_t m, const uint8_t *p0, uint64_t il, const uint8_t *p1,
                                uint64_t a0, uint32_t a1, uint32_t a2, uint32_t f, void *io) {
    int64_t v[6] = { 0 }, ab[5] = { (int64_t)a0, (int64_t)a1, (int64_t)a2, (int64_t)f, (int64_t)il };
    int64_t ilen = (p0 != NULL && io != NULL) ? adm_s_hc_adrs_io(2, m, NULL, 0, ab, NULL) : 0;
    if (ilen == 0 || !adm_s_hc_adrs_io(0, m, (uint8_t *)io, ilen, ab, v) ||
        !adm_s_adrs_verify_step(m, p0, (int64_t)il, p1, (m == 0) ? (int64_t)a1 : 0, v)) return 0;
    return (int32_t)adm_s_hc_adrs_io(1, m, (uint8_t *)io, ilen, ab, v);
}
int32_t adm_hc_verify_sealed_inner_v1(const uint8_t *pt, uint64_t n, int32_t k, uint64_t ml, uint32_t crc) {
    if (!pt || n < ADM_ADMS_MIN_BYTES || n > ADM_ADMS_MAX_FILE_BYTES) return 0;
    int64_t v[4] = { k, (int64_t)ml, (int64_t)crc, (int64_t)adm_crc32c(pt, (size_t)n - 4u) };
    return (int32_t)adm_s_verify_sealed_inner_v1(pt, (int64_t)n, v);
}
uint64_t adm_hc_encode_vec_meta(uint8_t *out, uint64_t cap, uint64_t inc, int64_t sid, int64_t tid,
                                uint64_t mb, uint32_t fl, const char *imp) {
    return (uint64_t)encode_vec_meta(out, (cap > (uint64_t)INT64_MAX) ? (size_t)INT64_MAX : (size_t)cap, inc, sid, tid, mb, fl, imp);
}
