/*
 * ext/db_mobile/android/adm_jni.c -- Thin C11 JNI shell for AlienDB Mobile Android.
 *
 * Pure handle/generation packing, strict RFC 3629 UTF-8 & bridge-ident validation,
 * unsigned u64 durability-loss range accumulation, shell/DB slot table state machines,
 * and length/range validators live in Typed Alien-S (`lib/db_mobile/adm_jni_leaf_s.aln`).
 * Byte-op and DB-create dispatch plans (pin, response, wipe) with out-array/sync-step/heap prechecks, open-mode
 * prechecks and variant selection with AdmOpenOpts/AdmOpenOptsV2 layout planning, sealed-key copy planning with
 * AdmSealKeyConfig layout, scalar entrypoint prechecks and result maps, and owner-id claiming live in Typed Alien-S
 * (`adm_jni_shell_leaf_s.aln`). This shell owns only mutex locking, JNI region copies (zero pins), and C core calls.
 */

#define _POSIX_C_SOURCE 200809L

#include <jni.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "adm_core.h"
#include "adm_jni_leaf_s.h"

#if defined(__GNUC__) || defined(__clang__)
/* Weak references so stub-only JNI link smoke tests without adm_core.c resolve cleanly. */
#pragma weak adm_db_create_sealed
#pragma weak adm_db_open_sealed
#pragma weak adm_db_manifest_generation
#pragma weak adm_db_sync_seal
#pragma weak adm_db_sync_open
#pragma weak adm_db_sync_pass_sealed
#pragma weak adm_db_sync_step_sealed
#pragma weak adm_shell_set_mmap_enabled
#pragma weak adm_shell_mmap_enabled
#pragma weak adm_db_open_with_opts
#pragma weak adm_db_open_with_opts2
#pragma weak adm_db_set_seg_format
#pragma weak adm_db_request_ckpt_cancel
#pragma weak adm_db_mapped_segment_count
#endif

#define ADM_JNI_U60_MAX          ((int64_t)((1ULL << 60) - 1ULL))
#define ADM_JNI_MAX_SHELLS       16u
#define ADM_JNI_MAX_DBS          64u
#define ADM_JNI_MAX_PATH_BYTES   4096u
#define ADM_JNI_MAX_NAME_BYTES   128u
#define ADM_JNI_MAX_BRIDGE_BYTES 64u
#define ADM_JNI_MAX_REQ_BYTES    (16u * 1024u * 1024u)
#define ADM_JNI_MAX_RESP_BYTES   (4u * 1024u * 1024u)

enum { ADM_JNI_DUR_RECORD = 0, ADM_JNI_DUR_POLL = 1 };
enum {
    ADM_JNI_SH_INSTALL = 0, ADM_JNI_SH_ACQUIRE = 1, ADM_JNI_SH_RELEASE = 2,
    ADM_JNI_SH_DESTROY = 3, ADM_JNI_SH_DEC_DBS = 4, ADM_JNI_SH_ON_DB_PUB = 5
};
enum {
    ADM_JNI_DB_ACQUIRE = 0, ADM_JNI_DB_RELEASE = 1, ADM_JNI_DB_SET_RESP = 2,
    ADM_JNI_DB_CLOSE = 3, ADM_JNI_DB_PUBLISH = 4, ADM_JNI_DB_POLL_LOSS = 5, ADM_JNI_DB_CKPT_CANCEL = 6
};
enum { ADM_JNI_CHK_BYTES = 0, ADM_JNI_CHK_RESP = 4, ADM_JNI_CHK_SH_CREATE = 5, ADM_JNI_CHK_JSTR = 9,
       ADM_JNI_CHK_RAND_LEN = 11 };

/* Opaque, 8-byte-aligned Typed Alien-S storage: the shell slot (24B), durability-loss state (24B), and DB slot (48B)
 * field layouts live only in the adm_jni_s_shell_op / adm_jni_s_dur_loss_op / adm_jni_s_db_op docblocks. */
typedef struct { uint64_t words[3]; } AdmJniShellSlot;
typedef struct { uint64_t words[3]; } AdmJniDurLossState;
typedef struct { uint64_t words[6]; } AdmJniDbSlot;

typedef struct {
    uint8_t          did[ADM_SEAL_DB_ID_BYTES], ar[ADM_SEAL_KEY_BYTES], sy[ADM_SEAL_KEY_BYTES];
    AdmSealKeyConfig cfg;
} AdmJniSealKeys;

/* Borrowed JNI seal-key arguments shared by the sealed create/open entrypoints. */
typedef struct {
    jbyteArray db_id, dek_atrest, dek_sync;
    jlong      group_id, min_gen;
} AdmJniKeyArgs;

/* Pinned DB slot fields: the io[4] words written in place by the adm_jni_s_db_op acquire op. */
typedef struct {
    int64_t             idx;
    AdmDbHandle        *dbh;
    uint8_t            *resp;
    AdmJniDurLossState *dur;
} AdmJniDbRef;

/* Open-options union filled by adm_jni_s_open_plan. */
typedef union {
    AdmOpenOpts   o1;
    AdmOpenOptsV2 o2;
} AdmJniOpenOpts;

typedef enum {
    ADM_JNI_OP_EXEC_RAW = 0, ADM_JNI_OP_WRITE_RAW = 1, ADM_JNI_OP_CHECKPOINT = 2, ADM_JNI_OP_SYNC_DURABLE = 3,
    ADM_JNI_OP_SYNC_SEAL = 4, ADM_JNI_OP_SYNC_OPEN = 5, ADM_JNI_OP_SYNC_PASS = 6, ADM_JNI_OP_SYNC_STEP = 7,
    ADM_JNI_OP_CREATE = 8, ADM_JNI_OP_CREATE_SEALED = 9
} AdmJniBytesOpKind;
enum { ADM_JNI_PLAN_REQ = 1, ADM_JNI_PLAN_NAME = 2, ADM_JNI_PLAN_WIPE = 16, ADM_JNI_PLAN_WIPE_RESP = 64,
       ADM_JNI_PLAN_SHELL = 128 };
enum { ADM_JNI_OPEN_PLAIN = 1, ADM_JNI_OPEN_OPTS = 2, ADM_JNI_OPEN_OPTS2 = 3, ADM_JNI_OPEN_SEALED = 4 };
/* scalar_call kinds (the adm_jni_s_call_pre/post flag-table index): shell-pinned 0..5, then DB-pinned 6..10. */
enum {
    ADM_JNI_SC_DESTROY_DB = 0, ADM_JNI_SC_PROFILE, ADM_JNI_SC_DUR_CLASS, ADM_JNI_SC_FREE_SPACE, ADM_JNI_SC_SET_MMAP,
    ADM_JNI_SC_MMAP, ADM_JNI_SC_FLUSH, ADM_JNI_SC_DUR_CB, ADM_JNI_SC_MANIFEST_GEN, ADM_JNI_SC_MAPPED, ADM_JNI_SC_SEG_FMT
};
/* copy_jstring_utf8 modes: a non-empty name, or a bridge store_id / query_tag ident (adm_jni_s_valid_bridge_ident). */
enum { ADM_JNI_STR_NAME = -1, ADM_JNI_STR_STORE_ID = 0, ADM_JNI_STR_TAG = 1 };

/* Compile-time LP64/ABI pinning for all structs, fields, sizes, and constants mirrored in the adm_jni_s_* leaves. */
#define ADM_JNI_FSZ(T, f) sizeof(((const T *)0)->f)
#define ADM_JNI_FLD(T, f, off, w) (offsetof(T, f) == (off) && ADM_JNI_FSZ(T, f) == (w))
_Static_assert(sizeof(uintptr_t) == 8u && sizeof(size_t) == 8u && sizeof(void *) == 8u &&
               sizeof(bool) == 1u && sizeof(jint) == 4u && sizeof(jlong) == 8u &&
               ADM_JNI_MAX_SHELLS == 16u && ADM_JNI_MAX_DBS == 64u && ADM_JNI_MAX_BRIDGE_BYTES == 64u &&
               ADM_JNI_MAX_RESP_BYTES == 4194304u && ADM_JNI_U60_MAX == INT64_C(1152921504606846975) &&
               ADM_SEAL_KEY_BYTES == 32u && ADM_SEAL_DB_ID_BYTES == 32u &&
               ADM_OK == 0 && ADM_ERR_BAD_ARG == -1 && ADM_ERR_LOCKED == -5 && ADM_ERR_WRONG_KEY == -19,
               "LP64/constant ABI drift");
_Static_assert(sizeof(AdmJniShellSlot) == 24u && sizeof(AdmJniDurLossState) == 24u && sizeof(AdmJniDbSlot) == 48u &&
               _Alignof(AdmJniShellSlot) == 8u && _Alignof(AdmJniDurLossState) == 8u && _Alignof(AdmJniDbSlot) == 8u &&
               _Alignof(AdmJniSealKeys) == 8u, "opaque Typed Alien-S slot/state/key size or alignment drift");
_Static_assert(ADM_JNI_DUR_RECORD == 0 && ADM_JNI_DUR_POLL == 1 &&
               ADM_JNI_SH_INSTALL == 0 && ADM_JNI_SH_ACQUIRE == 1 && ADM_JNI_SH_RELEASE == 2 &&
               ADM_JNI_SH_DESTROY == 3 && ADM_JNI_SH_DEC_DBS == 4 && ADM_JNI_SH_ON_DB_PUB == 5 &&
               ADM_JNI_DB_ACQUIRE == 0 && ADM_JNI_DB_RELEASE == 1 && ADM_JNI_DB_SET_RESP == 2 &&
               ADM_JNI_DB_CLOSE == 3 && ADM_JNI_DB_PUBLISH == 4 && ADM_JNI_DB_POLL_LOSS == 5 &&
               ADM_JNI_DB_CKPT_CANCEL == 6 && ADM_JNI_CHK_BYTES == 0 &&
               ADM_JNI_CHK_RESP == 4 && ADM_JNI_CHK_SH_CREATE == 5 && ADM_JNI_CHK_JSTR == 9 &&
               ADM_JNI_CHK_RAND_LEN == 11 && ADM_JNI_OP_CREATE_SEALED == 9 && ADM_JNI_SC_SEG_FMT == 10 &&
               ADM_JNI_PLAN_REQ == 1 && ADM_JNI_PLAN_NAME == 2 && ADM_JNI_PLAN_WIPE == 16 &&
               ADM_JNI_OPEN_PLAIN == 1 && ADM_JNI_OPEN_OPTS == 2 && ADM_JNI_OPEN_OPTS2 == 3 &&
               ADM_JNI_OPEN_SEALED == 4 && ADM_JNI_PLAN_WIPE_RESP == 64 && ADM_JNI_PLAN_SHELL == 128 &&
               ADM_ERR_UNSUPPORTED_PLATFORM == -12 && ADM_ERR_UNSUPPORTED_PROFILE == -17 &&
               ADM_ERR_CAPACITY_EXCEEDED == -11 && ADM_ERR_UNKNOWN_OUTCOME == -14 && ADM_ERR_BAD_RECORD == -2 &&
               ADM_ERR_IO == -16, "adm_jni_s op/mode/plan selector drift");
_Static_assert(sizeof(AdmJniDbRef) == 32u && ADM_JNI_FLD(AdmJniDbRef, idx, 0u, 8u) &&
               ADM_JNI_FLD(AdmJniDbRef, dbh, 8u, 8u) && ADM_JNI_FLD(AdmJniDbRef, resp, 16u, 8u) &&
               ADM_JNI_FLD(AdmJniDbRef, dur, 24u, 8u),
               "AdmJniDbRef io[4] ABI drift");
_Static_assert(sizeof(AdmJniOpenOpts) == 40u && sizeof(AdmOpenOpts) == 24u && sizeof(AdmOpenOptsV2) == 40u &&
               ADM_JNI_FLD(AdmOpenOpts, require_writable, 0u, 4u) && ADM_JNI_FLD(AdmOpenOpts, mmap_override, 4u, 4u) &&
               ADM_JNI_FLD(AdmOpenOpts, open_defs_mv, 8u, 8u) && ADM_JNI_FLD(AdmOpenOpts, open_defs_mv_len, 16u, 8u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, struct_size, 0u, 4u) && ADM_JNI_FLD(AdmOpenOptsV2, abi_version, 4u, 4u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, require_writable, 8u, 4u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, mmap_override, 12u, 4u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, open_defs_mv, 16u, 8u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, open_defs_mv_len, 24u, 8u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, open_verify, 32u, 4u) &&
               ADM_JNI_FLD(AdmOpenOptsV2, seg_format_override, 36u, 4u) && ADM_OPEN_OPTS_V2_VERSION == 2u,
               "AdmOpenOpts/AdmOpenOptsV2 ABI drift");
_Static_assert(sizeof(AdmJniSealKeys) == 160u && ADM_JNI_FLD(AdmJniSealKeys, did, 0u, 32u) &&
               ADM_JNI_FLD(AdmJniSealKeys, ar, 32u, 32u) && ADM_JNI_FLD(AdmJniSealKeys, sy, 64u, 32u) &&
               ADM_JNI_FLD(AdmJniSealKeys, cfg, 96u, 64u) && ADM_JNI_FLD(AdmSealKeyConfig, db_id, 0u, 8u) &&
               ADM_JNI_FLD(AdmSealKeyConfig, db_id_len, 8u, 8u) && ADM_JNI_FLD(AdmSealKeyConfig, dek_atrest, 16u, 8u) &&
               ADM_JNI_FLD(AdmSealKeyConfig, dek_atrest_len, 24u, 8u) &&
               ADM_JNI_FLD(AdmSealKeyConfig, group_id, 32u, 8u) && ADM_JNI_FLD(AdmSealKeyConfig, dek_sync, 40u, 8u) &&
               ADM_JNI_FLD(AdmSealKeyConfig, dek_sync_len, 48u, 8u) &&
               ADM_JNI_FLD(AdmSealKeyConfig, min_generation, 56u, 8u), "AdmJniSealKeys/AdmSealKeyConfig ABI drift");
#undef ADM_JNI_FSZ
#undef ADM_JNI_FLD

static pthread_mutex_t g_adm_jni_mu = PTHREAD_MUTEX_INITIALIZER;
static AdmJniShellSlot g_shells[ADM_JNI_MAX_SHELLS];
static AdmJniDbSlot    g_dbs[ADM_JNI_MAX_DBS];
static int64_t         g_next_gen = 1;
static _Thread_local uint64_t g_thread_owner;
static uint64_t        g_last_owner;

static void adm_jni_dur_lost_cb(void *user_ctx, uint64_t from_lsn, uint64_t to_lsn) {
    AdmJniDurLossState *st = (AdmJniDurLossState *)user_ctx;
    if (st == NULL) return;
    pthread_mutex_lock(&g_adm_jni_mu);
    (void)adm_jni_s_dur_loss_op((uint8_t *)st, (int64_t)sizeof(*st), ADM_JNI_DUR_RECORD,
                                (int64_t)from_lsn, (int64_t)to_lsn, NULL);
    pthread_mutex_unlock(&g_adm_jni_mu);
}

/* Run one Typed Alien-S DB (`is_db`) or shell slot-table op under the global JNI mutex. */
static int64_t locked_op(bool is_db, int64_t op, int64_t arg0, int64_t arg1, int64_t *io) {
    pthread_mutex_lock(&g_adm_jni_mu);
    int64_t r = is_db ? adm_jni_s_db_op((uint8_t *)g_dbs, (int64_t)sizeof(g_dbs), op, arg0, arg1, io)
                      : adm_jni_s_shell_op((uint8_t *)g_shells, (int64_t)sizeof(g_shells), op, arg0, arg1, io);
    pthread_mutex_unlock(&g_adm_jni_mu);
    return r;
}

/* Read a nullable array length (0 for NULL); false for a NULL env or when a JNI exception is pending or raised. */
static bool jarray_len(JNIEnv *env, jobject arr, jsize *out_n) {
    *out_n = 0;
    if (env == NULL || (*env)->ExceptionCheck(env)) return false;
    if (arr != NULL) *out_n = (*env)->GetArrayLength(env, arr);
    return !(*env)->ExceptionCheck(env);
}

static bool jarray_len_ok(JNIEnv *env, jobject arr, jsize min_len) {
    jsize n = 0;
    return arr != NULL && jarray_len(env, arr, &n) && n >= min_len;
}

/* Write the first n (1 or 3; 0 writes nothing) of { a, b, c } when arr holds at least n ints; false for a NULL env
 * or when a JNI exception is pending afterwards. */
static bool write_int3n(JNIEnv *env, jintArray arr, jsize n, int32_t a, int32_t b, int32_t c) {
    jint vals[3] = { (jint)a, (jint)b, (jint)c };
    if (n > 0 && n <= 3 && jarray_len_ok(env, arr, n)) (*env)->SetIntArrayRegion(env, arr, 0, n, vals);
    return env != NULL && !(*env)->ExceptionCheck(env);
}

static bool write_longs(JNIEnv *env, jlongArray arr, const jlong *vals, jsize n) {
    if (!jarray_len_ok(env, arr, n)) return false;
    (*env)->SetLongArrayRegion(env, arr, 0, n, vals);
    return !(*env)->ExceptionCheck(env);
}

/* Copy a strict UTF-8 (no NUL) jstring into dst for an ADM_JNI_STR_* mode; returns ADM_OK or ADM_ERR_BAD_ARG. */
static int32_t copy_jstring_utf8(JNIEnv *env, jstring jstr, char *dst, size_t cap, int mode) {
    if (env == NULL || jstr == NULL || dst == NULL || (*env)->ExceptionCheck(env)) return ADM_ERR_BAD_ARG;
    jsize char_len = (*env)->GetStringLength(env, jstr);
    if ((*env)->ExceptionCheck(env)) return ADM_ERR_BAD_ARG;
    jsize utf_len = (*env)->GetStringUTFLength(env, jstr);
    if ((*env)->ExceptionCheck(env) || (mode == ADM_JNI_STR_NAME && utf_len == 0) ||
        adm_jni_s_check_args(ADM_JNI_CHK_JSTR, (int64_t)char_len, (int64_t)utf_len, (int64_t)cap, 0) != 0) {
        return ADM_ERR_BAD_ARG;
    }
    if (char_len > 0) {
        (*env)->GetStringUTFRegion(env, jstr, 0, char_len, dst);
        if ((*env)->ExceptionCheck(env)) return ADM_ERR_BAD_ARG;
    }
    dst[(size_t)utf_len] = '\0';
    bool ok = adm_jni_s_valid_utf8_no_nul((const uint8_t *)dst, (int64_t)utf_len) != 0 &&
        (mode == ADM_JNI_STR_NAME || adm_jni_s_valid_bridge_ident((const uint8_t *)dst, (int64_t)utf_len, mode) != 0);
    return ok ? ADM_OK : ADM_ERR_BAD_ARG;
}

static int32_t check_jbytes_len(JNIEnv *env, jbyteArray arr, size_t min_len, size_t max_len, size_t *out_len) {
    jsize n = 0;
    int32_t rc = !jarray_len(env, arr, &n) ? ADM_ERR_BAD_ARG
        : (int32_t)adm_jni_s_check_args(ADM_JNI_CHK_BYTES, n, (int64_t)min_len, (int64_t)max_len, arr != NULL);
    *out_len = rc == ADM_OK ? (size_t)n : 0u;
    return rc;
}

static int32_t copy_jbytes_checked(JNIEnv *env, jbyteArray arr, size_t n, uint8_t **out_buf) {
    *out_buf = NULL;
    if (n == 0u) return ADM_OK;
    uint8_t *buf = (uint8_t *)malloc(n);
    if (buf == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
    (*env)->GetByteArrayRegion(env, arr, 0, (jsize)n, (jbyte *)buf);
    if ((*env)->ExceptionCheck(env)) { free(buf); return ADM_ERR_BAD_ARG; }
    *out_buf = buf;
    return ADM_OK;
}

/* Copy an ADM_OK response into a new Java byte[]: *rc becomes the leaf length/NULL-buffer verdict, or oom_rc
 * when the JNI allocation or copy fails or cannot start (NULL env or an already pending exception). */
static jbyteArray finish_jbyte_resp(JNIEnv *env, int32_t *rc, const uint8_t *buf, size_t len,
                                    int32_t oom_rc, int32_t oversize_rc) {
    if (*rc != ADM_OK) return NULL;
    *rc = (int32_t)adm_jni_s_check_args(ADM_JNI_CHK_RESP, (int64_t)len, buf != NULL ? 1 : 0, oom_rc, oversize_rc);
    bool live = *rc == ADM_OK && env != NULL && !(*env)->ExceptionCheck(env);
    jbyteArray out = live ? (*env)->NewByteArray(env, (jsize)len) : NULL;
    if (out != NULL && !(*env)->ExceptionCheck(env) && len > 0u) {
        (*env)->SetByteArrayRegion(env, out, 0, (jsize)len, (const jbyte *)buf);
    }
    if (out != NULL && (*env)->ExceptionCheck(env)) {
        (*env)->DeleteLocalRef(env, out);
        out = NULL;
    }
    if (*rc == ADM_OK && out == NULL) *rc = oom_rc;
    return out;
}

/* Wipe the contiguous did/ar/sy key bytes (the cfg tail holds only pointers, lengths, and ids). */
static void wipe_seal_keys(AdmJniSealKeys *k) {
    adm_seal_wipe_bytes((uint8_t *)k, offsetof(AdmJniSealKeys, cfg));
}

/* Copy the did/ar/(optional) sy keys picked by adm_jni_s_seal_plan, which validates the u60 ids and key lengths
 * and points cfg at the key buffers; wipes every key byte on failure. */
static int32_t copy_seal_keys(JNIEnv *env, const AdmJniKeyArgs *ka, AdmJniSealKeys *k) {
    memset(k, 0, sizeof(*k));
    jbyteArray arrs[3] = { ka->db_id, ka->dek_atrest, ka->dek_sync };
    uint8_t *dst[3] = { k->did, k->ar, k->sy };
    int64_t lens[3] = { 0, 0, 0 };
    for (int i = 0; i < 3; i++) {
        jsize n = 0;
        if (!jarray_len(env, arrs[i], &n)) return ADM_ERR_BAD_ARG;
        lens[i] = n;
    }
    int64_t mask = adm_jni_s_seal_plan((uint64_t *)k, (int64_t)sizeof(*k), lens, (int64_t)ka->group_id,
                                       (int64_t)ka->min_gen);
    if (mask >= 0 && (mask & 3) != 3) mask = ADM_ERR_BAD_ARG;
    for (int i = 0; i < 3 && mask > 0; i++) {
        if ((mask & (INT64_C(1) << i)) == 0) continue;
        (*env)->GetByteArrayRegion(env, arrs[i], 0, ADM_SEAL_KEY_BYTES, (jbyte *)dst[i]);
        if ((*env)->ExceptionCheck(env)) mask = ADM_ERR_BAD_ARG;
    }
    if (mask < 0) wipe_seal_keys(k);
    return mask < 0 ? (int32_t)mask : ADM_OK;
}

/* Pin a shell (in_flight++), filling sh = { idx, gen } for release_shell; NULL for a stale handle. */
static AdmShell *acquire_shell(jlong handle, int64_t sh[2]) {
    return (AdmShell *)(uintptr_t)locked_op(false, ADM_JNI_SH_ACQUIRE, handle, 0, sh);
}

static void release_shell(const int64_t sh[2]) {
    (void)locked_op(false, ADM_JNI_SH_RELEASE, sh[0], sh[1], NULL);
}

static void release_db_slot(int64_t idx) {
    (void)locked_op(true, ADM_JNI_DB_RELEASE, idx, 0, NULL);
}

/* Pin a DB slot for the owner thread, lazily attaching its 4 MiB response buffer (OOM keeps the slot pinned). */
static int32_t acquire_db_slot(jlong db_handle, bool want_resp, AdmJniDbRef *ref) {
    int32_t err = (int32_t)locked_op(true, ADM_JNI_DB_ACQUIRE, db_handle, (int64_t)g_thread_owner, (int64_t *)ref);
    if (err != ADM_OK) return err;
    if (want_resp && ref->resp == NULL) {
        ref->resp = (uint8_t *)malloc(ADM_JNI_MAX_RESP_BYTES);
        if (ref->resp == NULL) return ADM_ERR_CAPACITY_EXCEEDED;
        (void)locked_op(true, ADM_JNI_DB_SET_RESP, ref->idx, (int64_t)(uintptr_t)ref->resp, NULL);
    }
    return ADM_OK;
}

static jint close_db_impl(JNIEnv *env, jlong db_handle, jlongArray out_loss_range) {
    int64_t io[5] = { 0, 0, 0, 0, 0 };
    int32_t err = (int32_t)locked_op(true, ADM_JNI_DB_CLOSE, db_handle, (int64_t)g_thread_owner, io);
    if (err != ADM_OK) return (jint)err;
    AdmJniDurLossState *dur_state = (AdmJniDurLossState *)(uintptr_t)io[1];

    /* Keep durability-lost callback registered across adm_db_close so final-flush failures are captured. */
    int32_t rc = adm_db_close((AdmDbHandle *)(uintptr_t)io[0]);
    int64_t had_loss = 0, range[2] = { 0, 0 };
    if (dur_state != NULL) {
        pthread_mutex_lock(&g_adm_jni_mu);
        had_loss = adm_jni_s_dur_loss_op((uint8_t *)dur_state, (int64_t)sizeof(*dur_state),
                                         ADM_JNI_DUR_POLL, 0, 0, range);
        pthread_mutex_unlock(&g_adm_jni_mu);
        free(dur_state);
    }
    free((uint8_t *)(uintptr_t)io[2]);
    (void)locked_op(false, ADM_JNI_SH_DEC_DBS, io[3], io[4], NULL);

    /* write_longs skips a NULL env (rollback path) or a null/short out_loss_range. */
    jlong vals[3] = { had_loss > 0 ? (jlong)1 : (jlong)0, (jlong)range[0], (jlong)range[1] };
    (void)write_longs(env, out_loss_range, vals, 3);
    return (jint)rc;
}

/* Shared open path for plain/opts/opts2/sealed modes: precheck (adm_jni_s_open_pre picks the out_flags width),
 * validate, copy, pin the shell, call the core entry picked (and option struct filled) by adm_jni_s_open_plan, and
 * publish the handle (rolling back on a full table or failed flags write); ka != NULL carries the sealed-open keys. */
static jlong open_db_common(JNIEnv *env, jlong shell_handle, jstring db_name, jboolean require_writable,
                            int32_t mode, jint mmap_override, jint open_verify, jint seg_format,
                            jbyteArray defs_arr, const AdmJniKeyArgs *ka, jintArray out_flags) {
    jsize out_len = 0;
    if (!jarray_len(env, out_flags, &out_len)) return 0;
    char name_buf[ADM_JNI_MAX_NAME_BYTES];
    size_t defs_n = 0u;
    AdmJniSealKeys keys;
    int64_t width = 0;
    int32_t st = (int32_t)adm_jni_s_open_pre(mode, out_len, mmap_override, open_verify, seg_format, &width);
    if (st == ADM_OK) st = copy_jstring_utf8(env, db_name, name_buf, sizeof(name_buf), ADM_JNI_STR_NAME);
    if (st == ADM_OK) st = check_jbytes_len(env, defs_arr, 0u, ADM_JNI_MAX_REQ_BYTES - 20u, &defs_n);
    if (st == ADM_OK && ka != NULL) st = copy_seal_keys(env, ka, &keys);
    if (st != ADM_OK) { write_int3n(env, out_flags, (jsize)width, st, 0, 0); return 0; }

    int64_t sh[2] = { 0, 0 };
    AdmShell *shell = acquire_shell(shell_handle, sh);
    AdmJniDurLossState *dur = shell != NULL ? (AdmJniDurLossState *)calloc(1u, sizeof(*dur)) : NULL;
    uint8_t *defs_buf = NULL;
    st = shell == NULL ? ADM_ERR_BAD_ARG
        : dur == NULL ? ADM_ERR_CAPACITY_EXCEEDED : copy_jbytes_checked(env, defs_arr, defs_n, &defs_buf);
    AdmJniOpenOpts opts;
    int32_t req_w = require_writable != JNI_FALSE ? 1 : 0;
    int64_t have = (adm_db_open_with_opts != NULL ? 1 : 0) | (adm_db_open_with_opts2 != NULL ? 2 : 0) |
                   (adm_db_open_sealed != NULL ? 4 : 0);
    /* A failed pin/alloc/copy skips the plan; the publish stage below then frees dur, unpins, and reports st. */
    int32_t rc = st != ADM_OK ? st
        : (int32_t)adm_jni_s_open_plan((uint8_t *)&opts, (int64_t)sizeof(opts), mode, have, req_w,
                                       mmap_override, open_verify, seg_format,
                                       (int64_t)(uintptr_t)defs_buf, (int64_t)defs_n);
    AdmDbHandle *dbh = NULL;
    int32_t writable = 0, degraded = 0;
    switch (rc) {
        case ADM_JNI_OPEN_PLAIN:
            rc = adm_db_open(shell, name_buf, req_w, &dbh, &writable, &degraded); break;
        case ADM_JNI_OPEN_OPTS:
            rc = adm_db_open_with_opts(shell, name_buf, &opts.o1, &dbh, &writable, &degraded); break;
        case ADM_JNI_OPEN_OPTS2:
            rc = adm_db_open_with_opts2(shell, name_buf, &opts.o2, &dbh, &writable, &degraded); break;
        case ADM_JNI_OPEN_SEALED:
            rc = adm_db_open_sealed(shell, name_buf, req_w, &keys.cfg, &dbh, &writable, &degraded); break;
    }
    free(defs_buf);
    if (ka != NULL) wipe_seal_keys(&keys);
    jlong handle = 0;
    if (rc == ADM_OK && dbh != NULL) {
        (void)adm_db_set_durability_lost_cb(dbh, adm_jni_dur_lost_cb, dur);

        pthread_mutex_lock(&g_adm_jni_mu);
        int64_t tid = adm_jni_s_claim_owner(&g_thread_owner, &g_last_owner);
        int64_t io[3] = { g_next_gen, (int64_t)(uintptr_t)dbh, (int64_t)(uintptr_t)dur };
        handle = (jlong)adm_jni_s_db_op((uint8_t *)g_dbs, (int64_t)sizeof(g_dbs), ADM_JNI_DB_PUBLISH,
                                        tid, (sh[1] << 32) | sh[0], io);
        if (handle != 0) {
            g_next_gen = io[0];
            (void)adm_jni_s_shell_op((uint8_t *)g_shells, (int64_t)sizeof(g_shells),
                                     ADM_JNI_SH_ON_DB_PUB, sh[0], sh[1], NULL);
        }
        pthread_mutex_unlock(&g_adm_jni_mu);

        if (handle == 0) {
            /* Close dbh while shell in_flight is still held so concurrent nativeShellDestroy cannot UAF the shell. */
            (void)adm_db_set_durability_lost_cb(dbh, NULL, NULL);
            (void)adm_db_close(dbh);
            rc = ADM_ERR_CAPACITY_EXCEEDED;
            writable = degraded = 0;
        }
    }
    if (handle == 0) {
        /* Unpin the shell unless its handle was stale: that leaves sh = { 0, 0 } and live gens are never 0. */
        free(dur);
        if (sh[1] != 0) release_shell(sh);
        write_int3n(env, out_flags, 3, rc != ADM_OK ? rc : ADM_ERR_IO, writable, degraded);
        return 0;
    }
    if (!write_int3n(env, out_flags, 3, ADM_OK, writable, degraded)) {
        /* Roll back via close_db_impl so shell open_dbs stays counted across adm_db_close. */
        (void)adm_db_set_durability_lost_cb(dbh, NULL, NULL);
        (void)close_db_impl(NULL, handle, NULL);
        return 0;
    }
    return handle;
}

/* Shared byte-op path for DB-pinned ops and shell-pinned DB creates, driven by the adm_jni_s_bytes_plan flags for
 * `kind` (via adm_jni_s_bytes_pre): `name` is the peer id or DB name, x/y the step args or heap budget, and
 * ka != NULL carries the sealed-create keys (wiped on every path). */
static jbyteArray bytes_op(JNIEnv *env, jlong handle, AdmJniBytesOpKind kind, jint arg_i32, jstring name,
                           jbyteArray req_bytes, jlong x, jlong y, const AdmJniKeyArgs *ka, jintArray out) {
    int64_t plan[4] = { 0, 0, 0, 0 };
    jsize out_len = 0;
    if (!jarray_len(env, out, &out_len)) return NULL;
    int32_t st = (int32_t)adm_jni_s_bytes_pre(kind, out_len, arg_i32, x, y, plan);
    jsize out_n = (jsize)plan[3];
    char name_buf[ADM_JNI_MAX_NAME_BYTES];
    size_t req_len = 0u;
    if (st == ADM_OK && (plan[0] & ADM_JNI_PLAN_NAME) != 0) {
        st = copy_jstring_utf8(env, name, name_buf, sizeof(name_buf), ADM_JNI_STR_NAME);
    }
    if (st == ADM_OK && (plan[0] & ADM_JNI_PLAN_REQ) != 0) {
        st = check_jbytes_len(env, req_bytes, 1u, ADM_JNI_MAX_REQ_BYTES, &req_len);
    }
    AdmJniSealKeys keys;
    if (st == ADM_OK && ka == NULL && kind == ADM_JNI_OP_CREATE_SEALED) st = ADM_ERR_BAD_ARG;
    if (st == ADM_OK && ka != NULL) st = copy_seal_keys(env, ka, &keys);
    if (st != ADM_OK) {
        write_int3n(env, out, out_n, st, 0, 0);
        return NULL;
    }

    /* Creates pin the shell and use a private response buffer; DB ops pin the slot and its reusable buffer. */
    int64_t sh[2] = { 0, 0 };
    AdmJniDbRef ref = { 0, NULL, NULL, NULL };
    AdmShell *shell = (plan[0] & ADM_JNI_PLAN_SHELL) != 0 ? acquire_shell(handle, sh) : NULL;
    if ((plan[0] & ADM_JNI_PLAN_SHELL) == 0) st = acquire_db_slot(handle, true, &ref);
    else if (shell == NULL) st = ADM_ERR_BAD_ARG;
    else ref.resp = (uint8_t *)malloc(ADM_JNI_MAX_RESP_BYTES);
    if (st == ADM_OK && ref.resp == NULL) st = ADM_ERR_CAPACITY_EXCEEDED;
    uint8_t *req = NULL;
    if (st == ADM_OK) st = copy_jbytes_checked(env, req_bytes, req_len, &req);

    size_t resp_len = 0u, cap = ADM_JNI_MAX_RESP_BYTES;
    int32_t rc = st != ADM_OK ? st : ADM_ERR_UNSUPPORTED_PROFILE, aux = 0, skew = 0;
    switch (st != ADM_OK ? -1 : (int)kind) {
        case ADM_JNI_OP_EXEC_RAW:
            rc = adm_db_exec_raw(ref.dbh, req, req_len, ref.resp, cap, &resp_len); break;
        case ADM_JNI_OP_WRITE_RAW:
            rc = adm_db_write_raw(ref.dbh, req, req_len, arg_i32, ref.resp, cap, &resp_len); break;
        case ADM_JNI_OP_CHECKPOINT:
            rc = adm_db_maintain_checkpoint(ref.dbh, ref.resp, cap, &resp_len); break;
        case ADM_JNI_OP_SYNC_DURABLE:
            rc = adm_db_sync_step_durable(ref.dbh, req, req_len, ref.resp, cap, &resp_len); break;
        case ADM_JNI_OP_SYNC_SEAL:
            if (adm_db_sync_seal != NULL)
                rc = adm_db_sync_seal(ref.dbh, arg_i32, req, req_len, ref.resp, cap, &resp_len);
            break;
        case ADM_JNI_OP_SYNC_OPEN:
            if (adm_db_sync_open != NULL)
                rc = adm_db_sync_open(ref.dbh, arg_i32, req, req_len, ref.resp, cap, &resp_len);
            break;
        case ADM_JNI_OP_SYNC_PASS:
            if (adm_db_sync_pass_sealed != NULL)
                rc = adm_db_sync_pass_sealed(ref.dbh, name_buf, (int64_t)x, (int64_t)y, ref.resp, cap, &resp_len,
                                             &aux, &skew);
            break;
        case ADM_JNI_OP_SYNC_STEP:
            if (adm_db_sync_step_sealed != NULL)
                rc = adm_db_sync_step_sealed(ref.dbh, arg_i32, name_buf, req, req_len, (int64_t)x, (int64_t)y,
                                             ref.resp, cap, &resp_len, &aux, &skew);
            break;
        case ADM_JNI_OP_CREATE:
            rc = adm_db_create(shell, name_buf, arg_i32, (uint64_t)x, req, req_len, ref.resp, cap, &resp_len);
            break;
        case ADM_JNI_OP_CREATE_SEALED:
            if (adm_db_create_sealed != NULL)
                rc = adm_db_create_sealed(shell, name_buf, arg_i32, (uint64_t)x, &keys.cfg, req, req_len, ref.resp,
                                          cap, &resp_len);
            break;
    }
    if ((plan[0] & ADM_JNI_PLAN_WIPE) != 0) adm_seal_wipe_bytes(req, req_len);
    free(req);
    if (ka != NULL) wipe_seal_keys(&keys);
    if (shell != NULL) release_shell(sh);
    /* Sync-open (kind 5, the only WIPE_RESP op) output is plaintext: once its weak core ran, wipe the whole buffer. */
    jbyteArray res = finish_jbyte_resp(env, &rc, ref.resp, resp_len, (int32_t)plan[1], (int32_t)plan[2]);
    if ((plan[0] & ADM_JNI_PLAN_WIPE_RESP) != 0 && st == ADM_OK && adm_db_sync_open != NULL)
        adm_seal_wipe_bytes(ref.resp, cap);
    if (sh[1] != 0) free(ref.resp);
    else if (ref.dbh != NULL) release_db_slot(ref.idx);
    write_int3n(env, out, out_n, rc, aux, skew);
    return res;
}

/* Core call for scalar entrypoint `kind` on its pinned shell or DB slot; any scalar result lands in *v. */
static int32_t scalar_core(int kind, AdmShell *shell, const AdmJniDbRef *ref, const char *name, jint arg,
                           uint64_t *v) {
    int32_t cls = 0, rc = ADM_OK;
    switch (kind) {
        case ADM_JNI_SC_DESTROY_DB:
            return adm_db_destroy(shell, name);
        case ADM_JNI_SC_PROFILE:
            return adm_db_profile_level(shell);
        case ADM_JNI_SC_DUR_CLASS:
            rc = adm_shell_detect_class(shell, &cls);
            *v = (uint64_t)(int64_t)cls;
            return rc;
        case ADM_JNI_SC_FREE_SPACE:
            return adm_shell_free_space(shell, v);
        case ADM_JNI_SC_SET_MMAP:
            return adm_shell_set_mmap_enabled != NULL ? adm_shell_set_mmap_enabled(shell, arg != 0)
                                                      : ADM_ERR_UNSUPPORTED_PLATFORM;
        case ADM_JNI_SC_MMAP:
            return (adm_shell_mmap_enabled != NULL && adm_shell_mmap_enabled(shell)) ? 1 : 0;
        case ADM_JNI_SC_FLUSH:
            return adm_db_flush(ref->dbh, v);
        case ADM_JNI_SC_DUR_CB:
            return adm_db_set_durability_lost_cb(ref->dbh, arg != 0 ? adm_jni_dur_lost_cb : NULL,
                                                 arg != 0 ? ref->dur : NULL);
        case ADM_JNI_SC_MANIFEST_GEN:
            return adm_db_manifest_generation != NULL ? adm_db_manifest_generation(ref->dbh, v)
                                                      : ADM_ERR_UNSUPPORTED_PROFILE;
        case ADM_JNI_SC_MAPPED:
            *v = adm_db_mapped_segment_count != NULL ? adm_db_mapped_segment_count(ref->dbh) : 0u;
            return ADM_OK;
        default:
            return adm_db_set_seg_format != NULL ? adm_db_set_seg_format(ref->dbh, (int32_t)arg)
                                                 : ADM_ERR_UNSUPPORTED_PLATFORM;
    }
}

/* Run scalar entrypoint `kind`: adm_jni_s_call_pre checks the env, out array, and arg and picks the pin and out
 * width, scalar_core runs pinned, and adm_jni_s_call_post maps the written value and the Java result. */
static jint scalar_call(JNIEnv *env, jlong handle, int kind, jint arg, jstring name, jobject out) {
    jsize out_len = 0;
    bool live = jarray_len(env, out, &out_len);
    int64_t io[3] = { 0, 0, 0 };
    char name_buf[ADM_JNI_MAX_NAME_BYTES];
    name_buf[0] = '\0';
    int32_t rc = (int32_t)adm_jni_s_call_pre(kind, env != NULL, live, out_len, arg, io);
    if (rc == ADM_OK && kind == ADM_JNI_SC_DESTROY_DB) {
        rc = copy_jstring_utf8(env, name, name_buf, sizeof(name_buf), ADM_JNI_STR_NAME);
    }
    bool db = io[1] != 0;
    int64_t sh[2] = { 0, 0 };
    AdmJniDbRef ref = { 0, NULL, NULL, NULL };
    AdmShell *shell = rc == ADM_OK && !db ? acquire_shell(handle, sh) : NULL;
    if (rc == ADM_OK) rc = db ? acquire_db_slot(handle, false, &ref) : shell != NULL ? ADM_OK : ADM_ERR_BAD_ARG;
    uint64_t v = 0u;
    if (rc == ADM_OK) {
        rc = scalar_core(kind, shell, &ref, name_buf, arg, &v);
        if (db) release_db_slot(ref.idx);
        else release_shell(sh);
    }
    int64_t width = adm_jni_s_call_post(kind, rc, (int64_t)v, io);
    jlong val = (jlong)io[0];
    bool ok = true;
    if (width == 1) ok = write_int3n(env, (jintArray)out, 1, (int32_t)val, 0, 0);
    if (width == 2) ok = write_longs(env, (jlongArray)out, &val, 1);
    int64_t r = ok ? io[1] : io[2];
    return (r < INT32_MIN || r > INT32_MAX) ? ADM_ERR_BAD_ARG : (jint)r;
}

JNIEXPORT jlong JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeShellCreate(
    JNIEnv *env, jclass clazz, jstring root_dir, jstring container_dir,
    jlong process_budget_bytes, jint max_open_slots, jintArray out_status) {
    (void)clazz;
    char root_buf[ADM_JNI_MAX_PATH_BYTES], cont_buf[ADM_JNI_MAX_PATH_BYTES];
    if (env == NULL ||
        adm_jni_s_check_args(ADM_JNI_CHK_SH_CREATE, process_budget_bytes, max_open_slots, 0, 0) != 0 ||
        copy_jstring_utf8(env, root_dir, root_buf, sizeof(root_buf), ADM_JNI_STR_NAME) != ADM_OK ||
        copy_jstring_utf8(env, container_dir, cont_buf, sizeof(cont_buf), ADM_JNI_STR_NAME) != ADM_OK) {
        write_int3n(env, out_status, 1, ADM_ERR_BAD_ARG, 0, 0);
        return 0;
    }
    AdmConfig cfg = { .root_dir = root_buf, .container_dir = cont_buf,
                      .process_budget_bytes = (uint64_t)process_budget_bytes,
                      .max_open_slots = (uint32_t)max_open_slots };
    AdmShell *shell = NULL;
    int32_t rc = adm_shell_create(&cfg, &shell);
    if (rc == ADM_OK && shell == NULL) rc = ADM_ERR_IO;
    jlong handle = rc == ADM_OK ? locked_op(false, ADM_JNI_SH_INSTALL, (int64_t)(uintptr_t)shell, 0, &g_next_gen) : 0;
    if (rc == ADM_OK && handle == 0) {
        (void)adm_shell_destroy(shell);
        rc = ADM_ERR_CAPACITY_EXCEEDED;
    }
    write_int3n(env, out_status, 1, rc, 0, 0);
    return handle;
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeShellDestroy(
    JNIEnv *env, jclass clazz, jlong shell_handle) {
    (void)env; (void)clazz;
    int64_t sh_ptr = 0;
    int32_t err = (int32_t)locked_op(false, ADM_JNI_SH_DESTROY, shell_handle, 0, &sh_ptr);
    return err != ADM_OK ? (jint)err : (jint)adm_shell_destroy((AdmShell *)(uintptr_t)sh_ptr);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbCreate(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name, jint dur_mode,
    jlong heap_budget_bytes, jbyteArray create_req, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, shell_handle, ADM_JNI_OP_CREATE, dur_mode, db_name, create_req, heap_budget_bytes, 0, NULL,
                    out_status);
}

JNIEXPORT jlong JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbOpen(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name, jboolean require_writable, jintArray out_flags) {
    (void)clazz;
    return open_db_common(env, shell_handle, db_name, require_writable, ADM_JNI_OPEN_PLAIN, 0, 0, 0,
                          NULL, NULL, out_flags);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbExecRaw(
    JNIEnv *env, jclass clazz, jlong db_handle, jbyteArray req_bytes, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_EXEC_RAW, 0, NULL, req_bytes, 0, 0, NULL, out_status);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbWriteRaw(
    JNIEnv *env, jclass clazz, jlong db_handle, jbyteArray req_bytes, jboolean explicit_flush, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_WRITE_RAW, explicit_flush != JNI_FALSE ? 1 : 0, NULL, req_bytes,
                    0, 0, NULL, out_status);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbFlush(
    JNIEnv *env, jclass clazz, jlong db_handle, jlongArray out_flushed_lsn) {
    (void)clazz;
    return scalar_call(env, db_handle, ADM_JNI_SC_FLUSH, 0, NULL, out_flushed_lsn);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbMaintainCheckpoint(
    JNIEnv *env, jclass clazz, jlong db_handle, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_CHECKPOINT, 0, NULL, NULL, 0, 0, NULL, out_status);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbSyncStepDurable(
    JNIEnv *env, jclass clazz, jlong db_handle, jbyteArray req_bytes, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_SYNC_DURABLE, 0, NULL, req_bytes, 0, 0, NULL, out_status);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeRandomBytes(
    JNIEnv *env, jclass clazz, jint length) {
    (void)clazz;
    uint8_t buf[4096];
    if (env == NULL || adm_jni_s_check_args(ADM_JNI_CHK_RAND_LEN, length, (int64_t)sizeof(buf), 0, 0) != 0) return NULL;
    int32_t rc = adm_shell_random_bytes(buf, (size_t)length);
    jbyteArray out = finish_jbyte_resp(env, &rc, buf, (size_t)length, ADM_ERR_CAPACITY_EXCEEDED, ADM_ERR_BAD_RECORD);
    adm_seal_wipe_bytes(buf, sizeof(buf)); /* the bytes may seed caller key material */
    return out;
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeSetDurabilityLostCallback(
    JNIEnv *env, jclass clazz, jlong db_handle, jboolean enabled) {
    (void)clazz;
    return scalar_call(env, db_handle, ADM_JNI_SC_DUR_CB, enabled != JNI_FALSE ? 1 : 0, NULL, NULL);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativePollDurabilityLoss(
    JNIEnv *env, jclass clazz, jlong db_handle, jlongArray out_range) {
    (void)clazz;
    if (!jarray_len_ok(env, out_range, 2)) return ADM_ERR_BAD_ARG;
    int64_t ds_ptr = 0, range[2] = { 0, 0 }, had_loss = 0;
    pthread_mutex_lock(&g_adm_jni_mu);
    int32_t err = (int32_t)adm_jni_s_db_op((uint8_t *)g_dbs, (int64_t)sizeof(g_dbs), ADM_JNI_DB_POLL_LOSS,
                                           db_handle, (int64_t)g_thread_owner, &ds_ptr);
    if (err == ADM_OK) {
        had_loss = adm_jni_s_dur_loss_op((uint8_t *)(uintptr_t)ds_ptr, (int64_t)sizeof(AdmJniDurLossState),
                                         ADM_JNI_DUR_POLL, 0, 0, range);
    }
    pthread_mutex_unlock(&g_adm_jni_mu);
    if (err != ADM_OK) return (jint)err;
    if (had_loss <= 0) return 0;
    jlong vals[2] = { (jlong)range[0], (jlong)range[1] };
    return write_longs(env, out_range, vals, 2) ? 1 : ADM_ERR_IO;
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbClose(
    JNIEnv *env, jclass clazz, jlong db_handle) {
    (void)clazz;
    return close_db_impl(env, db_handle, NULL);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbCloseWithLoss(
    JNIEnv *env, jclass clazz, jlong db_handle, jlongArray out_loss_range) {
    (void)clazz;
    return close_db_impl(env, db_handle, out_loss_range);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbDestroy(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name) {
    (void)clazz;
    return scalar_call(env, shell_handle, ADM_JNI_SC_DESTROY_DB, 0, db_name, NULL);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeProfileLevel(
    JNIEnv *env, jclass clazz, jlong shell_handle) {
    (void)clazz;
    return scalar_call(env, shell_handle, ADM_JNI_SC_PROFILE, 0, NULL, NULL);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeValidateBridgeStoreId(
    JNIEnv *env, jclass clazz, jstring store_id) {
    (void)clazz;
    char id_buf[ADM_JNI_MAX_NAME_BYTES];
    if (copy_jstring_utf8(env, store_id, id_buf, sizeof(id_buf), ADM_JNI_STR_STORE_ID) != ADM_OK) {
        return ADM_ERR_BAD_ARG;
    }
    return (jint)adm_bridge_validate_store_id(id_buf);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeEmitLiveHint(
    JNIEnv *env, jclass clazz, jstring store_id, jstring query_tag, jlong generation) {
    (void)clazz;
    char store_buf[ADM_JNI_MAX_NAME_BYTES], tag_buf[ADM_JNI_MAX_NAME_BYTES];
    if (generation < 0 ||
        copy_jstring_utf8(env, store_id, store_buf, sizeof(store_buf), ADM_JNI_STR_STORE_ID) != ADM_OK ||
        copy_jstring_utf8(env, query_tag, tag_buf, sizeof(tag_buf), ADM_JNI_STR_TAG) != ADM_OK) {
        return ADM_ERR_BAD_ARG;
    }
    /* Validation-only bridge emit: no JNI-side observer, so no hint callback is registered. */
    return (jint)adm_bridge_emit_hint(store_buf, tag_buf, (uint64_t)generation, NULL, NULL);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDetectDurabilityClass(
    JNIEnv *env, jclass clazz, jlong shell_handle, jintArray out_class) {
    (void)clazz;
    return scalar_call(env, shell_handle, ADM_JNI_SC_DUR_CLASS, 0, NULL, out_class);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeFreeSpaceBytes(
    JNIEnv *env, jclass clazz, jlong shell_handle, jlongArray out_bytes) {
    (void)clazz;
    return scalar_call(env, shell_handle, ADM_JNI_SC_FREE_SPACE, 0, NULL, out_bytes);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbCreateSealed(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name, jint dur_mode, jlong heap_budget_bytes,
    jbyteArray db_id, jbyteArray dek_atrest, jlong group_id, jbyteArray dek_sync, jbyteArray create_req, jintArray out_status) {
    (void)clazz;
    AdmJniKeyArgs ka = { db_id, dek_atrest, dek_sync, group_id, 0 };
    return bytes_op(env, shell_handle, ADM_JNI_OP_CREATE_SEALED, dur_mode, db_name, create_req, heap_budget_bytes, 0,
                    &ka, out_status);
}

JNIEXPORT jlong JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbOpenSealed(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name, jboolean require_writable,
    jbyteArray db_id, jbyteArray dek_atrest, jlong group_id, jbyteArray dek_sync, jlong min_generation, jintArray out_flags) {
    (void)clazz;
    AdmJniKeyArgs ka = { db_id, dek_atrest, dek_sync, group_id, min_generation };
    return open_db_common(env, shell_handle, db_name, require_writable, ADM_JNI_OPEN_SEALED, 0, 0, 0,
                          NULL, &ka, out_flags);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbManifestGeneration(
    JNIEnv *env, jclass clazz, jlong db_handle, jlongArray out_gen) {
    (void)clazz;
    return scalar_call(env, db_handle, ADM_JNI_SC_MANIFEST_GEN, 0, NULL, out_gen);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbSyncSeal(
    JNIEnv *env, jclass clazz, jlong db_handle, jint direction, jbyteArray raw_admc, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_SYNC_SEAL, direction, NULL, raw_admc, 0, 0, NULL, out_status);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbSyncOpen(
    JNIEnv *env, jclass clazz, jlong db_handle, jint expected_dir, jbyteArray sealed_env, jintArray out_status) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_SYNC_OPEN, expected_dir, NULL, sealed_env, 0, 0, NULL, out_status);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbSyncPassSealed(
    JNIEnv *env, jclass clazz, jlong db_handle, jstring peer_id, jlong pass_id, jlong budget_rts, jintArray out_meta) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_SYNC_PASS, 0, peer_id, NULL, pass_id, budget_rts, NULL, out_meta);
}

JNIEXPORT jbyteArray JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeDbSyncStepSealed(
    JNIEnv *env, jclass clazz, jlong db_handle, jint role, jstring peer_id, jbyteArray in_sealed_env,
    jlong pt_ms, jlong max_resp_rows, jintArray out_meta) {
    (void)clazz;
    return bytes_op(env, db_handle, ADM_JNI_OP_SYNC_STEP, role, peer_id, in_sealed_env, pt_ms, max_resp_rows,
                    NULL, out_meta);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeSetMmapEnabled(
    JNIEnv *env, jclass clazz, jlong shell_handle, jboolean enabled) {
    (void)clazz;
    return scalar_call(env, shell_handle, ADM_JNI_SC_SET_MMAP, enabled != JNI_FALSE ? 1 : 0, NULL, NULL);
}

JNIEXPORT jboolean JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeMmapEnabled(
    JNIEnv *env, jclass clazz, jlong shell_handle) {
    (void)clazz;
    return scalar_call(env, shell_handle, ADM_JNI_SC_MMAP, 0, NULL, NULL) > 0 ? JNI_TRUE : JNI_FALSE;
}

JNIEXPORT jlong JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeOpenWithOpts(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name, jboolean require_writable,
    jint mmap_override, jbyteArray search_defs_admq, jintArray out_flags) {
    (void)clazz;
    return open_db_common(env, shell_handle, db_name, require_writable, ADM_JNI_OPEN_OPTS, mmap_override, 0, 0,
                          search_defs_admq, NULL, out_flags);
}

JNIEXPORT void JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeRequestCheckpointCancel(
    JNIEnv *env, jclass clazz, jlong db_handle) {
    (void)env; (void)clazz;
    pthread_mutex_lock(&g_adm_jni_mu);
    int64_t dp = adm_jni_s_db_op((uint8_t *)g_dbs, (int64_t)sizeof(g_dbs), ADM_JNI_DB_CKPT_CANCEL, db_handle, 0, NULL);
    if (dp != 0 && adm_db_request_ckpt_cancel != NULL) adm_db_request_ckpt_cancel((AdmDbHandle *)(uintptr_t)dp);
    pthread_mutex_unlock(&g_adm_jni_mu);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeMappedSegmentCount(
    JNIEnv *env, jclass clazz, jlong db_handle) {
    (void)clazz;
    return scalar_call(env, db_handle, ADM_JNI_SC_MAPPED, 0, NULL, NULL);
}

JNIEXPORT jlong JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeOpenWithOpts2(
    JNIEnv *env, jclass clazz, jlong shell_handle, jstring db_name, jboolean require_writable,
    jint mmap_override, jint open_verify, jint seg_format, jbyteArray search_defs_admq, jintArray out_flags) {
    (void)clazz;
    return open_db_common(env, shell_handle, db_name, require_writable, ADM_JNI_OPEN_OPTS2, mmap_override,
                          open_verify, seg_format, search_defs_admq, NULL, out_flags);
}

JNIEXPORT jint JNICALL Java_com_alien_dbmobile_AlienDBNative_nativeSetSegFormat(
    JNIEnv *env, jclass clazz, jlong db_handle, jint seg_format) {
    (void)clazz;
    return scalar_call(env, db_handle, ADM_JNI_SC_SEG_FMT, seg_format, NULL, NULL);
}
