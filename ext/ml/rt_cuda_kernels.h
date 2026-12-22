#ifndef ALIEN_ML_RT_CUDA_KERNELS_H
#define ALIEN_ML_RT_CUDA_KERNELS_H

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <cpuid.h>
#endif
#if defined(__linux__)
#include <link.h>
#include <sys/auxv.h>
#endif
#if defined(__GLIBC__)
#include <gnu/libc-version.h>
#endif
#if defined(__x86_64__) && defined(__GLIBC__) && (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 33))
#define RT_CUDA_HAVE_GLIBC_X86_PLATFORM 1
#include <sys/platform/x86.h>
#else
#define RT_CUDA_HAVE_GLIBC_X86_PLATFORM 0
#endif
#include <stddef.h>

/* -------------------------------------------------------------------------
 * Freestanding Typed Alien-S C-ABI leaves (ext/ml/kernels/rt_cuda_kernels_leaves.aln)
 * All shared flat layouts below are pinned with _Static_assert to match struct-layout.
 * ------------------------------------------------------------------------- */
typedef struct {
    void *dl_handle;
    int64_t refs;
} RtCuDlRef;

typedef struct {
    int64_t mode, opt_len, opt_overflow, mtok_len, mtok_overflow, p_len;
    int64_t inhibit_cache, has_mask, mask_bits, prepend_len, prepend_overflow;
    uint8_t opt[64];
    uint8_t mtok[16];
} CkCmdlineSt;

typedef struct {
    int64_t k_stride, off_in_use, off_is_ptx, off_name, off_code_sha;
    int64_t off_bx, off_by, off_bz, off_smem, off_naliases, off_aliases, off_ht_pos;
    int64_t max_kernels, ht_size, ht_mask, slot, ht_used, out_count, out_bump, out_free_top;
} CkHtDesc;

typedef struct {
    CkHtDesc desc;
    int64_t is_ptx, bx, by, bz, smem_bytes, naliases, name_len, hash_pad;
    uint8_t name[128];
    uint8_t code_sha[64];
    RtAlias aliases[RT_MAX_ALIASES];
} CkHtLookup;

typedef struct {
    int64_t smem_bytes, is_ptx, cuda_ready, static_known, static_smem;
    int64_t base_max, optin_max, configured_max, has_set_attr, is_capturing;
} CkSmemReq;

typedef struct {
    int64_t kid_valid, is_ptx, cuda_ready, is_capturing, checked, plan_launch, cpu_budget;
    int64_t k_bx, k_by, k_bz, gx, gy, gz, bx, by, bz, dyn_smem, nargs, cpu_nargs, ptx_nparams;
    int64_t naliases, has_slot_ptrs, err_code, err_i, err_j, supplied, gxy, total, work, use_pool, max_t;
} CkLaunchPlan;

typedef struct {
    int64_t kind, flags, slot_nbytes, slot_addr, slot_id_ptr;
} CkLaunchArg;

typedef struct {
    int64_t src_dt, dst_dt, in_p, out_p, n, fn_id, vec_shift, gx, err;
} CkHalfCastPlan;

typedef struct {
    int64_t mode, rank, in_off, out_off, src_numel, out_numel, in_ptr, out_ptr;
    int64_t iter_n, dense_cover, fast_path, gx, out_rank, inner, outer_rows;
    int64_t eff_in_off, eff_out_off, eff_n, err_code;
    int64_t dims[8], ist[8], ost[8];
    uint32_t d32[8], mult32[8], sh2_32[8];
} CkStridedPlan;

typedef struct {
    int64_t kind, mode, swap, rows, cols, a_numel, b_numel, pa, pb, po;
    int64_t op_code, total, gx, gy, err_code, pad;
} CkVecOpPlan;

_Static_assert(sizeof(RtCuDlRef) == 16 && offsetof(RtCuDlRef, dl_handle) == 0 && offsetof(RtCuDlRef, refs) == 8,
               "RtCuDlRef layout mismatch");
_Static_assert(sizeof(CkCmdlineSt) == 168 && offsetof(CkCmdlineSt, opt) == 88 && offsetof(CkCmdlineSt, mtok) == 152,
               "CkCmdlineSt layout mismatch");
_Static_assert(sizeof(CkHtDesc) == 160 && sizeof(CkHtLookup) == 672 && offsetof(CkHtLookup, name) == 224 &&
               offsetof(CkHtLookup, code_sha) == 352 && offsetof(CkHtLookup, aliases) == 416 &&
               sizeof(RtAlias) == 8 && RT_MAX_ALIASES == 32 && RT_POOL_MAX_THREADS == 16,
               "CkHtDesc/CkHtLookup layout mismatch");
_Static_assert(sizeof(CkSmemReq) == 80 && offsetof(CkSmemReq, is_capturing) == 72, "CkSmemReq layout mismatch");
_Static_assert(sizeof(CkLaunchPlan) == 248 && offsetof(CkLaunchPlan, err_code) == 176 &&
               offsetof(CkLaunchPlan, max_t) == 240 && sizeof(CkLaunchArg) == 40 &&
               offsetof(CkLaunchArg, slot_id_ptr) == 32,
               "CkLaunchPlan/CkLaunchArg layout mismatch");
_Static_assert(sizeof(CkHalfCastPlan) == 72 && offsetof(CkHalfCastPlan, fn_id) == 40, "CkHalfCastPlan layout mismatch");
_Static_assert(sizeof(CkStridedPlan) == 440 && offsetof(CkStridedPlan, dims) == 152 &&
               offsetof(CkStridedPlan, ist) == 216 && offsetof(CkStridedPlan, ost) == 280 &&
               offsetof(CkStridedPlan, d32) == 344 && offsetof(CkStridedPlan, mult32) == 376 &&
               offsetof(CkStridedPlan, sh2_32) == 408,
               "CkStridedPlan layout mismatch");
_Static_assert(sizeof(CkVecOpPlan) == 128 && offsetof(CkVecOpPlan, op_code) == 80 &&
               offsetof(CkVecOpPlan, err_code) == 112 && sizeof(CudaPoolEntry) == 24 &&
               offsetof(CudaPoolEntry, alloc_bytes) == 0 && offsetof(CudaPoolEntry, free_epoch) == 16,
               "CkVecOpPlan/CudaPoolEntry layout mismatch");

typedef enum {
    RT_CUDA_INIT_OK = 0,
    RT_CUDA_INIT_FAIL = -1,
    RT_CUDA_INIT_UNAVAILABLE = -2,
} RtCudaInitStatus;

#define RT_CU_POOL_MAX_MB (UINT64_C(1) << 24)
typedef struct {
    uint64_t pool_bytes, cap_bytes, entries, trims, trimmed_bytes, evictions, oom_flushes;
} RtCtxPoolStats;

static bool rt_setup_cache_dir(RtState *st, char *errbuf, size_t errsz) {
    char path[PATH_MAX];
    const char *xdg = getenv("XDG_CACHE_HOME");
    int n = (xdg && xdg[0] == '/')
        ? snprintf(path, sizeof(path), "%s/alien-ml", xdg)
        : snprintf(path, sizeof(path), "/tmp/alien-ml-cache-%lu", (unsigned long)getuid());
    if (xdg && xdg[0] == '/' && mkdir(xdg, 0700) != 0 && errno != EEXIST) {
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "mkdir(%s) failed: %s", xdg, strerror(errno));
        return false;
    }
    if (n < 0 || (size_t)n >= sizeof(path)) {
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cache dir path too long");
        return false;
    }
    if (mkdir(path, 0700) != 0 && errno != EEXIST) {
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "mkdir(%.128s) failed: %.64s", path, strerror(errno));
        return false;
    }
    struct stat sb;
    if (lstat(path, &sb) != 0) {
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "lstat(%.128s) failed: %.64s", path, strerror(errno));
        return false;
    }
    if (!S_ISDIR(sb.st_mode) || sb.st_uid != getuid() || (sb.st_mode & 077) != 0) {
        if (errbuf && errsz > 0)
            snprintf(errbuf, errsz, "unsafe cache dir %.128s (mode=%o uid=%lu)",
                     path, (unsigned)(sb.st_mode & 0777), (unsigned long)sb.st_uid);
        return false;
    }
    memcpy(st->cache_dir, path, (size_t)n + 1);
    return true;
}

#if (defined(ALIEN_ML_HAVE_GENERATED_PTX) || defined(ALIEN_ML_RT_FFI_SELFTEST)) && !defined(ALIEN_ML_HAVE_W2D_LEAVES)
#error "rt_cuda_kernels.h requires -DALIEN_ML_HAVE_W2D_LEAVES and rt_cuda_kernels_leaves.o when built with generated PTX or FFI selftest"
#endif

#ifdef ALIEN_ML_HAVE_W2D_LEAVES
extern int64_t ck_as_align_alloc(int64_t nbytes);
extern int64_t ck_as_grid_1d(int64_t work, int64_t bx, int64_t capped);
extern int64_t ck_as_dl_ref_step(uint8_t *tbl, int64_t tbl_len, int64_t handle, int64_t is_inc);
extern int64_t ck_as_parse_pool_mb(const uint8_t *s, int64_t slen, uint8_t *out, int64_t out_len);
extern int64_t ck_as_parse_smem_opt(const uint8_t *s, int64_t slen, uint8_t *out, int64_t out_len);
extern int64_t ck_as_c11_forbidden(const uint8_t *code, int64_t code_len);
extern int64_t ck_as_sanitize_name(const uint8_t *src, int64_t slen, uint8_t *dst, int64_t dlen);
extern int64_t ck_as_dlopen_is_absent(const uint8_t *derr, int64_t dlen);
extern int64_t ck_as_join_path(const uint8_t *dir, int64_t dlen, const uint8_t *rel, int64_t rlen, uint8_t *out, int64_t ocap);
extern int64_t ck_as_parse_glibc_legacy(const uint8_t *ver, int64_t vlen);
extern int64_t ck_as_match_dst(const uint8_t *s, int64_t rem, int64_t which);
extern int64_t ck_as_hwcaps_cmdline_step(const uint8_t *chunk, int64_t clen, uint8_t *st, int64_t st_len, uint8_t *prep, int64_t plen);
extern int64_t ck_as_hwcaps_cmdline_finish(uint8_t *st, int64_t st_len, uint8_t *prep, int64_t plen);
extern int64_t ck_as_ld_cache_next(const uint8_t *buf, int64_t blen, int64_t cur_pos, uint8_t *out, int64_t olen);
extern int64_t ck_as_dirname_copy(const uint8_t *path, int64_t plen, uint8_t *out, int64_t ocap);
extern int64_t ck_as_legacy_platform_x86(int64_t flags);
extern int64_t ck_as_ptx_entry_param_count(const uint8_t *ptx, int64_t plen, const uint8_t *name, int64_t nlen);
extern int64_t ck_as_fnv1a_bytes(int64_t h, const uint8_t *data, int64_t dlen);
extern int64_t ck_as_kernel_id_hash(const uint8_t *buf, int64_t blen);
extern int64_t ck_as_kernel_ht_find(const uint8_t *ht, int64_t ht_len, const uint8_t *ks, int64_t ks_len, const uint8_t *buf, int64_t blen);
extern int64_t ck_as_kernel_ht_rehash(uint8_t *ht, int64_t ht_len, uint8_t *ks, int64_t ks_len, const uint8_t *desc, int64_t dlen);
extern int64_t ck_as_kernel_ht_insert(uint8_t *ht, int64_t ht_len, uint8_t *ks, int64_t ks_len, const uint8_t *desc, int64_t dlen);
extern int64_t ck_as_kernel_ht_remove(uint8_t *ht, int64_t ht_len, uint8_t *ks, int64_t ks_len, const uint8_t *desc, int64_t dlen);
extern int64_t ck_as_kernel_free_rebuild(const uint8_t *ks, int64_t ks_len, uint8_t *fs, int64_t fs_len, uint8_t *desc, int64_t dlen);
extern int64_t ck_as_validate_smem(const uint8_t *req, int64_t rlen);
extern int64_t ck_as_launch_validate(uint8_t *req, int64_t rlen, const uint8_t *args, int64_t alen, const uint8_t *aliases, int64_t lilen);
extern int64_t ck_as_cpu_pool_range(int64_t total, int64_t tid, int64_t nthreads, uint8_t *out, int64_t olen);
extern int64_t ck_as_plan_half_cast(uint8_t *plan, int64_t plen);
extern int64_t ck_as_plan_strided_copy(uint8_t *plan, int64_t plen);
extern int64_t ck_as_strided_dense_cover(const uint8_t *plan, int64_t plen);
extern int64_t ck_as_pool_find_match(const uint8_t *pool, int64_t plen, int64_t pool_len, int64_t alloc);
extern int64_t ck_as_pool_find_victim(const uint8_t *pool, int64_t plen, int64_t pool_len, int64_t target_bytes);
extern int64_t ck_as_pool_prepare_trim(uint8_t *pool, int64_t plen, int64_t pool_len, int64_t pool_bytes, int64_t target_bytes);
extern int64_t ck_as_plan_vec_op(uint8_t *plan, int64_t plen, const uint8_t *op, int64_t olen);

static RtCuDlRef g_cu_dl_refs[64];

static void rt_cu_dl_ref_inc(void *h) {
    (void)ck_as_dl_ref_step((uint8_t *)g_cu_dl_refs, (int64_t)sizeof(g_cu_dl_refs), (int64_t)(uintptr_t)h, 1);
}

static int rt_cu_dl_ref_dec(void *h) {
    return (int)ck_as_dl_ref_step((uint8_t *)g_cu_dl_refs, (int64_t)sizeof(g_cu_dl_refs), (int64_t)(uintptr_t)h, 0);
}

static inline size_t rt_cuda_align_alloc(size_t nbytes) {
    return (size_t)ck_as_align_alloc((int64_t)nbytes);
}

static bool rt_cuda_load_sym(void *h, const char *name, void *dst,
                             char *errbuf, size_t errsz) {
    void *sym = dlsym(h, name);
    if (!sym) {
        if (errbuf && errsz > 0) {
            const char *detail = dlerror();
            snprintf(errbuf, errsz, "dlsym(%s) failed: %s", name, detail ? detail : "unknown");
        }
        return false;
    }
    memcpy(dst, &sym, sizeof(sym));
    return true;
}

static void rt_cuda_load_opt_sym(void *h, const char *name, void *dst) {
    void *sym = dlsym(h, name);
    if (sym) {
        memcpy(dst, &sym, sizeof(sym));
    }
}

static void rt_cuda_sanitize_name(char *dst, size_t dst_sz, const char *src) {
    if (!dst || dst_sz == 0) return;
    (void)ck_as_sanitize_name((const uint8_t *)(src ? src : ""), src ? (int64_t)strlen(src) : 0,
                              (uint8_t *)dst, (int64_t)dst_sz);
}

static bool rt_cuda_cast_ensure(RtState *st); /* rt_cuda_cast.h (CR9-W1) */

static void rt_cu_pool_cap_from_env(RtState *st); /* CR11-W5 */
static bool rt_cu_pool_join_hook(void *st); /* CR11-W5 */

/* True only when dlerror() matches an exact full-string absence diagnostic for libcuda.so.1 itself
 * (never malformed ELF, unresolved symbol, missing transitive DT_NEEDED such as libaudit_libcuda.so.1,
 * or permission error). */
static bool rt_cuda_dlopen_is_absent(const char *derr) {
    return derr && ck_as_dlopen_is_absent((const uint8_t *)derr, (int64_t)strlen(derr)) != 0;
}

static bool rt_cuda_probe_path(const char *path, char *found_path, size_t found_cap) {
    struct stat st;
    errno = 0;
    if (lstat(path, &st) == 0 || (errno != ENOENT && errno != ENOTDIR)) {
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "%s", path);
        return true;
    }
    return false;
}

static bool rt_cuda_join_path(char *out, size_t out_cap, const char *dir, size_t dir_len,
                              const char *rel) {
    return ck_as_join_path((const uint8_t *)(dir ? dir : ""), (int64_t)dir_len,
                           (const uint8_t *)rel, (int64_t)strlen(rel),
                           (uint8_t *)out, (int64_t)out_cap) > 0;
}

typedef struct {
    unsigned hw_mask;
    bool legacy_hwcaps;
    bool legacy_avx512_1;
    bool legacy_hwcap_x86_64;
    bool inhibit_cache;
    bool has_mask;
    unsigned mask_bits;
    const char *at_platform;
    char prepend_list[4096];
    size_t prepend_len;
    bool prepend_overflow;
} RtCudaHwcapsCtx;

#if defined(__GLIBC__)
static bool rt_cuda_parse_glibc_legacy_hwcaps(const char *ver) {
    return !ver || ck_as_parse_glibc_legacy((const uint8_t *)ver, (int64_t)strlen(ver)) != 0;
}
#endif

#if defined(__x86_64__)
static const char *rt_cuda_resolve_legacy_platform_x86(
    bool is_intel, bool has_xeon_phi, bool has_zmm,
    bool has_haswell, bool has_ymm, const char *at_platform) {
    int64_t f = (is_intel ? 1 : 0) | (has_xeon_phi ? 2 : 0) | (has_zmm ? 4 : 0) |
                (has_haswell ? 8 : 0) | (has_ymm ? 16 : 0);
    int64_t r = ck_as_legacy_platform_x86(f);
    return r == 1 ? "xeon_phi" : (r == 2 ? "haswell" : at_platform);
}
#endif

#if defined(__linux__)
static bool rt_cuda_parse_cmdline_hwcaps(RtCudaHwcapsCtx *ctx, char *err_path, size_t err_cap) {
    errno = 0;
    int fd = open("/proc/self/cmdline", O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        if (err_path && err_cap > 0) snprintf(err_path, err_cap, "/proc/self/cmdline");
        return false;
    }
    CkCmdlineSt pst;
    memset(&pst, 0, sizeof(pst));
    pst.mode = 1; /* skip argv[0] */
    char buf[4096];
    for (;;) {
        errno = 0;
        ssize_t r = read(fd, buf, sizeof(buf));
        if (r < 0) {
            if (errno == EINTR) continue;
            close(fd);
            if (err_path && err_cap > 0) snprintf(err_path, err_cap, "/proc/self/cmdline");
            return false;
        }
        if (r == 0) break;
        if (ck_as_hwcaps_cmdline_step((const uint8_t *)buf, (int64_t)r, (uint8_t *)&pst,
                                      (int64_t)sizeof(pst), (uint8_t *)ctx->prepend_list,
                                      (int64_t)sizeof(ctx->prepend_list)) != 0)
            break;
    }
    close(fd);
    int64_t ok = ck_as_hwcaps_cmdline_finish((uint8_t *)&pst, (int64_t)sizeof(pst),
                                             (uint8_t *)ctx->prepend_list, (int64_t)sizeof(ctx->prepend_list));
    ctx->inhibit_cache = pst.inhibit_cache != 0;
    ctx->has_mask = pst.has_mask != 0;
    ctx->mask_bits = (unsigned)pst.mask_bits;
    ctx->prepend_len = (size_t)pst.prepend_len;
    ctx->prepend_overflow = pst.prepend_overflow != 0;
    if (!ok) {
        if (err_path && err_cap > 0) snprintf(err_path, err_cap, "<hwcaps-prepend-too-long>");
        return false;
    }
    return true;
}
#endif

/* Computes active glibc-hwcaps bitmask, legacy subdirs, and ld.so cmdline options once per scan.
 * On glibc >= 2.33 x86-64, reads glibc's own post-tunables active CPU feature bitmap directly via
 * <sys/platform/x86.h> CPU_FEATURE_ACTIVE(...) so GLIBC_TUNABLES overrides (including duplicate
 * execve entries and post-startup setenv/unsetenv) match the dynamic loader identically. */
static bool rt_cuda_init_hwcaps_ctx(RtCudaHwcapsCtx *ctx, char *err_path, size_t err_cap) {
    memset(ctx, 0, sizeof(*ctx));
#if defined(__linux__)
    ctx->at_platform = (const char *)getauxval(AT_PLATFORM);
    /* AT_BASE is 0 iff the process was invoked explicitly through ld.so (not direct exec). */
    if (getauxval(AT_BASE) == 0) {
        if (!rt_cuda_parse_cmdline_hwcaps(ctx, err_path, err_cap)) {
            return false;
        }
    }
#else
    (void)err_path;
    (void)err_cap;
#endif
#if defined(__GLIBC__)
    ctx->legacy_hwcaps = rt_cuda_parse_glibc_legacy_hwcaps(gnu_get_libc_version());
#else
    ctx->legacy_hwcaps = true;
#endif
#if defined(__x86_64__)
    unsigned hw = 0;
    bool is_intel = false;
    bool has_xeon_phi = false;
    bool has_zmm = false;
    bool has_haswell = false;
    bool has_ymm = false;
    bool v4_feat = false;
#if defined(__GNUC__) || defined(__clang__)
    unsigned a0 = 0, b0 = 0, c0 = 0, d0 = 0;
    __get_cpuid(0, &a0, &b0, &c0, &d0);
    is_intel = (b0 == 0x756e6547u && d0 == 0x49656e69u && c0 == 0x6c65746eu);
#endif
#if RT_CUDA_HAVE_GLIBC_X86_PLATFORM
    bool v2 = CPU_FEATURE_ACTIVE(CMOV) && CPU_FEATURE_ACTIVE(CX8) &&
              CPU_FEATURE_ACTIVE(SSE2) && CPU_FEATURE_ACTIVE(SSE3) &&
              CPU_FEATURE_ACTIVE(SSSE3) && CPU_FEATURE_ACTIVE(SSE4_1) &&
              CPU_FEATURE_ACTIVE(SSE4_2) && CPU_FEATURE_ACTIVE(POPCNT) &&
              CPU_FEATURE_ACTIVE(CMPXCHG16B) && CPU_FEATURE_ACTIVE(LAHF64_SAHF64);
    bool v3 = v2 && CPU_FEATURE_ACTIVE(AVX) && CPU_FEATURE_ACTIVE(AVX2) &&
              CPU_FEATURE_ACTIVE(BMI1) && CPU_FEATURE_ACTIVE(BMI2) &&
              CPU_FEATURE_ACTIVE(F16C) && CPU_FEATURE_ACTIVE(FMA) &&
              CPU_FEATURE_ACTIVE(LZCNT) && CPU_FEATURE_ACTIVE(MOVBE) &&
              CPU_FEATURE_ACTIVE(OSXSAVE);
    bool v4 = v3 && CPU_FEATURE_ACTIVE(AVX512F) && CPU_FEATURE_ACTIVE(AVX512BW) &&
              CPU_FEATURE_ACTIVE(AVX512CD) && CPU_FEATURE_ACTIVE(AVX512DQ) &&
              CPU_FEATURE_ACTIVE(AVX512VL);
    if (v2) hw |= 1u;
    if (v3) hw |= 2u;
    if (v4) hw |= 4u;
    v4_feat = v4;
    has_xeon_phi = CPU_FEATURE_ACTIVE(AVX512CD) &&
                   CPU_FEATURE_ACTIVE(AVX512ER) &&
                   CPU_FEATURE_ACTIVE(AVX512PF);
    has_zmm = true; /* CPU_FEATURE_ACTIVE(AVX512CD/ER/PF) already requires ZMM usability */
    has_haswell = CPU_FEATURE_ACTIVE(AVX2) && CPU_FEATURE_ACTIVE(FMA) &&
                  CPU_FEATURE_ACTIVE(BMI1) && CPU_FEATURE_ACTIVE(BMI2) &&
                  CPU_FEATURE_ACTIVE(LZCNT) && CPU_FEATURE_ACTIVE(MOVBE) &&
                  CPU_FEATURE_ACTIVE(POPCNT);
    has_ymm = CPU_FEATURE_ACTIVE(OSXSAVE);
#elif defined(__GNUC__) || defined(__clang__)
    unsigned max_leaf = __get_cpuid_max(0, NULL);
    unsigned max_ext = __get_cpuid_max(0x80000000u, NULL);
    unsigned a1 = 0, b1 = 0, c1 = 0, d1 = 0;
    unsigned a7 = 0, b7 = 0, c7 = 0, d7 = 0;
    unsigned ax = 0, bx = 0, cx = 0, dx = 0;
    if (max_leaf >= 1) __get_cpuid(1, &a1, &b1, &c1, &d1);
    if (max_leaf >= 7) __get_cpuid_count(7, 0, &a7, &b7, &c7, &d7);
    if (max_ext >= 0x80000001u) __get_cpuid(0x80000001u, &ax, &bx, &cx, &dx);
    bool v2 = ((d1 & (1u << 8)) != 0) && ((d1 & (1u << 15)) != 0) &&
              ((d1 & (1u << 26)) != 0) && ((c1 & (1u << 0)) != 0) &&
              ((c1 & (1u << 9)) != 0) && ((c1 & (1u << 19)) != 0) &&
              ((c1 & (1u << 20)) != 0) && ((c1 & (1u << 23)) != 0) &&
              ((c1 & (1u << 13)) != 0) && ((cx & (1u << 0)) != 0);
    unsigned xcr0_lo = 0, xcr0_hi = 0;
    bool osxsave = (c1 & (1u << 27)) != 0;
    if (osxsave) {
        __asm__ volatile("xgetbv" : "=a"(xcr0_lo), "=d"(xcr0_hi) : "c"(0));
        (void)xcr0_hi;
    }
    has_ymm = osxsave && ((xcr0_lo & 0x6u) == 0x6u);
    has_zmm = osxsave && ((xcr0_lo & 0xE6u) == 0xE6u);
    has_haswell = ((b7 & (1u << 5)) != 0) && ((c1 & (1u << 12)) != 0) &&
                  ((b7 & (1u << 3)) != 0) && ((b7 & (1u << 8)) != 0) &&
                  ((cx & (1u << 5)) != 0) && ((c1 & (1u << 22)) != 0) &&
                  ((c1 & (1u << 23)) != 0);
    has_xeon_phi = ((b7 & (1u << 28)) != 0) &&
                   ((b7 & (1u << 27)) != 0) &&
                   ((b7 & (1u << 26)) != 0);
    bool v3 = v2 && has_ymm && ((c1 & (1u << 28)) != 0) && has_haswell &&
              ((c1 & (1u << 29)) != 0);
    bool v4 = v3 && has_zmm && ((b7 & (1u << 16)) != 0) && ((b7 & (1u << 30)) != 0) &&
              ((b7 & (1u << 28)) != 0) && ((b7 & (1u << 17)) != 0) &&
              ((b7 & (1u << 31)) != 0);
    if (v2) hw |= 1u;
    if (v3) hw |= 2u;
    if (v4) hw |= 4u;
    v4_feat = v4;
#else
    hw = 1u | 2u | 4u;
#endif
    ctx->at_platform = rt_cuda_resolve_legacy_platform_x86(
        is_intel, has_xeon_phi, has_zmm, has_haswell, has_ymm, ctx->at_platform);
#if defined(__linux__)
    {
        /* Use unmasked getauxval(AT_HWCAP) directly as a strictly fail-closed superset:
         * narrowing via getenv("LD_HWCAP_MASK") would fail open when GLIBC_TUNABLES=
         * glibc.cpu.hwcap_mask=... overrides LD_HWCAP_MASK at startup or after post-startup
         * setenv("LD_HWCAP_MASK", ...), whereas unmasked AT_HWCAP has zero false failures
         * on clean CPU-only hosts and never misses a loader-reachable legacy libcuda.so.1. */
        unsigned long hwcap = getauxval(AT_HWCAP);
        ctx->legacy_hwcap_x86_64 = (hwcap & 0x2UL) != 0;
        ctx->legacy_avx512_1 = (hwcap & 0x4UL) != 0;
        (void)v4_feat;
    }
#else
    ctx->legacy_hwcap_x86_64 = true;
    ctx->legacy_avx512_1 = is_intel && v4_feat;
#endif
    if (ctx->has_mask) hw &= ctx->mask_bits;
    ctx->hw_mask = hw;
#endif
    return true;
}

/* Probes every non-empty ':'-separated component of the final --glibc-hwcaps-prepend list
 * literally under <dir>/glibc-hwcaps/<name>/libcuda.so.1 (matching glibc 2.34 dl-hwcaps.c,
 * including names containing '/', '.', or '..'; fails closed on path truncation). */
static bool rt_cuda_probe_hwcaps_prepend_list(const RtCudaHwcapsCtx *ctx,
                                              const char *dir, size_t dir_len,
                                              char *found_path, size_t found_cap) {
    size_t i = 0;
    while (i < ctx->prepend_len) {
        size_t start = i;
        while (i < ctx->prepend_len && ctx->prepend_list[i] != ':') ++i;
        size_t nlen = i - start;
        if (i < ctx->prepend_len && ctx->prepend_list[i] == ':') ++i;
        if (nlen == 0) continue;
        char rel[4096];
        int rn = snprintf(rel, sizeof(rel), "glibc-hwcaps/%.*s/libcuda.so.1",
                          (int)nlen, ctx->prepend_list + start);
        if (rn <= 0 || (size_t)rn >= sizeof(rel)) {
            if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<hwcaps-prepend-too-long>");
            return true;
        }
        char cand[4096];
        if (!rt_cuda_join_path(cand, sizeof(cand), dir, dir_len, rel)) {
            if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<hwcaps-prepend-path-too-long>");
            return true;
        }
        if (rt_cuda_probe_path(cand, found_path, found_cap)) return true;
    }
    return false;
}

/* Checks whether a single intermediate legacy directory exists (or fails closed on non-ENOENT). */
static int rt_cuda_probe_dir_exists(const char *sub, char *found_path, size_t found_cap) {
    struct stat st;
    errno = 0;
    if (lstat(sub, &st) != 0) {
        if (errno != ENOENT && errno != ENOTDIR) {
            if (found_path && found_cap > 0) snprintf(found_path, found_cap, "%s", sub);
            return -1;
        }
        return 0;
    }
    if (S_ISDIR(st.st_mode)) return 1;
    if (S_ISLNK(st.st_mode)) {
        struct stat st2;
        errno = 0;
        if (stat(sub, &st2) == 0) return S_ISDIR(st2.st_mode) ? 1 : 0;
        if (errno != ENOENT && errno != ENOTDIR) {
            if (found_path && found_cap > 0) snprintf(found_path, found_cap, "%s", sub);
            return -1;
        }
    }
    return 0;
}

/* Probes one search directory matching glibc's exact order: base dir, --glibc-hwcaps-prepend,
 * active glibc-hwcaps/x86-64-v{4,3,2}, and (on glibc < 2.37 only) the exact _dl_important_hwcaps()
 * legacy subset power-set (never deduping AT_PLATFORM against HWCAP_X86_64, so glibc 2.34's
 * tls/x86_64/x86_64 and x86_64/x86_64 are probed while non-glibc tls/tls and x86_64/tls are not;
 * glibc >= 2.37 removed legacy hwcap subdirectories completely). */
static bool rt_cuda_check_dir_for_libcuda(const RtCudaHwcapsCtx *ctx,
                                          const char *dir, size_t dir_len,
                                          char *found_path, size_t found_cap) {
    char cand[4096];
    if (rt_cuda_join_path(cand, sizeof(cand), dir, dir_len, "libcuda.so.1") &&
        rt_cuda_probe_path(cand, found_path, found_cap)) {
        return true;
    }
    if (ctx->prepend_len > 0 &&
        rt_cuda_probe_hwcaps_prepend_list(ctx, dir, dir_len, found_path, found_cap)) {
        return true;
    }
#if defined(__x86_64__)
    static const struct {
        unsigned bit;
        const char *rel;
    } k_hwcaps[] = {
        {4u, "glibc-hwcaps/x86-64-v4/libcuda.so.1"},
        {2u, "glibc-hwcaps/x86-64-v3/libcuda.so.1"},
        {1u, "glibc-hwcaps/x86-64-v2/libcuda.so.1"},
    };
    for (size_t i = 0; i < sizeof(k_hwcaps) / sizeof(k_hwcaps[0]); ++i) {
        if ((ctx->hw_mask & k_hwcaps[i].bit) == 0) continue;
        if (rt_cuda_join_path(cand, sizeof(cand), dir, dir_len, k_hwcaps[i].rel) &&
            rt_cuda_probe_path(cand, found_path, found_cap)) {
            return true;
        }
    }
#endif
    if (!ctx->legacy_hwcaps) return false;
    /* Build ordered legacy hwcaps tokens matching glibc < 2.37 _dl_important_hwcaps():
     * ["tls", GLRO(dl_platform) (if != "tls"), ("avx512_1" if AT_HWCAP & 0x4), ("x86_64" if AT_HWCAP & 0x2)].
     * Note: AT_PLATFORM ("x86_64" on AMD, "haswell"/"xeon_phi" on Intel) and HWCAP_X86_64 ("x86_64")
     * are intentionally separate tokens gated by unmasked AT_HWCAP (strictly fail-closed superset
     * over startup glibc.cpu.hwcap_mask / LD_HWCAP_MASK and immune to post-startup setenv). */
    const char *tokens[6];
    size_t n_tok = 0;
#if defined(__x86_64__)
    tokens[n_tok++] = "tls";
    if (ctx->at_platform && ctx->at_platform[0] != '\0' && strcmp(ctx->at_platform, "tls") != 0) {
        tokens[n_tok++] = ctx->at_platform;
    }
    if (ctx->legacy_avx512_1) {
        tokens[n_tok++] = "avx512_1";
    }
    if (ctx->legacy_hwcap_x86_64) {
        tokens[n_tok++] = "x86_64";
    }
#elif defined(__aarch64__)
    tokens[n_tok++] = "tls";
    tokens[n_tok++] = "aarch64";
    tokens[n_tok++] = "v8";
    tokens[n_tok++] = "neon";
#else
    tokens[n_tok++] = "tls";
    if (ctx->at_platform && ctx->at_platform[0] != '\0' && strcmp(ctx->at_platform, "tls") != 0) {
        tokens[n_tok++] = ctx->at_platform;
    }
#endif
    unsigned max_mask = (1u << n_tok);
    for (unsigned mask = max_mask - 1u; mask >= 1u; --mask) {
        char cur[4096];
        size_t cur_len = 0;
        if (dir_len == 0) {
            cur[0] = '.';
            cur[1] = '\0';
            cur_len = 1;
        } else {
            size_t dl = dir_len;
            while (dl > 1 && dir[dl - 1] == '/') dl--;
            if (dl >= sizeof(cur)) continue;
            memcpy(cur, dir, dl);
            cur[dl] = '\0';
            cur_len = dl;
        }
        bool ok = true;
        for (size_t bit = 0; bit < n_tok; ++bit) {
            if ((mask & (1u << bit)) == 0) continue;
            char next[4096];
            if (!rt_cuda_join_path(next, sizeof(next), cur, cur_len, tokens[bit])) {
                ok = false;
                break;
            }
            int st = rt_cuda_probe_dir_exists(next, found_path, found_cap);
            if (st < 0) return true;
            if (st == 0) {
                ok = false;
                break;
            }
            cur_len = strlen(next);
            memcpy(cur, next, cur_len + 1);
        }
        if (ok && rt_cuda_join_path(cand, sizeof(cand), cur, cur_len, "libcuda.so.1") &&
            rt_cuda_probe_path(cand, found_path, found_cap)) {
            return true;
        }
    }
    return false;
}

static bool rt_cuda_check_ld_so_cache(char *found_path, size_t found_cap) {
    enum { RT_LD_CACHE_MAX = 8 * 1024 * 1024 };
    errno = 0;
    int fd = open("/etc/ld.so.cache", O_RDONLY | O_CLOEXEC);
    if (fd < 0) {
        if (errno != ENOENT && errno != ENOTDIR) {
            if (found_path && found_cap > 0) snprintf(found_path, found_cap, "/etc/ld.so.cache");
            return true;
        }
        return false;
    }
    struct stat st;
    errno = 0;
    if (fstat(fd, &st) != 0) {
        close(fd);
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "/etc/ld.so.cache");
        return true;
    }
    if (!S_ISREG(st.st_mode) || st.st_size <= 0) {
        close(fd);
        return false;
    }
    size_t cap = (size_t)st.st_size;
    if (cap > RT_LD_CACHE_MAX) cap = RT_LD_CACHE_MAX;
    char *buf = (char *)malloc(cap + 1);
    if (!buf) {
        close(fd);
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<ld-so-cache-oom>");
        return true;
    }
    size_t nread = 0;
    while (nread < cap) {
        ssize_t r = read(fd, buf + nread, cap - nread);
        if (r < 0) {
            if (errno == EINTR) continue;
            free(buf);
            close(fd);
            if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<ld-so-cache-read-error>");
            return true;
        }
        if (r == 0) break;
        nread += (size_t)r;
    }
    close(fd);
    buf[nread] = '\0';

    bool hit = false;
    int64_t pos = 0, span[2] = {0, 0};
    while (ck_as_ld_cache_next((const uint8_t *)buf, (int64_t)nread, pos, (uint8_t *)span, 16) != 0) {
        if (rt_cuda_probe_path(buf + span[0], found_path, found_cap)) {
            hit = true;
            break;
        }
        pos = span[1];
    }
    free(buf);
    return hit;
}

static bool rt_cuda_nvidia_driver_present(char *found_path, size_t found_cap) {
    static const char *const k_drv_nodes[] = {
        "/proc/driver/nvidia/version",
        "/dev/nvidiactl",
    };
    for (size_t i = 0; i < sizeof(k_drv_nodes) / sizeof(k_drv_nodes[0]); ++i) {
        if (rt_cuda_probe_path(k_drv_nodes[i], found_path, found_cap)) return true;
    }
    return false;
}

#if defined(__linux__) && defined(__GLIBC__) && (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 4))
/* Detect unreadable (mode 000 file/dir) libcuda.so.1 entries or dangling symlinks on the exact
 * glibc loader search path for this runtime object (self_lmap).
 * Queries ONLY self_lmap via dladdr1(..., RTLD_DL_LINKMAP) + dlinfo(self_lmap, RTLD_DI_SERINFO):
 *   - zero foreign-DSO dl_iterate_phdr / dlopen(RTLD_NOLOAD) / dlclose() (immune to UAF and
 *     destructor self-deadlock under concurrent dlopen/dlclose),
 *   - exact match to glibc's startup LD_LIBRARY_PATH, ld.so --library-path, DT_RPATH / DT_RUNPATH
 *     along the runtime's real l_loader chain, DST expansion ($ORIGIN/$LIB/$PLATFORM), symlinks,
 *     renamed directories, and default system dirs,
 *   - fails closed (returns true) on any loader-query failure or OOM so unknown loader state is
 *     never misclassified as ERR_NO_CUDA UNAVAILABLE. */
static bool rt_cuda_libcuda_exists_on_search_path(char *found_path, size_t found_cap) {
    Dl_info dli;
    void *self_lmap = NULL;
    if (!dladdr1((const void *)&rt_cuda_libcuda_exists_on_search_path, &dli, &self_lmap,
                 RTLD_DL_LINKMAP) ||
        !self_lmap) {
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<loader-linkmap-unavailable>");
        return true;
    }
    Dl_serinfo ssz;
    memset(&ssz, 0, sizeof(ssz));
    if (dlinfo(self_lmap, RTLD_DI_SERINFOSIZE, &ssz) != 0 || ssz.dls_size < sizeof(Dl_serinfo)) {
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<loader-serinfosize-failed>");
        return true;
    }
    Dl_serinfo *si = (Dl_serinfo *)malloc(ssz.dls_size);
    if (!si) {
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<loader-serinfo-oom>");
        return true;
    }
    memset(si, 0, ssz.dls_size);
    si->dls_size = ssz.dls_size;
    si->dls_cnt = ssz.dls_cnt;
    if (dlinfo(self_lmap, RTLD_DI_SERINFO, si) != 0) {
        free(si);
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<loader-serinfo-failed>");
        return true;
    }
    RtCudaHwcapsCtx hwctx;
    if (!rt_cuda_init_hwcaps_ctx(&hwctx, found_path, found_cap)) {
        free(si);
        return true;
    }
    bool hit = false;
    for (unsigned int j = 0; j < si->dls_cnt; ++j) {
        const char *d = si->dls_serpath[j].dls_name;
        if (!d || d[0] == '\0') continue;
        size_t dlen = strlen(d);
        while (dlen > 2 && d[dlen - 2] == '/' && d[dlen - 1] == '.') dlen -= 2;
        while (dlen > 1 && d[dlen - 1] == '/') --dlen;
        if (rt_cuda_check_dir_for_libcuda(&hwctx, d, dlen, found_path, found_cap)) {
            hit = true;
            break;
        }
    }
    free(si);
    if (hit) return true;
    if (hwctx.inhibit_cache) return false;
    return rt_cuda_check_ld_so_cache(found_path, found_cap);
}
#else
static void rt_cuda_get_origin_dir(char *out, size_t out_cap) {
#if defined(__linux__)
    ssize_t n = readlink("/proc/self/exe", out, out_cap - 1);
    if (n > 0 && (size_t)n < out_cap) {
        out[n] = '\0';
        char *slash = strrchr(out, '/');
        if (!slash) {
            snprintf(out, out_cap, ".");
        } else if (slash == out) {
            out[1] = '\0';
        } else {
            *slash = '\0';
        }
        return;
    }
#endif
    snprintf(out, out_cap, ".");
}

static bool rt_cuda_match_dst(const char *s, size_t rem, int which, size_t *consumed) {
    int64_t adv = ck_as_match_dst((const uint8_t *)s, (int64_t)rem, which);
    if (adv <= 0) return false;
    *consumed = (size_t)adv;
    return true;
}

static bool rt_cuda_expand_dst_once(const char *entry, size_t entry_len,
                                    const char *origin, const char *lib_val, const char *plat_val,
                                    char *out, size_t out_cap, size_t *out_len) {
    size_t j = 0;
    for (size_t i = 0; i < entry_len; ) {
        size_t adv = 0;
        const char *rep = NULL;
        if (entry[i] == '$') {
            size_t rem = entry_len - i;
            if (rt_cuda_match_dst(entry + i, rem, 0, &adv)) rep = origin;
            else if (rt_cuda_match_dst(entry + i, rem, 1, &adv)) rep = lib_val;
            else if (rt_cuda_match_dst(entry + i, rem, 2, &adv)) rep = plat_val;
        }
        if (rep) {
            size_t rlen = strlen(rep);
            if (j + rlen >= out_cap) return false;
            memcpy(out + j, rep, rlen);
            j += rlen;
            i += adv;
        } else {
            if (j + 1 >= out_cap) return false;
            out[j++] = entry[i++];
        }
    }
    out[j] = '\0';
    *out_len = j;
    return true;
}

static bool rt_cuda_check_ld_entry(const RtCudaHwcapsCtx *hwctx,
                                   const char *entry, size_t entry_len, const char *origin,
                                   char *found_path, size_t found_cap) {
    if (!memchr(entry, '$', entry_len)) {
        return rt_cuda_check_dir_for_libcuda(hwctx, entry, entry_len, found_path, found_cap);
    }
#if defined(__aarch64__)
    static const char *const k_plat_vals[] = { "aarch64" };
#else
    static const char *const k_plat_vals[] = { "x86_64", "haswell" };
#endif
    static const char *const k_lib_vals[] = {
        "lib64",
        "lib",
        "lib/x86_64-linux-gnu",
        "lib/aarch64-linux-gnu",
    };
    char expanded[4096];
    for (size_t pi = 0; pi < sizeof(k_plat_vals) / sizeof(k_plat_vals[0]); ++pi) {
        for (size_t i = 0; i < sizeof(k_lib_vals) / sizeof(k_lib_vals[0]); ++i) {
            size_t elen = 0;
            if (rt_cuda_expand_dst_once(entry, entry_len, origin, k_lib_vals[i], k_plat_vals[pi],
                                        expanded, sizeof(expanded), &elen) &&
                rt_cuda_check_dir_for_libcuda(hwctx, expanded, elen, found_path, found_cap)) {
                return true;
            }
        }
    }
    return false;
}

static bool rt_cuda_check_path_list(const RtCudaHwcapsCtx *hwctx,
                                    const char *plist, const char *origin,
                                    bool split_semicolon,
                                    char *found_path, size_t found_cap) {
    if (!plist || plist[0] == '\0') return false;
    for (const char *p = plist; ; ) {
        const char *c = split_semicolon ? strpbrk(p, ":;") : strchr(p, ':');
        size_t len = c ? (size_t)(c - p) : strlen(p);
        if (rt_cuda_check_ld_entry(hwctx, p, len, origin, found_path, found_cap)) return true;
        if (!c) break;
        p = c + 1;
    }
    return false;
}

#if defined(__linux__)
typedef struct {
    bool is_main;
    char *name;
    char *rpath;
    char *runpath;
    uintptr_t load_addr;
} RtCudaPhdrEntry;

typedef struct {
    RtCudaPhdrEntry inline_entries[64];
    RtCudaPhdrEntry *entries;
    size_t count;
    size_t cap;
    bool oom;
} RtCudaPhdrCtx;

static void rt_cuda_dirname_copy(const char *path, char *out, size_t out_cap) {
    (void)ck_as_dirname_copy((const uint8_t *)(path ? path : ""), path ? (int64_t)strlen(path) : 0,
                             (uint8_t *)out, (int64_t)out_cap);
}

static bool rt_cuda_origin_from_proc_maps(uintptr_t addr, char *out, size_t out_cap) {
    FILE *fp = fopen("/proc/self/maps", "r");
    if (!fp) return false;
    char line[4608];
    bool ok = false;
    while (fgets(line, sizeof(line), fp) != NULL) {
        char *p = line;
        unsigned long long start = strtoull(p, &p, 16);
        if (*p != '-') continue;
        ++p;
        unsigned long long end = strtoull(p, &p, 16);
        if ((unsigned long long)addr < start || (unsigned long long)addr >= end) continue;
        for (int col = 0; col < 4; ++col) {
            while (*p == ' ' || *p == '\t') ++p;
            while (*p && *p != ' ' && *p != '\t' && *p != '\n' && *p != '\r') ++p;
        }
        while (*p == ' ' || *p == '\t') ++p;
        size_t len = strlen(p);
        while (len > 0 && (p[len - 1] == '\n' || p[len - 1] == '\r')) {
            p[--len] = '\0';
        }
        if (p[0] != '/') break;
        if (len > 10 && strcmp(p + len - 10, " (deleted)") == 0) {
            p[len - 10] = '\0';
        }
        rt_cuda_dirname_copy(p, out, out_cap);
        ok = true;
        break;
    }
    fclose(fp);
    return ok;
}

static int rt_cuda_phdr_cb(struct dl_phdr_info *info, size_t size, void *data) {
    (void)size;
    RtCudaPhdrCtx *ctx = (RtCudaPhdrCtx *)data;
    if (!info || !ctx) return 1;
    if (!info->dlpi_phdr || info->dlpi_phnum == 0) return 0;
    bool is_main = (!info->dlpi_name || info->dlpi_name[0] == '\0');
    /* Skip vDSO/gate pseudo-objects only when basename-only (no '/'). */
    if (!is_main && strchr(info->dlpi_name, '/') == NULL &&
        (strncmp(info->dlpi_name, "linux-vdso", 10) == 0 ||
         strncmp(info->dlpi_name, "linux-gate", 10) == 0)) {
        return 0;
    }

    const ElfW(Dyn) *dyn = NULL;
    uintptr_t load_addr = 0;
    bool has_load = false;
    for (ElfW(Half) i = 0; i < info->dlpi_phnum; ++i) {
        if (!dyn && info->dlpi_phdr[i].p_type == PT_DYNAMIC) {
            dyn = (const ElfW(Dyn) *)(uintptr_t)(info->dlpi_addr + info->dlpi_phdr[i].p_vaddr);
        }
        if (!has_load && info->dlpi_phdr[i].p_type == PT_LOAD && info->dlpi_phdr[i].p_memsz > 0) {
            load_addr = (uintptr_t)(info->dlpi_addr + info->dlpi_phdr[i].p_vaddr);
            has_load = true;
        }
    }
    if (!dyn) return 0;

    ElfW(Addr) strtab_raw = 0;
    size_t strsz = 0;
    bool has_rpath = false, has_runpath = false;
    size_t rpath_off = 0, runpath_off = 0;
    for (const ElfW(Dyn) *d = dyn; d->d_tag != DT_NULL; ++d) {
        if (d->d_tag == DT_STRTAB) strtab_raw = d->d_un.d_ptr;
        else if (d->d_tag == DT_STRSZ) strsz = (size_t)d->d_un.d_val;
        else if (d->d_tag == DT_RPATH) { has_rpath = true; rpath_off = (size_t)d->d_un.d_val; }
        else if (d->d_tag == DT_RUNPATH) { has_runpath = true; runpath_off = (size_t)d->d_un.d_val; }
    }
    if (!strtab_raw || (!has_rpath && !has_runpath)) return 0;

    const char *strtab = (info->dlpi_addr && strtab_raw < info->dlpi_addr)
                             ? (const char *)(uintptr_t)(info->dlpi_addr + strtab_raw)
                             : (const char *)(uintptr_t)strtab_raw;
    const char *rpath = (has_rpath && (strsz == 0 || rpath_off < strsz)) ? (strtab + rpath_off) : NULL;
    const char *runpath = (has_runpath && (strsz == 0 || runpath_off < strsz)) ? (strtab + runpath_off) : NULL;
    if (!rpath && !runpath) return 0;

    if (ctx->count == ctx->cap) {
        if (ctx->cap >= ((size_t)1 << 20)) {
            ctx->oom = true;
            return 1;
        }
        size_t new_cap = ctx->cap * 2;
        RtCudaPhdrEntry *grown = NULL;
        if (ctx->entries == ctx->inline_entries) {
            grown = (RtCudaPhdrEntry *)malloc(new_cap * sizeof(RtCudaPhdrEntry));
            if (grown) memcpy(grown, ctx->inline_entries, ctx->count * sizeof(RtCudaPhdrEntry));
        } else {
            grown = (RtCudaPhdrEntry *)realloc(ctx->entries, new_cap * sizeof(RtCudaPhdrEntry));
        }
        if (!grown) {
            ctx->oom = true;
            return 1;
        }
        ctx->entries = grown;
        ctx->cap = new_cap;
    }

    char *name_cp = strdup(is_main ? "" : info->dlpi_name);
    char *rp_cp = rpath ? strdup(rpath) : NULL;
    char *runp_cp = runpath ? strdup(runpath) : NULL;
    if (!name_cp || (rpath && !rp_cp) || (runpath && !runp_cp)) {
        free(name_cp);
        free(rp_cp);
        free(runp_cp);
        ctx->oom = true;
        return 1;
    }

    RtCudaPhdrEntry *e = &ctx->entries[ctx->count++];
    e->is_main = is_main;
    e->name = name_cp;
    e->rpath = rp_cp;
    e->runpath = runp_cp;
    e->load_addr = has_load ? load_addr : 0;
    return 0;
}

static bool rt_cuda_check_elf_rpath_runpath(const RtCudaHwcapsCtx *hwctx,
                                            const char *exe_origin,
                                            char *found_path, size_t found_cap) {
    RtCudaPhdrCtx ctx;
    ctx.entries = ctx.inline_entries;
    ctx.count = 0;
    ctx.cap = sizeof(ctx.inline_entries) / sizeof(ctx.inline_entries[0]);
    ctx.oom = false;
    dl_iterate_phdr(rt_cuda_phdr_cb, &ctx);

    bool hit = false;
    if (ctx.oom) {
        if (found_path && found_cap > 0) snprintf(found_path, found_cap, "<loader-phdr-oom>");
        hit = true;
    }
    for (size_t i = 0; i < ctx.count && !hit; ++i) {
        const RtCudaPhdrEntry *e = &ctx.entries[i];
        char obj_origin[4096];
        if (e->is_main) {
            snprintf(obj_origin, sizeof(obj_origin), "%s", exe_origin);
        } else if (e->load_addr != 0 &&
                   rt_cuda_origin_from_proc_maps(e->load_addr, obj_origin, sizeof(obj_origin))) {
            /* resolved from /proc/self/maps */
        } else if (e->name && strchr(e->name, '/') != NULL) {
            rt_cuda_dirname_copy(e->name, obj_origin, sizeof(obj_origin));
        } else {
            snprintf(obj_origin, sizeof(obj_origin), ".");
        }
        if (e->rpath && rt_cuda_check_path_list(hwctx, e->rpath, obj_origin, false, found_path, found_cap)) {
            hit = true;
            break;
        }
        if (e->runpath && rt_cuda_check_path_list(hwctx, e->runpath, obj_origin, false, found_path, found_cap)) {
            hit = true;
            break;
        }
    }
    for (size_t i = 0; i < ctx.count; ++i) {
        free(ctx.entries[i].name);
        free(ctx.entries[i].rpath);
        free(ctx.entries[i].runpath);
    }
    if (ctx.entries != ctx.inline_entries) free(ctx.entries);
    return hit;
}
#else
static bool rt_cuda_check_elf_rpath_runpath(const RtCudaHwcapsCtx *hwctx,
                                            const char *exe_origin,
                                            char *found_path, size_t found_cap) {
    (void)hwctx;
    (void)exe_origin;
    (void)found_path;
    (void)found_cap;
    return false;
}
#endif

static bool rt_cuda_libcuda_exists_on_search_path(char *found_path, size_t found_cap) {
    RtCudaHwcapsCtx hwctx;
    if (!rt_cuda_init_hwcaps_ctx(&hwctx, found_path, found_cap)) return true;
    char origin[4096];
    rt_cuda_get_origin_dir(origin, sizeof(origin));
    if (rt_cuda_check_elf_rpath_runpath(&hwctx, origin, found_path, found_cap)) return true;
    const char *ldp = getenv("LD_LIBRARY_PATH");
    if (rt_cuda_check_path_list(&hwctx, ldp, origin, true, found_path, found_cap)) return true;
    static const char *const k_sys_dirs[] = {
        "/lib64",
        "/usr/lib64",
        "/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "/lib",
        "/usr/lib",
        "/usr/local/cuda/lib64",
        "/usr/local/cuda/targets/x86_64-linux/lib",
        "/usr/local/nvidia/lib64",
    };
    for (size_t i = 0; i < sizeof(k_sys_dirs) / sizeof(k_sys_dirs[0]); ++i) {
        if (rt_cuda_check_dir_for_libcuda(&hwctx, k_sys_dirs[i], strlen(k_sys_dirs[i]), found_path, found_cap))
            return true;
    }
    return rt_cuda_check_ld_so_cache(found_path, found_cap);
}
#endif

/* Initialize CUDA driver state with explicit status classification.
 * Contract: RT_CUDA_INIT_UNAVAILABLE is returned ONLY when:
 *   (a) non-mock dlopen("libcuda.so.1") fails with an exact absence dlerror, AND libcuda.so.1
 *       is not present or unreadable (lstat == 0 || EACCES) across host/caller DT_RPATH/DT_RUNPATH,
 *       LD_LIBRARY_PATH (with ':'/';' splitting, DST expansion, glibc-hwcaps/<subarch>, and
 *       nested legacy capability subdirs up to depth 4), standard system dirs, or /etc/ld.so.cache,
 *       AND neither /proc/driver/nvidia/version nor /dev/nvidiactl is present, OR
 *   (b) cuInit returns CUDA_ERROR_NO_DEVICE (100), OR
 *   (c) cuDeviceGetCount returns (CUDA_SUCCESS, count == 0) or CUDA_ERROR_NO_DEVICE (100).
 * Every driver/stub/version (including 34 and 35), missing-symbol, loader, permission,
 * invalid-ordinal, context, or stream fault returns RT_CUDA_INIT_FAIL. */
static RtCudaInitStatus rt_cuda_init_ex(RtState *st, bool require_cuda, int device_id,
                                        char *errbuf, size_t errsz) {
    rt_cu_pool_cap_from_env(st); /* CR11-W5 */
    st->cu_pool_join_fn = rt_cu_pool_join_hook;
    if (device_id < 0) {
        st->is_cuda = false;
        if (errbuf && errsz > 0) {
            snprintf(errbuf, errsz, "invalid CUDA device_id: %d", device_id);
        }
        return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
    }

    const char *allow_mock = getenv("ALIEN_ML_ALLOW_MOCK");
    const char *mock_lib = getenv("ALIEN_ML_CUDA_LIB");
    const char *lib_path = "libcuda.so.1";
    bool is_mock = false;

    if (allow_mock && strcmp(allow_mock, "1") == 0 && mock_lib && mock_lib[0] != '\0') {
        fprintf(stderr, "[alien-ml-rt] WARNING: loading test mock CUDA lib: %s\n", mock_lib);
        lib_path = mock_lib;
        is_mock = true;
    }

    void *h = dlopen(lib_path, RTLD_NOW);
    if (!h) {
        /* Copy dlerror() immediately: subsequent dlopen(RTLD_NOLOAD)/dlinfo calls overwrite TLS dlerror(). */
        const char *raw_detail = dlerror();
        char detail[512];
        snprintf(detail, sizeof(detail), "%s", raw_detail ? raw_detail : "unknown");
        st->is_cuda = false;
        if (!require_cuda) return RT_CUDA_INIT_OK;
        if (!is_mock && rt_cuda_dlopen_is_absent(detail)) {
            char found[4096];
            if (rt_cuda_libcuda_exists_on_search_path(found, sizeof(found))) {
                if (errbuf && errsz > 0) {
                    snprintf(errbuf, errsz,
                             "libcuda.so.1 exists or is unreadable at %.120s (%.80s)",
                             found, detail);
                }
                return RT_CUDA_INIT_FAIL;
            }
            if (rt_cuda_nvidia_driver_present(found, sizeof(found))) {
                if (errbuf && errsz > 0) {
                    snprintf(errbuf, errsz,
                             "NVIDIA driver present (%.100s) but libcuda.so.1 failed to load (%.80s)",
                             found, detail);
                }
                return RT_CUDA_INIT_FAIL;
            }
            if (errbuf && errsz > 0) {
                snprintf(errbuf, errsz, "dlopen(%.64s) failed: %.160s", lib_path, detail);
            }
            return RT_CUDA_INIT_UNAVAILABLE;
        }
        if (errbuf && errsz > 0) {
            snprintf(errbuf, errsz, "dlopen(%.64s) failed: %.160s", lib_path, detail);
        }
        return RT_CUDA_INIT_FAIL;
    }

    CudaApi cu;
    memset(&cu, 0, sizeof(cu));
    cu.dl_handle = h;
    cu.is_mock = is_mock;

    struct { const char *name; void *dst; } req_syms[] = {
        {"cuInit", &cu.cuInit}, {"cuDeviceGet", &cu.cuDeviceGet},
        {"cuDevicePrimaryCtxRetain", &cu.cuDevicePrimaryCtxRetain}, {"cuCtxSetCurrent", &cu.cuCtxSetCurrent},
        {"cuMemAlloc_v2", &cu.cuMemAlloc_v2}, {"cuMemFree_v2", &cu.cuMemFree_v2},
        {"cuMemcpyHtoD_v2", &cu.cuMemcpyHtoD_v2}, {"cuMemcpyDtoH_v2", &cu.cuMemcpyDtoH_v2},
        {"cuMemsetD8Async", &cu.cuMemsetD8Async}, {"cuMemsetD32Async", &cu.cuMemsetD32Async},
        {"cuModuleLoadDataEx", &cu.cuModuleLoadDataEx}, {"cuModuleGetFunction", &cu.cuModuleGetFunction},
        {"cuModuleUnload", &cu.cuModuleUnload}, {"cuLaunchKernel", &cu.cuLaunchKernel},
        {"cuStreamCreate", &cu.cuStreamCreate}, {"cuStreamSynchronize", &cu.cuStreamSynchronize},
        {"cuStreamDestroy_v2", &cu.cuStreamDestroy_v2}, {"cuEventCreate", &cu.cuEventCreate},
        {"cuEventRecord", &cu.cuEventRecord}, {"cuEventSynchronize", &cu.cuEventSynchronize},
        {"cuEventDestroy_v2", &cu.cuEventDestroy_v2},
    };
    bool ok = true;
    for (size_t i = 0; ok && i < sizeof(req_syms) / sizeof(req_syms[0]); ++i)
        ok = rt_cuda_load_sym(h, req_syms[i].name, req_syms[i].dst, errbuf, errsz);
    rt_cuda_load_opt_sym(h, "cuDevicePrimaryCtxRelease_v2", &cu.cuDevicePrimaryCtxRelease);
    if (!cu.cuDevicePrimaryCtxRelease)
        ok = ok && rt_cuda_load_sym(h, "cuDevicePrimaryCtxRelease", &cu.cuDevicePrimaryCtxRelease, errbuf, errsz);
    struct { const char *name; void *dst; } opt_syms[] = {
        {"cuDeviceGetCount", &cu.cuDeviceGetCount}, {"cuDeviceGetName", &cu.cuDeviceGetName},
        {"cuDeviceGetAttribute", &cu.cuDeviceGetAttribute}, {"cuFuncGetAttribute", &cu.cuFuncGetAttribute},
        {"cuFuncSetAttribute", &cu.cuFuncSetAttribute}, {"cuEventElapsedTime", &cu.cuEventElapsedTime},
        {"cuMemsetD16Async", &cu.cuMemsetD16Async}, {"cuMemsetD16_v2", &cu.cuMemsetD16_v2},
        {"cuMemcpyDtoD_v2", &cu.cuMemcpyDtoD_v2}, {"cuMemcpyHtoDAsync_v2", &cu.cuMemcpyHtoDAsync_v2},
        {"cuMemcpyDtoHAsync_v2", &cu.cuMemcpyDtoHAsync_v2}, {"cuMemcpyDtoDAsync_v2", &cu.cuMemcpyDtoDAsync_v2},
        {"cuStreamBeginCapture_v2", &cu.cuStreamBeginCapture_v2}, {"cuStreamEndCapture", &cu.cuStreamEndCapture},
        {"cuStreamIsCapturing", &cu.cuStreamIsCapturing}, {"cuStreamGetCaptureInfo_v2", &cu.cuStreamGetCaptureInfo_v2},
        {"cuGraphInstantiateWithFlags", &cu.cuGraphInstantiateWithFlags}, {"cuGraphLaunch", &cu.cuGraphLaunch},
        {"cuGraphExecDestroy", &cu.cuGraphExecDestroy}, {"cuGraphDestroy", &cu.cuGraphDestroy},
        {"cuThreadExchangeStreamCaptureMode", &cu.cuThreadExchangeStreamCaptureMode},
        {"cuMemGetInfo_v2", &cu.cuMemGetInfo_v2}, {"cuStreamWaitEvent", &cu.cuStreamWaitEvent},
        {"cuCtxGetCurrent", &cu.cuCtxGetCurrent},
    };
    for (size_t i = 0; i < sizeof(opt_syms) / sizeof(opt_syms[0]); ++i)
        rt_cuda_load_opt_sym(h, opt_syms[i].name, opt_syms[i].dst);

    if (!ok) {
        dlclose(h);
        st->is_cuda = false;
        return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
    }

    CUresult r = cu.cuInit(0);
    if (r != CUDA_SUCCESS) {
        /* Only CUDA_ERROR_NO_DEVICE (100) indicates host CUDA absence; stub (34) and
         * insufficient-driver (35) are driver installation faults and fail closed. */
        bool unavail = (r == (CUresult)100);
        dlclose(h);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuInit failed: %d", r);
        st->is_cuda = false;
        if (!require_cuda) return RT_CUDA_INIT_OK;
        return unavail ? RT_CUDA_INIT_UNAVAILABLE : RT_CUDA_INIT_FAIL;
    }

    int dev_count = 1;
    if (cu.cuDeviceGetCount) {
        r = cu.cuDeviceGetCount(&dev_count);
        if (r != CUDA_SUCCESS || dev_count <= 0) {
            bool unavail = ((r == CUDA_SUCCESS && dev_count == 0) || r == (CUresult)100);
            dlclose(h);
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuDeviceGetCount failed: r=%d count=%d", r, dev_count);
            st->is_cuda = false;
            if (!require_cuda) return RT_CUDA_INIT_OK;
            return unavail ? RT_CUDA_INIT_UNAVAILABLE : RT_CUDA_INIT_FAIL;
        }
        if (device_id >= dev_count) {
            dlclose(h);
            if (errbuf && errsz > 0) {
                snprintf(errbuf, errsz, "CUDA device_id %d out of range (device_count=%d)",
                         device_id, dev_count);
            }
            st->is_cuda = false;
            return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
        }
    }

    r = cu.cuDeviceGet(&cu.dev, device_id);
    if (r != CUDA_SUCCESS) {
        dlclose(h);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuDeviceGet(%d) failed: %d", device_id, r);
        st->is_cuda = false;
        return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
    }

    char raw_name[128];
    snprintf(raw_name, sizeof(raw_name), "cuda_device_%d", device_id);
    if (cu.cuDeviceGetName) {
        char queried[128];
        memset(queried, 0, sizeof(queried));
        if (cu.cuDeviceGetName(queried, (int)sizeof(queried) - 1, cu.dev) == CUDA_SUCCESS && queried[0] != '\0') {
            queried[sizeof(queried) - 1] = '\0';
            snprintf(raw_name, sizeof(raw_name), "%s", queried);
        }
    }

    char sm_arch[16];
    snprintf(sm_arch, sizeof(sm_arch), "sm_80");
    cu.max_smem_per_block = 49152;
    cu.max_smem_per_block_optin = 49152;
    if (cu.cuDeviceGetAttribute) {
        int cc_major = 0, cc_minor = 0;
        if (cu.cuDeviceGetAttribute(&cc_major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, cu.dev) == CUDA_SUCCESS &&
            cu.cuDeviceGetAttribute(&cc_minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, cu.dev) == CUDA_SUCCESS &&
            cc_major > 0 && cc_major < 100 && cc_minor >= 0 && cc_minor < 10) {
            snprintf(sm_arch, sizeof(sm_arch), "sm_%d%d", cc_major, cc_minor);
        }
        int smem_std = 0, smem_opt = 0;
        if (cu.cuDeviceGetAttribute(&smem_std, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK, cu.dev) == CUDA_SUCCESS &&
            smem_std > 0) {
            cu.max_smem_per_block = smem_std;
            cu.max_smem_per_block_optin = smem_std;
        }
        if (cu.cuDeviceGetAttribute(&smem_opt, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, cu.dev) == CUDA_SUCCESS &&
            smem_opt > cu.max_smem_per_block_optin) {
            cu.max_smem_per_block_optin = smem_opt;
        }
    }

    r = cu.cuDevicePrimaryCtxRetain(&cu.ctx, cu.dev);
    if (r != CUDA_SUCCESS) {
        dlclose(h);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuDevicePrimaryCtxRetain failed: %d", r);
        st->is_cuda = false;
        return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
    }

    cu.caller_ctx_known = cu.cuCtxGetCurrent && cu.cuCtxGetCurrent(&cu.caller_ctx) == CUDA_SUCCESS;
    if (!cu.caller_ctx_known) cu.caller_ctx = NULL;
    r = cu.cuCtxSetCurrent(cu.ctx);
    if (r != CUDA_SUCCESS) {
        cu.cuDevicePrimaryCtxRelease(cu.dev);
        dlclose(h);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuCtxSetCurrent failed: %d", r);
        st->is_cuda = false;
        return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
    }

    /* Keep this a blocking stream: pageable HtoD uploads/fallback fills use
     * the legacy default stream, which orders with this stream in both directions. */
    r = cu.cuStreamCreate(&cu.stream, 0);
    if (r != CUDA_SUCCESS) {
        (void)cu.cuCtxSetCurrent(cu.caller_ctx); /* this thread's own binding (NULL when unknown) */
        cu.cuDevicePrimaryCtxRelease(cu.dev);
        dlclose(h);
        if (errbuf && errsz > 0) snprintf(errbuf, errsz, "cuStreamCreate failed: %d", r);
        st->is_cuda = false;
        return require_cuda ? RT_CUDA_INIT_FAIL : RT_CUDA_INIT_OK;
    }

    /* Pre-create reusable batch timing events once per session (destroyed in rt_cuda_shutdown). */
    if (cu.cuEventCreate && cu.cuEventRecord && cu.cuEventDestroy_v2) {
        if (cu.cuEventCreate(&cu.ev_start, 0) == CUDA_SUCCESS &&
            cu.cuEventCreate(&cu.ev_stop, 0) == CUDA_SUCCESS) {
            cu.has_batch_events = true;
        } else {
            if (cu.ev_start) { cu.cuEventDestroy_v2(cu.ev_start); cu.ev_start = NULL; }
            if (cu.ev_stop) { cu.cuEventDestroy_v2(cu.ev_stop); cu.ev_stop = NULL; }
        }
    }

    cu.loaded = true;
    st->cu = cu;
    st->is_cuda = true;
    rt_cu_dl_ref_inc(st->cu.dl_handle);
    st->device_id = device_id;
    st->device_count = dev_count;
    rt_cuda_sanitize_name(st->device_name, sizeof(st->device_name), raw_name);
    snprintf(st->sm_arch, sizeof(st->sm_arch), "%s", sm_arch);

    /* Non-fatal: cuBLAS fast path is optional */
    (void)rt_cublas_init(st);
    /* CR9-W1: load the CAST kernels now; a CUDA Graph capture cannot load a module later. */
    (void)rt_cuda_cast_ensure(st);
    return RT_CUDA_INIT_OK;
}

/* Backwards-compatible boolean wrapper for in-process callers expecting true on success. */
static inline bool rt_cuda_init(RtState *st, bool require_cuda, int device_id,
                                char *errbuf, size_t errsz) {
    return rt_cuda_init_ex(st, require_cuda, device_id, errbuf, errsz) == RT_CUDA_INIT_OK;
}

static void rt_cuda_paged_attn_teardown(RtState *st); /* rt_cuda_paged_attn.h */
static void rt_cuda_colred_teardown(RtState *st); /* rt_cuda_colred.h (CR5-W1) */

static void rt_cgraph_shutdown_all(RtState *st); /* rt_cuda_graph.h */
static void rt_cgraph_shutdown_all_prepare(RtState *st); /* rt_cuda_graph.h */
static void rt_tbe_fast_unbind(const RtState *st); /* rt_cuda_tbe_fast.h */
static void rt_hstu_fast_unbind(const RtState *st); /* rt_cuda_hstu_fast.h (CR6-W2) */
static void rt_topk_fast_unbind(const RtState *st); /* rt_cuda_topk_fast.h (CR7-W2) */
static void rt_cuda_cast_unbind(RtState *st); /* rt_cuda_cast.h (CR9-W1) */

static void rt_nccl_p2p_on_cuda_dlclose(void *dl_handle); /* rt_nccl_p2p.h */
static void rt_cu_aux_force_join(RtState *st); /* rt_cuda_graph.h */
#if defined(__linux__)
/* CUDA 12/13 libcublasLt.so / libcublas.so register lazy C++/driver teardown hooks on first
 * matmul that run during cuDevicePrimaryCtxRelease() and exit(). Pin already-loaded physical
 * CUDA/cuBLAS DSOs with RTLD_NOLOAD | RTLD_NODELETE so dlclose() cannot unmap them before
 * those hooks execute (eliminating SIGSEGV 139 / compute-sanitizer exit errors in both daemon
 * and shared-library builds without preventing libalien_ml_rt.so itself from unloading). */
static void rt_pin_cuda_dso_nodelete(void *sym) {
    if (!sym) return;
    Dl_info dli;
    memset(&dli, 0, sizeof(dli));
    if (dladdr(sym, &dli) && dli.dli_fname && dli.dli_fname[0]) {
        void *h = dlopen(dli.dli_fname, RTLD_LAZY | RTLD_NOLOAD | RTLD_NODELETE);
        if (h) dlclose(h);
    }
}
static void rt_pin_cublas_libs_nodelete(const RtState *st) {
    if (!st || st->cu.is_mock) return;
    if (st->cublas.dl_handle && st->cublas.cublasDestroy_v2)
        rt_pin_cuda_dso_nodelete((void *)(uintptr_t)st->cublas.cublasDestroy_v2);
    if (st->cublaslt) {
        static const char *const k_lt[] = {
            "libcublasLt.so.13", "libcublasLt.so.12", "libcublasLt.so"
        };
        for (int i = 0; i < 3; ++i) {
            void *h = dlopen(k_lt[i], RTLD_LAZY | RTLD_NOLOAD | RTLD_NODELETE);
            if (h) { dlclose(h); break; }
        }
    }
    if (st->cu.dl_handle && st->cu.cuCtxSetCurrent && (st->cublaslt || st->cublas.dl_handle))
        rt_pin_cuda_dso_nodelete((void *)(uintptr_t)st->cu.cuCtxSetCurrent);
}
#else
static void rt_pin_cublas_libs_nodelete(const RtState *st) { (void)st; }
#endif

static void rt_kernel_ht_rehash(RtState *st);
static void rt_kernel_free_rebuild(RtState *st);

/* Unloads a CUmodule unless CUDA Graph capture exit is unconfirmed (is_capturing || capture_stuck);
 * when blocked, quarantines the handle in the process-lifetime deferred owner so cuModuleUnload
 * never implicitly synchronizes behind a stuck capture while keeping mock allocations rooted. */
static inline void rt_cuda_unload_mod_safe(RtState *st, CUmodule *pmod) {
    if (!pmod || !*pmod) return;
    CUmodule mod = *pmod;
    *pmod = NULL;
    if (st && st->cu.loaded && !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuModuleUnload) {
        (void)st->cu.cuModuleUnload(mod);
    } else if (st && (st->cu.is_capturing || st->cu.capture_stuck)) {
        (void)rt_cublas_defer_stuck_handle((void *)mod);
    }
}

/* Destroys a CUevent unless CUDA Graph capture exit is unconfirmed (is_capturing || capture_stuck);
 * when blocked, defers ownership so teardown never calls cuEventDestroy_v2 behind a stuck capture
 * while keeping mock allocations rooted. */
static inline void rt_cuda_destroy_event_safe(RtState *st, CUevent *pev) {
    if (!pev || !*pev) return;
    CUevent ev = *pev;
    *pev = NULL;
    if (st && st->cu.loaded && !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuEventDestroy_v2) {
        (void)st->cu.cuEventDestroy_v2(ev);
    } else if (st && (st->cu.is_capturing || st->cu.capture_stuck)) {
        (void)rt_cublas_defer_stuck_handle((void *)ev);
    }
}

/* Destroys a CUstream unless CUDA Graph capture exit is unconfirmed (is_capturing || capture_stuck);
 * when blocked, defers ownership so teardown never destroys a still-capturing stream while keeping
 * mock allocations rooted. */
static inline void rt_cuda_destroy_stream_safe(RtState *st, CUstream *pstream) {
    if (!pstream || !*pstream) return;
    CUstream s = *pstream;
    *pstream = NULL;
    if (st && st->cu.loaded && !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuStreamDestroy_v2) {
        (void)st->cu.cuStreamDestroy_v2(s);
    } else if (st && (st->cu.is_capturing || st->cu.capture_stuck)) {
        (void)rt_cublas_defer_stuck_handle((void *)s);
    }
}

static void rt_cuda_shutdown(RtState *st) {
    if (!st) return;
    if (!st->cu.loaded && !st->cu.dl_handle) return;

    if (st->cu.loaded) {
        rt_pin_cublas_libs_nodelete(st);
        rt_cgraph_shutdown_all_prepare(st);
        if (!st->cu.is_capturing && !st->cu.capture_stuck) {
            rt_cu_aux_force_join(st);
            if (!st->poisoned && st->cu.aux_stream && st->cu.cuStreamSynchronize) (void)st->cu.cuStreamSynchronize(st->cu.aux_stream);
            if (!st->poisoned && st->cu.stream) (void)rt_cuda_sync(st);
        }
        /* 1. Destroy every CUDA Graph (and release its pinned/deferred blocks) BEFORE unloading
         *    any PTX module, cuBLAS/cuBLASLt state or side stream that its nodes reference. */
        rt_cgraph_shutdown_all(st);
        /* 2. Side streams (S11 streams_state): drain, restore the default stream. */
        rt_cuda_streams_shutdown(st);
        if (!st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.stream) (void)rt_cuda_sync(st);
        /* 3. Libraries: release engine cuBLASLt caches BEFORE tearing down cuBLAS/cuBLASLt. */
        if (st->cu.w8a8_teardown) st->cu.w8a8_teardown(st);
        if (st->cu.qm_teardown) st->cu.qm_teardown(st);
        if (st->cu.fp8_lt_teardown) st->cu.fp8_lt_teardown(st);
        if (st->fp4_lt_teardown) st->fp4_lt_teardown(st);
        if (st->flash_b128_teardown) st->flash_b128_teardown(st);
        rt_cublas_shutdown(st);
        rt_cublaslt_shutdown(st);
        /* 4. Built-in PTX modules and engine state. */
        rt_cuda_cast_unbind(st); /* CR9-W1 */
        rt_cuda_unload_mod_safe(st, &st->cu.half_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.vec_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.recsys_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.plan_ops_mod);
        if (st->cu.fp8_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.fp8_mod);
            st->cu.fn_fp8_qgemm = st->cu.fn_fp8_lt_pack = NULL;
        }
        rt_tbe_fast_unbind(st); /* CR5-W3: drop the session's fast TBE functions before their module */
        rt_hstu_fast_unbind(st); /* CR6-W2: same for the fast HSTU functions */
        rt_topk_fast_unbind(st); /* CR7-W2: same for the fast 2-pass TOPK functions */
        rt_cuda_unload_mod_safe(st, &st->cu.hsoc_rms_mod);
        st->cu.hsoc_rms_d8192 = NULL;
        st->cu.hsoc_rms_gen = NULL;
        st->cu.hsoc_rms_state = 0;
        rt_cuda_unload_mod_safe(st, &st->cu.plan_recsys_mod);
        st->cu.fn_pr_topk = NULL;
        st->cu.fn_pr_bcopy = NULL;
        st->cu.bcopy_probe_state = 0;
        rt_cuda_unload_mod_safe(st, &st->cu.recsys_v2_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.xform_mod);
        memset(st->cu.xform_hot_fn, 0, sizeof(st->cu.xform_hot_fn));
        if (st->cu.xform_det_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.xform_det_mod);
            st->cu.xform_det_fn = NULL;
        }
        if (st->cu.flash.det_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.flash.det_mod);
            memset(st->cu.flash.det_fn, 0, sizeof(st->cu.flash.det_fn));
        }
        rt_cuda_unload_mod_safe(st, &st->cu.flash.mod);
        if (st->cu.flash.bwd_v2_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.flash.bwd_v2_mod);
            st->cu.flash.bwd_v2_fn[0] = NULL;
            st->cu.flash.bwd_v2_fn[1] = NULL;
        }
        if (st->cu.sm90a_wgmma && st->cu.sm90a_wgmma_free) {
            st->cu.sm90a_wgmma_free(st, st->cu.sm90a_wgmma);
        }
        st->cu.sm90a_wgmma = NULL;
        st->cu.sm90a_wgmma_free = NULL;
        st->cu.sm90a_tried = false;
        /* Split-K GQA decode scratch + module (rt_cuda_flash_attn.h). */
        bool dev_free_ok = !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuMemFree_v2 != NULL;
        if (dev_free_ok) {
            if (st->cu.splitk.scratch_O) st->cu.cuMemFree_v2(st->cu.splitk.scratch_O);
            if (st->cu.splitk.scratch_M) st->cu.cuMemFree_v2(st->cu.splitk.scratch_M);
            if (st->cu.splitk.scratch_S) st->cu.cuMemFree_v2(st->cu.splitk.scratch_S);
        }
        rt_cuda_unload_mod_safe(st, &st->cu.splitk.mod);
        rt_cuda_unload_mod_safe(st, &st->cu.splitk.gqa8_mod);
        memset(&st->cu.splitk, 0, sizeof(st->cu.splitk));
        rt_cuda_unload_mod_safe(st, &st->cu.optim_mod);
        if (st->cu.optim_ctx && st->cu.optim_ctx_free) st->cu.optim_ctx_free(st->cu.optim_ctx);
        st->cu.optim_ctx = NULL;
        rt_cuda_unload_mod_safe(st, &st->cu.quant_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.w4t_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.w4t_v2_mod);
        if (st->cu.dma_rmsnorm_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.dma_rmsnorm_mod);
            st->cu.dma_rmsnorm_fn = NULL;
        }
        st->cu.dma_rmsnorm_failed = false;
        if (st->cu.dist_bf16_cast_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.dist_bf16_cast_mod);
            st->cu.dist_fn_f32_to_bf16 = NULL;
            st->cu.dist_fn_bf16_to_f32 = NULL;
        }
        rt_cuda_unload_mod_safe(st, &st->cu.q3_mod);
        st->cu.q3_wide_ok = false;
        rt_cuda_unload_mod_safe(st, &st->cu.q3_bf16_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.l3am_mod);
        st->cu.l3am_tried = false;
        {
            CUdeviceptr awq_ptrs[4] = {
                st->cu.awq_qw_buf, st->cu.awq_qz_buf, st->cu.awq_sc_buf, st->cu.awq_xperm_buf
            };
            bool awq_cap = st->cu.is_capturing || st->cu.capture_stuck;
            for (int ai = 0; ai < 4; ++ai) {
                if (!awq_ptrs[ai]) continue;
                if (dev_free_ok && !st->poisoned) (void)st->cu.cuMemFree_v2(awq_ptrs[ai]);
                else if (awq_cap) (void)rt_cublas_defer_stuck_handle((void *)(uintptr_t)awq_ptrs[ai]);
            }
            st->cu.awq_qw_buf = st->cu.awq_qz_buf = st->cu.awq_sc_buf = st->cu.awq_xperm_buf = 0;
            st->cu.awq_qw_alloc = st->cu.awq_qz_alloc = st->cu.awq_sc_alloc = st->cu.awq_xperm_alloc = 0;
            st->cu.awq_pbuf = 0;
        }
        rt_cuda_unload_mod_safe(st, &st->cu.awq_mod);
        if (!st->cu.is_capturing && !st->cu.capture_stuck &&
            st->cu.nvfp4_aux_stream && st->cu.cuStreamSynchronize) {
            (void)st->cu.cuStreamSynchronize(st->cu.nvfp4_aux_stream);
        }
        rt_cuda_unload_mod_safe(st, &st->cu.nvfp4_mod);
        for (int ni = 0; ni < 2; ++ni) {
            rt_cuda_destroy_event_safe(st, &st->cu.nvfp4_deq_done[ni]);
            rt_cuda_destroy_event_safe(st, &st->cu.nvfp4_gemm_done[ni]);
            rt_cuda_destroy_event_safe(st, &st->cu.nvfp4_main_ready[ni]);
            st->cu.nvfp4_deq_rec[ni] = false;
            st->cu.nvfp4_gemm_rec[ni] = false;
        }
        rt_cuda_destroy_stream_safe(st, &st->cu.nvfp4_aux_stream);
        rt_cuda_unload_mod_safe(st, &st->cu.grammar_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.ann_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.vitf_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.hstup_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.dn_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.m2_mod);
        if (st->cu.vlm_flash_d80_mod) {
            rt_cuda_unload_mod_safe(st, &st->cu.vlm_flash_d80_mod);
            st->cu.vlm_flash_d80_fn = NULL;
            st->cu.vlm_flash_d80_bm128_fn = NULL;
        }
        rt_cuda_unload_mod_safe(st, &st->cu.vlm_mod);
        rt_cuda_unload_mod_safe(st, &st->cu.c1d_mod);
        if (st->cu.flux_teardown) st->cu.flux_teardown(st);
        if (st->cu.vdit_teardown) st->cu.vdit_teardown(st);
        if (st->cu.sparse24_teardown) st->cu.sparse24_teardown(st);
        if (st->cu.qs_teardown) st->cu.qs_teardown(st);
        if (st->cu.rq_teardown) st->cu.rq_teardown(st);
        if (st->cu.jagged_teardown) st->cu.jagged_teardown(st);
        if (st->cu.pretrain_teardown) st->cu.pretrain_teardown(st);
        if (st->cu.dcn_prod_teardown) st->cu.dcn_prod_teardown(st);
        if (st->cu.interact_bmm_teardown) st->cu.interact_bmm_teardown(st);
        if (st->cu.rl_teardown) st->cu.rl_teardown(st);
        rt_cuda_colred_teardown(st); /* CR5-W1 */
        rt_cuda_paged_attn_teardown(st);
        if (st->cu.sampling_teardown) st->cu.sampling_teardown(st);
        rt_cuda_destroy_event_safe(st, &st->cu.ev_start);
        rt_cuda_destroy_event_safe(st, &st->cu.ev_stop);
        rt_cuda_destroy_event_safe(st, &st->cu.cap_rejoin_ev);
        st->cu.has_batch_events = false;
        rt_cuda_destroy_event_safe(st, &st->cu.aux_ev_fork);
        rt_cuda_destroy_event_safe(st, &st->cu.aux_ev_join);
        if (st->cu.aux_stream) {
            if (!st->poisoned && !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuStreamSynchronize)
                (void)st->cu.cuStreamSynchronize(st->cu.aux_stream);
            rt_cuda_destroy_stream_safe(st, &st->cu.aux_stream);
        }
        st->cu.aux_saved_stream = NULL;
        st->cu.aux_forked = false;

        for (int i = 1; i < RT_MAX_KERNELS; ++i) {
            if (st->kernels[i].in_use && st->kernels[i].is_ptx && st->kernels[i].cu_mod) {
                rt_cuda_unload_mod_safe(st, &st->kernels[i].cu_mod);
                st->kernels[i].cu_fn = NULL;
                st->kernels[i].in_use = false;
            }
        }
        /* Rebuild kernel dedup hash table and O(1) free-ID stack to drop unloaded PTX entries cleanly (retaining any CPU entries). */
        rt_kernel_ht_rehash(st);
        rt_kernel_free_rebuild(st);
        if (!st->cu.is_capturing && !st->cu.capture_stuck) {
            (void)rt_dlpack_pool_sync(st);
        }
        rt_cuda_destroy_event_safe(st, &st->dlpack_pool_ev);
        st->dlpack_pool_ev_pending = false;
        dev_free_ok = !st->cu.is_capturing && !st->cu.capture_stuck && st->cu.cuMemFree_v2 != NULL;
        if (dev_free_ok) {
            for (int i = 0; i < st->cu_pool_len; ++i) {
                if (st->cu_pool[i].dev_ptr) {
                    st->cu.cuMemFree_v2(st->cu_pool[i].dev_ptr);
                }
            }
        }
        st->cu_pool_len = 0;
        st->cu_pool_bytes = 0;
        {
            RtDeferredWsChunk *dch = st->cu.deferred_private_ws_head;
            st->cu.deferred_private_ws_head = NULL;
            st->cu.deferred_private_ws_tail = NULL;
            while (dch) {
                RtDeferredWsChunk *next = dch->next;
                if (dev_free_ok) {
                    for (int i = 0; i < dch->count; ++i) {
                        if (dch->ptrs[i]) (void)st->cu.cuMemFree_v2(dch->ptrs[i]);
                    }
                }
                free(dch);
                dch = next;
            }
            free(st->cu.restore_quarantine_slot);
            st->cu.restore_quarantine_slot = NULL;
        }

        rt_cuda_destroy_stream_safe(st, &st->cu.stream);
        if (st->cu.ctx) {
            (void)st->cu.cuCtxSetCurrent(NULL);
            st->cu.cuDevicePrimaryCtxRelease(st->cu.dev);
            st->cu.ctx = NULL;
        }
    } else {
        rt_cublas_shutdown(st);
        st->cu.hsoc_rms_mod = NULL;
        st->cu.hsoc_rms_d8192 = NULL;
        st->cu.hsoc_rms_gen = NULL;
        st->cu.hsoc_rms_state = 0;
        if (st->cu.sm90a_wgmma && st->cu.sm90a_wgmma_free) {
            st->cu.sm90a_wgmma_free(st, st->cu.sm90a_wgmma);
        }
        st->cu.sm90a_wgmma = NULL;
        st->cu.sm90a_wgmma_free = NULL;
        st->cu.sm90a_tried = false;
        RtDeferredWsChunk *dch = st->cu.deferred_private_ws_head;
        st->cu.deferred_private_ws_head = NULL;
        st->cu.deferred_private_ws_tail = NULL;
        while (dch) {
            RtDeferredWsChunk *next = dch->next;
            free(dch);
            dch = next;
        }
        free(st->cu.restore_quarantine_slot);
        st->cu.restore_quarantine_slot = NULL;
    }

    if (st->cu.dl_handle) {
        if (st->cu.is_capturing || st->cu.capture_stuck) {
            /* Keep the CUDA driver DSO mapped while an abandoned capture holds live driver objects. */
            (void)rt_cublas_defer_stuck_handle(st->cu.dl_handle);
        } else {
            if (rt_cu_dl_ref_dec(st->cu.dl_handle) == 0) rt_nccl_p2p_on_cuda_dlclose(st->cu.dl_handle);
            dlclose(st->cu.dl_handle);
        }
        st->cu.dl_handle = NULL;
    }
    st->cu.loaded = false;
    st->is_cuda = false;
}

/* CUDA Graph capture hooks for the device pool (defined in rt_cuda_graph.h). */
static bool rt_cgraph_reserve_owned(RtState *st);
static void rt_cgraph_note_alloc(RtState *st, CUdeviceptr p);
static bool rt_cgraph_park_free(RtState *st, CUdeviceptr p, size_t alloc_bytes);
static CUresult rt_cuda_mem_alloc_cap_safe(RtState *st, CUdeviceptr *p, size_t bytes);
static bool rt_streams_drain_all(RtState *st, bool teardown); /* rt_cuda_streams.h */
static void rt_streams_release_dev(RtState *st, CUdeviceptr p); /* rt_cuda_streams.h */
static bool rt_streams_wait_comm(RtState *st, bool teardown); /* rt_cuda_streams.h */
static bool rt_streams_sync_local(RtState *st); /* rt_cuda_streams.h */
static void rt_streams_free_parked(RtState *st); /* rt_cuda_streams.h */
static bool rt_streams_has_parked(const RtState *st); /* rt_cuda_streams.h */
static bool rt_plan_join_async_all(RtState *st); /* rt_plan.h (CR11-W5) */

/* CR11-W5: records a block handed out during a plan's own CUDA Graph capture (rt_cuda_cg_patch.h
 * proves single ownership from it). A failed growth marks the log incomplete: patching then
 * treats every captured output as shared and keeps it staged. */
static void rt_cg_alloc_log_note(RtState *st, CUdeviceptr p, size_t bytes) {
    RtCgAllocLog *lg = &st->cg_alloc_log;
    if (!lg->active || lg->overflow) return;
    if (lg->n == lg->cap) {
        if (lg->cap < 0 || lg->cap >= (1 << 24)) { lg->overflow = true; return; }
        int cap = lg->cap ? lg->cap * 2 : 256;
        CUdeviceptr *np = (CUdeviceptr *)realloc(lg->ptrs, (size_t)cap * sizeof(*np));
        if (np) lg->ptrs = np;
        size_t *nb = np ? (size_t *)realloc(lg->bytes, (size_t)cap * sizeof(*nb)) : NULL;
        if (nb) lg->bytes = nb;
        if (!np || !nb) { lg->overflow = true; return; }
        lg->cap = cap;
    }
    lg->ptrs[lg->n] = p;
    lg->bytes[lg->n] = bytes;
    lg->n++;
}

/* CR11-W5: opens (or with on == false closes and frees) the capture allocation log. */
static void rt_cg_alloc_log_set(RtState *st, bool on) {
    RtCgAllocLog *lg = &st->cg_alloc_log;
    free(lg->ptrs);
    free(lg->bytes);
    memset(lg, 0, sizeof(*lg));
    lg->active = on;
}

/* CR11-W5: proves no queued work can still touch an idle pooled block before it goes back to the
 * driver: joins every unjoined PLAN_RUN ASYNC / DLPack async replay on the stream it ran on, the comm
 * streams, the selected stream (possibly an adopted caller stream the stream table does not track)
 * and the session's known streams, and only then frees the parked pool-full blocks (as
 * rt_streams_drain_all, with the selected stream joined first). False when a join failed or timed out. */
static bool rt_cu_pool_join(RtState *st) {
    if (st->poisoned || !st->cu.cuStreamSynchronize || !rt_dlpack_pool_sync(st) ||
        !rt_plan_join_async_all(st)) {
        return false;
    }
    if (!rt_streams_wait_comm(st, false)) return false;
    if (st->cu.cuStreamSynchronize(st->cu.stream) != CUDA_SUCCESS) {
        st->poisoned = true;
        return false;
    }
    if (st->cu.nvfp4_aux_stream) {
        if (st->cu.cuStreamSynchronize(st->cu.nvfp4_aux_stream) != CUDA_SUCCESS) {
            st->poisoned = true;
            return false;
        }
        st->cu.nvfp4_deq_rec[0] = false;
        st->cu.nvfp4_deq_rec[1] = false;
    }
    if (!rt_streams_sync_local(st)) return false;
    rt_streams_free_parked(st);
    return true;
}

/* rt_cu_pool_join behind the RtState hook rt_common.h's rt_cuda_retry_oom calls. */
static bool rt_cu_pool_join_hook(void *st) {
    return rt_cu_pool_join((RtState *)st);
}

static bool rt_cuda_alloc_dev(RtState *st, size_t nbytes, CUdeviceptr *out_ptr, size_t *out_alloc) {
    size_t alloc = rt_cuda_align_alloc(nbytes);
    if (!rt_cgraph_reserve_owned(st)) return false;
    if (!st->cu.is_capturing && st->dlpack_pool_ev_pending &&
        !(st->dlpack_eager_active && st->dlpack_eager_stream == st->cu.stream)) {
        if (!rt_dlpack_pool_wait_stream(st, st->cu.stream)) return false;
    }
    int64_t hit_i = ck_as_pool_find_match((const uint8_t *)st->cu_pool, (int64_t)sizeof(st->cu_pool),
                                          st->cu_pool_len, (int64_t)alloc);
    if (hit_i >= 0) {
        int i = (int)hit_i;
        CUdeviceptr p = st->cu_pool[i].dev_ptr;
        st->last_alloc_free_epoch = st->cu_pool[i].free_epoch;
        st->cu_pool[i] = st->cu_pool[st->cu_pool_len - 1];
        st->cu_pool_len--;
        st->cu_pool_bytes -= alloc;
        st->cuda_reuses++;
        rt_cgraph_note_alloc(st, p);
        rt_cg_alloc_log_note(st, p, alloc); /* CR11-W5 */
        *out_ptr = p;
        *out_alloc = alloc;
        return true;
    }
    CUdeviceptr p = 0;
    if (rt_cuda_mem_alloc_cap_safe(st, &p, alloc) != CUDA_SUCCESS) {
        /* Never drain the pool mid-capture: its blocks may back captured work. */
        /* Parked pool-full frees (rt_cuda_streams.h) are reclaimable VRAM too. */
        if ((st->cu_pool_len > 0 || rt_streams_has_parked(st)) && !st->cu.is_capturing) {
            /* A pooled block may last have been used on any stream (STREAM_SET, comm stream),
             * not just the selected one: drain all of them before cuMemFree (CR11-W5: and join any
             * pending async replay and the selected caller stream). */
            if (!rt_cu_pool_join(st)) return false;
            for (int i = 0; i < st->cu_pool_len; ++i) {
                if (st->cu_pool[i].dev_ptr) {
                    st->cu.cuMemFree_v2(st->cu_pool[i].dev_ptr);
                }
            }
            st->cu_pool_oom_flushes++; /* CR11-W5 */
            st->cu_pool_trimmed_bytes += st->cu_pool_bytes;
            st->cu_pool_evictions += (uint64_t)st->cu_pool_len;
            st->cu_pool_len = 0;
            st->cu_pool_bytes = 0;
            if (st->cu.cuMemAlloc_v2(&p, alloc) != CUDA_SUCCESS) return false;
        } else {
            return false;
        }
    }
    st->last_alloc_free_epoch = 0;
    st->cuda_allocs++;
    rt_cgraph_note_alloc(st, p);
    rt_cg_alloc_log_note(st, p, alloc); /* CR11-W5 */
    *out_ptr = p;
    *out_alloc = alloc;
    return true;
}

/* CR11-W5: true while idle cu_pool blocks may be returned to the driver: never inside a capture
 * (pool blocks may back captured work), during PLAN_RUN's pre-capture warm-up reservation, or once
 * the session is poisoned (in-flight work may still touch them; the context release reclaims). */
static bool rt_cu_pool_reclaimable(const RtState *st) {
    return st->is_cuda && st->cu.loaded && st->cu.cuMemFree_v2 && !st->cu.is_capturing && !st->poisoned &&
           st->plan_pool_limit == 0;
}

/* CR11-W5: frees idle cu_pool blocks, oldest free first, until at most target_bytes stay cached.
 * rt_cu_pool_join runs once first (a parked block may last have been used on any stream), so no
 * kernel can still read a freed block. Returns the bytes released; *ok (optional) is false when
 * the join failed (nothing was freed, the pool stays above target). */
static size_t rt_cu_pool_trim_bytes(RtState *st, size_t target_bytes, bool *ok) {
    if (ok) *ok = true;
    if (!rt_cu_pool_reclaimable(st) || st->cu_pool_bytes <= target_bytes || st->cu_pool_len == 0) return 0;
    if (!rt_cu_pool_join(st)) {
        if (ok) *ok = false;
        return 0;
    }
    int64_t evict = ck_as_pool_prepare_trim((uint8_t *)st->cu_pool, (int64_t)sizeof(st->cu_pool),
                                            (int64_t)st->cu_pool_len, (int64_t)st->cu_pool_bytes,
                                            (int64_t)target_bytes);
    size_t freed = 0;
    if (evict > 0) {
        if (evict > st->cu_pool_len) evict = st->cu_pool_len;
        for (int64_t k = 0; k < evict; ++k) {
            CudaPoolEntry e = st->cu_pool[--st->cu_pool_len];
            st->cu_pool_bytes = st->cu_pool_bytes >= e.alloc_bytes ? st->cu_pool_bytes - e.alloc_bytes : 0;
            if (e.dev_ptr) (void)st->cu.cuMemFree_v2(e.dev_ptr);
            freed += e.alloc_bytes;
            st->cu_pool_evictions++;
        }
    }
    if (st->cu_pool_len == 0) st->cu_pool_bytes = 0;
    st->cu_pool_trims++;
    st->cu_pool_trimmed_bytes += freed;
    return freed;
}

/* CR11-W5: brings idle cu_pool bytes back under the cap, with hysteresis (down to 3/4 of it) so a
 * steady stream of frees just above the cap does not drain the streams on every free. */
static void rt_cu_pool_enforce_cap(RtState *st) {
    size_t cap = st->cu_pool_cap_bytes;
    if (cap == 0 || st->cu_pool_bytes <= cap) return;
    if (st->cu_pool_cap_backoff > 0) { /* a busy comm stream: do not pay its bounded wait on every free */
        st->cu_pool_cap_backoff--;
        return;
    }
    bool ok = true;
    (void)rt_cu_pool_trim_bytes(st, cap - cap / 4u, &ok);
    if (!ok) st->cu_pool_cap_backoff = 64;
}

/* CR11-W5: strict decimal MiB count for ALIEN_ML_CU_POOL_MAX_MB / CU_POOL_CAP / CU_POOL_TRIM
 * (no sign, no suffix, at most RT_CU_POOL_MAX_MB). False on anything else. */
static bool rt_cu_pool_parse_mb(const char *s, uint64_t *out_mb) {
    if (!s || !out_mb) return false;
    return ck_as_parse_pool_mb((const uint8_t *)s, (int64_t)strlen(s), (uint8_t *)out_mb, 8) != 0;
}

/* CR11-W5 C API: sets the idle-pool cap in MiB (0 = unbounded) and trims down to it right away.
 * False when the trim's stream join failed (the cap is set, the pool may still exceed it). */
static bool rt_ctx_set_pool_cap_mb(RtState *st, uint64_t mb) {
    bool ok = true;
    if (mb > RT_CU_POOL_MAX_MB) mb = RT_CU_POOL_MAX_MB;
    st->cu_pool_cap_bytes = (size_t)(mb << 20);
    st->cu_pool_cap_backoff = 0;
    if (st->cu_pool_cap_bytes && st->cu_pool_bytes > st->cu_pool_cap_bytes)
        (void)rt_cu_pool_trim_bytes(st, st->cu_pool_cap_bytes, &ok);
    return ok;
}

/* CR11-W5 C API: frees idle pooled blocks until at most target_bytes stay cached; returns the bytes
 * freed, *ok false when the stream join failed. */
static size_t rt_ctx_trim_pool(RtState *st, size_t target_bytes, bool *ok) {
    st->cu_pool_cap_backoff = 0;
    return rt_cu_pool_trim_bytes(st, target_bytes, ok);
}

/* CR11-W5 C API: fills *out from the session's pool counters. */
static void rt_ctx_pool_stats(const RtState *st, RtCtxPoolStats *out) {
    out->pool_bytes = st->cu_pool_bytes;
    out->cap_bytes = st->cu_pool_cap_bytes;
    out->entries = (uint64_t)st->cu_pool_len;
    out->trims = st->cu_pool_trims;
    out->trimmed_bytes = st->cu_pool_trimmed_bytes;
    out->evictions = st->cu_pool_evictions;
    out->oom_flushes = st->cu_pool_oom_flushes;
}

/* CR11-W5: reads ALIEN_ML_CU_POOL_MAX_MB once per session (malformed values are ignored, unbounded). */
static void rt_cu_pool_cap_from_env(RtState *st) {
    const char *e = getenv("ALIEN_ML_CU_POOL_MAX_MB");
    uint64_t mb = 0;
    if (!e || !*e) return;
    if (!rt_cu_pool_parse_mb(e, &mb)) {
        fprintf(stderr, "[alien-ml-rt] ignoring malformed ALIEN_ML_CU_POOL_MAX_MB=%s\n", e);
        return;
    }
    st->cu_pool_cap_bytes = (size_t)(mb << 20);
}

static void rt_cuda_free_dev(RtState *st, CUdeviceptr ptr, size_t alloc_bytes) {
    if (ptr == 0 || !st || st->cu.capture_stuck) return;
    if (!st->cu.is_capturing && st->cu.nvfp4_aux_stream &&
        (st->cu.nvfp4_deq_rec[0] || st->cu.nvfp4_deq_rec[1])) {
        if (st->cu.cuStreamSynchronize &&
            st->cu.cuStreamSynchronize(st->cu.nvfp4_aux_stream) == CUDA_SUCCESS) {
            st->cu.nvfp4_deq_rec[0] = false;
            st->cu.nvfp4_deq_rec[1] = false;
        } else {
            st->poisoned = true;
        }
    }
    if (rt_cgraph_park_free(st, ptr, alloc_bytes)) return;
    /* CR11-W5: a block larger than the whole idle cap is never parked. It goes back to the driver only
     * once rt_cu_pool_join proved no async replay or adopted caller stream can still touch it; a failed
     * join frees nothing here and falls back to the regular pool-or-park path below. */
    if (st->cu_pool_cap_bytes && alloc_bytes > st->cu_pool_cap_bytes && rt_cu_pool_reclaimable(st)) {
        if (rt_cu_pool_join(st)) {
            (void)st->cu.cuMemFree_v2(ptr);
            st->cu_pool_evictions++;
            st->cu_pool_trimmed_bytes += alloc_bytes;
            return;
        }
    }
    if (st->cu_pool_len < rt_cu_pool_limit(st)) { /* CR5-W1 */
        st->cu_pool[st->cu_pool_len].alloc_bytes = alloc_bytes;
        st->cu_pool[st->cu_pool_len].dev_ptr = ptr;
        st->cu_pool[st->cu_pool_len].free_epoch = st->comp_epoch ? st->comp_epoch : 1u;
        st->cu_pool_len++;
        st->cu_pool_bytes += alloc_bytes;
        if (st->cu_pool_cap_bytes && st->cu_pool_bytes > st->cu_pool_cap_bytes) rt_cu_pool_enforce_cap(st);
    } else {
        /* The block may still be in use on any stream, not only the selected one. */
        rt_streams_release_dev(st, ptr);
    }
}

#include "rt_cuda_colred.h" /* CR5-W1: block-tiled column reduction (needs the pool above). */

static bool rt_sha256_file(const char *path, char out_hex[65]) {
    int fd = open(path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return false;
    struct stat sb;
    if (fstat(fd, &sb) != 0 || !S_ISREG(sb.st_mode)) {
        close(fd);
        return false;
    }
    RtSha256 ctx;
    rt_sha256_init(&ctx);
    uint8_t buf[8192];
    for (;;) {
        ssize_t r = read(fd, buf, sizeof(buf));
        if (r < 0) {
            if (errno == EINTR) continue;
            close(fd);
            return false;
        }
        if (r == 0) break;
        rt_sha256_update(&ctx, buf, (size_t)r);
    }
    close(fd);
    rt_sha256_hex(&ctx, out_hex);
    return true;
}

static bool rt_verify_cached_so(const char *so_path, const char *sha_path) {
    int fd = open(sha_path, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
    if (fd < 0) return false;
    struct stat sb;
    if (fstat(fd, &sb) != 0 || !S_ISREG(sb.st_mode)) {
        close(fd);
        return false;
    }
    char expected[66];
    size_t got = 0;
    while (got < 65) {
        ssize_t r = read(fd, expected + got, 65 - got);
        if (r < 0) {
            if (errno == EINTR) continue;
            close(fd);
            return false;
        }
        if (r == 0) break;
        got += (size_t)r;
    }
    close(fd);
    if (got < 64) return false;
    expected[64] = '\0';

    char actual[65];
    if (!rt_sha256_file(so_path, actual)) return false;
    return memcmp(expected, actual, 64) == 0;
}

static int rt_ptx_entry_param_count(const char *ptx, const char *name) {
    if (!ptx || !name) return -1;
    return (int)ck_as_ptx_entry_param_count((const uint8_t *)ptx, (int64_t)strlen(ptx),
                                            (const uint8_t *)name, (int64_t)strlen(name));
}

/* Raw host ISA words that decide what `gcc -march=native` may emit for a C11 kernel. */
typedef struct {
    uint32_t words[32];
    int nwords;
} RtIsaFingerprint;

/* Appends one 32-bit word to fp (bounded by the fixed word array). */
static inline void rt_isa_push(RtIsaFingerprint *fp, uint32_t w) {
    if (fp->nwords < (int)(sizeof(fp->words) / sizeof(fp->words[0]))) fp->words[fp->nwords++] = w;
}

/* Fingerprints the host from raw CPUID feature leaves plus the OS-enabled XSAVE state (XCR0),
 * the same inputs gcc's -march=native detection reads: vendor and max leaf, leaf 1 signature,
 * ECX and EDX (EBX is skipped: it carries the per-core APIC id), leaf 7 subleaves 0 and 1, leaf
 * 0xD subleaf 1, leaf 0x24 (AVX10), and extended leaves 0x80000001 and 0x80000008. Two hosts
 * share compiled kernels only when every word matches, so an object built with, e.g., the
 * AVX512-VBMI/VBMI2/BITALG/VPOPCNTDQ/GFNI/VAES/VPCLMULQDQ of an Ice Lake can never be dlopen'ed
 * on a Cascade Lake (and SIGILL) through a shared XDG cache directory. */
static void rt_isa_fingerprint(RtIsaFingerprint *fp) {
    memset(fp, 0, sizeof(*fp));
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    unsigned int a = 0, b = 0, c = 0, d = 0;
    unsigned int max_leaf = __get_cpuid_max(0, NULL);
    rt_isa_push(fp, 0x86u);
    if (max_leaf == 0) return;
    __cpuid(0, a, b, c, d);
    rt_isa_push(fp, a); rt_isa_push(fp, b); rt_isa_push(fp, c); rt_isa_push(fp, d);
    __cpuid(1, a, b, c, d);
    rt_isa_push(fp, a); rt_isa_push(fp, c); rt_isa_push(fp, d);
    if ((c & (1u << 27)) != 0) {
        uint32_t xlo = 0, xhi = 0;
        __asm__ __volatile__("xgetbv" : "=a"(xlo), "=d"(xhi) : "c"(0u));
        rt_isa_push(fp, xlo); rt_isa_push(fp, xhi);
    } else {
        rt_isa_push(fp, 0u); rt_isa_push(fp, 0u);
    }
    if (max_leaf >= 7u) {
        __cpuid_count(7, 0, a, b, c, d);
        unsigned int max_sub7 = a;
        rt_isa_push(fp, a); rt_isa_push(fp, b); rt_isa_push(fp, c); rt_isa_push(fp, d);
        if (max_sub7 >= 1u) {
            __cpuid_count(7, 1, a, b, c, d);
            rt_isa_push(fp, a); rt_isa_push(fp, b); rt_isa_push(fp, c); rt_isa_push(fp, d);
        }
    }
    if (max_leaf >= 0xDu) {
        __cpuid_count(0xD, 1, a, b, c, d);
        rt_isa_push(fp, a);
    }
    if (max_leaf >= 0x24u) {
        __cpuid_count(0x24, 0, a, b, c, d);
        rt_isa_push(fp, a); rt_isa_push(fp, b);
    }
    unsigned int max_ext = __get_cpuid_max(0x80000000u, NULL);
    rt_isa_push(fp, max_ext);
    if (max_ext >= 0x80000001u) {
        __cpuid(0x80000001u, a, b, c, d);
        rt_isa_push(fp, c); rt_isa_push(fp, d);
    }
    if (max_ext >= 0x80000008u) {
        __cpuid(0x80000008u, a, b, c, d);
        rt_isa_push(fp, b);
    }
#elif defined(__aarch64__) && defined(__linux__)
    /* Preserve Batch B's Linux AArch64 feature split, including upper HWCAP bits. */
    uint64_t hwcap = getauxval(AT_HWCAP);
    uint64_t hwcap2 = getauxval(AT_HWCAP2);
    rt_isa_push(fp, 0xa64u);
    rt_isa_push(fp, (uint32_t)hwcap);
    rt_isa_push(fp, (uint32_t)(hwcap >> 32));
    rt_isa_push(fp, (uint32_t)hwcap2);
    rt_isa_push(fp, (uint32_t)(hwcap2 >> 32));
#elif defined(__aarch64__)
    rt_isa_push(fp, 0xa64u);
#else
    rt_isa_push(fp, 0u);
#endif
}

/* Content-addressed C11 kernel cache key: sha256(compile-flag tag | host ISA words | prologue |
 * source). The tag records the -mfma choice, the ISA words keep -march=native objects
 * per-CPU-feature-set, and the shared prologue compiled ahead of every kernel is hashed too. */
static void rt_c11_cache_key(const RtIsaFingerprint *fp, bool use_fma,
                             const uint8_t *code, size_t code_len, char out_hex[65]) {
    static const char KEY_PREFIX[] = "c11-v14|-O3 -march=native -ffp-contract=off -fno-fast-math -fno-math-errno -fno-trapping-math|";
    static const char KEY_FMA[] = "c11-v14|-O3 -march=native -ffp-contract=off -fno-fast-math -fno-math-errno -fno-trapping-math -mfma|";
    RtSha256 ctx;
    rt_sha256_init(&ctx);
    if (use_fma) rt_sha256_update(&ctx, KEY_FMA, sizeof(KEY_FMA) - 1);
    else rt_sha256_update(&ctx, KEY_PREFIX, sizeof(KEY_PREFIX) - 1);
    uint8_t isa[4 + sizeof(fp->words)];
    size_t nw = (fp->nwords > 0) ? (size_t)fp->nwords : 0u;
    if (nw > sizeof(fp->words) / sizeof(fp->words[0])) nw = sizeof(fp->words) / sizeof(fp->words[0]);
    isa[0] = (uint8_t)nw; isa[1] = 'i'; isa[2] = 's'; isa[3] = 'a';
    for (size_t i = 0; i < nw; ++i) {
        uint32_t w = fp->words[i];
        isa[4 + 4 * i + 0] = (uint8_t)(w & 0xffu);
        isa[4 + 4 * i + 1] = (uint8_t)((w >> 8) & 0xffu);
        isa[4 + 4 * i + 2] = (uint8_t)((w >> 16) & 0xffu);
        isa[4 + 4 * i + 3] = (uint8_t)((w >> 24) & 0xffu);
    }
    rt_sha256_update(&ctx, isa, 4 + 4 * nw);
    rt_sha256_update(&ctx, "|", 1);
    rt_sha256_update(&ctx, ALIEN_KERNEL_PROLOGUE, sizeof(ALIEN_KERNEL_PROLOGUE) - 1);
    if (code_len > 0 && code) rt_sha256_update(&ctx, code, code_len);
    rt_sha256_hex(&ctx, out_hex);
}

static bool rt_cuda_kernel_prepare_smem(RtState *st, RtKernel *k, uint32_t smem_bytes,
                                        char *errcode, char *errbuf, size_t errsz);

static inline uint64_t rt_fnv1a_bytes(uint64_t h, const void *data, size_t len) {
    return (uint64_t)ck_as_fnv1a_bytes((int64_t)h, (const uint8_t *)(data ? data : ""), (int64_t)len);
}

static inline CkHtDesc rt_ck_ht_desc(const RtState *st, int slot) {
    return (CkHtDesc){
        (int64_t)sizeof(RtKernel), (int64_t)offsetof(RtKernel, in_use),
        (int64_t)offsetof(RtKernel, is_ptx), (int64_t)offsetof(RtKernel, name),
        (int64_t)offsetof(RtKernel, code_sha), (int64_t)offsetof(RtKernel, bx),
        (int64_t)offsetof(RtKernel, by), (int64_t)offsetof(RtKernel, bz),
        (int64_t)offsetof(RtKernel, smem_bytes), (int64_t)offsetof(RtKernel, naliases),
        (int64_t)offsetof(RtKernel, aliases), (int64_t)offsetof(RtKernel, ht_pos_plus1),
        RT_MAX_KERNELS, RT_KERNEL_HASH_SIZE, RT_KERNEL_HASH_MASK, slot, st->kernel_ht_used, 0, 0, 0
    };
}

static void rt_kernel_ht_rehash(RtState *st) {
    CkHtDesc d = rt_ck_ht_desc(st, 0);
    st->kernel_ht_used = (int)ck_as_kernel_ht_rehash(
        (uint8_t *)st->kernel_ht, (int64_t)sizeof(st->kernel_ht),
        (uint8_t *)st->kernels, (int64_t)sizeof(st->kernels), (const uint8_t *)&d, (int64_t)sizeof(d));
}

static void rt_kernel_free_rebuild(RtState *st) {
    CkHtDesc d = rt_ck_ht_desc(st, 0);
    (void)ck_as_kernel_free_rebuild(
        (const uint8_t *)st->kernels, (int64_t)sizeof(st->kernels),
        (uint8_t *)st->kernel_free_stack, (int64_t)sizeof(st->kernel_free_stack),
        (uint8_t *)&d, (int64_t)sizeof(d));
    st->kernel_count = (int)d.out_count;
    st->kernel_bump = (int)d.out_bump;
    st->kernel_free_top = (int)d.out_free_top;
}

static inline uint64_t rt_kernel_identity_hash(bool is_ptx, const char *name,
                                               uint32_t bx, uint32_t by, uint32_t bz, uint32_t smem_bytes,
                                               int naliases, const RtAlias *aliases, const char code_sha[65]) {
    CkHtLookup lk;
    memset(&lk, 0, sizeof(lk));
    lk.is_ptx = is_ptx ? 1 : 0;
    lk.bx = bx; lk.by = by; lk.bz = bz; lk.smem_bytes = smem_bytes; lk.naliases = naliases;
    size_t nl = name ? strlen(name) : 0u;
    if (nl >= sizeof(lk.name)) nl = sizeof(lk.name) - 1u;
    lk.name_len = (int64_t)nl;
    if (nl > 0u) memcpy(lk.name, name, nl);
    if (code_sha) memcpy(lk.code_sha, code_sha, 64u);
    if (naliases > 0 && aliases) memcpy(lk.aliases, aliases, (size_t)naliases * sizeof(RtAlias));
    return (uint64_t)ck_as_kernel_id_hash((const uint8_t *)&lk, (int64_t)sizeof(lk));
}

static int rt_kernel_ht_find(RtState *st, uint64_t hash, bool is_ptx, const char *name,
                             uint32_t bx, uint32_t by, uint32_t bz, uint32_t smem_bytes,
                             int naliases, const RtAlias *aliases, const char code_sha[65]) {
    (void)hash;
    CkHtLookup lk;
    memset(&lk, 0, sizeof(lk));
    lk.desc = rt_ck_ht_desc(st, 0);
    lk.is_ptx = is_ptx ? 1 : 0;
    lk.bx = bx; lk.by = by; lk.bz = bz; lk.smem_bytes = smem_bytes; lk.naliases = naliases;
    size_t nl = strlen(name);
    if (nl >= sizeof(lk.name)) return 0;
    lk.name_len = (int64_t)nl;
    memcpy(lk.name, name, nl + 1u);
    memcpy(lk.code_sha, code_sha, 64u);
    if (naliases > 0 && aliases) memcpy(lk.aliases, aliases, (size_t)naliases * sizeof(RtAlias));
    return (int)ck_as_kernel_ht_find((const uint8_t *)st->kernel_ht, (int64_t)sizeof(st->kernel_ht),
                                     (const uint8_t *)st->kernels, (int64_t)sizeof(st->kernels),
                                     (const uint8_t *)&lk, (int64_t)sizeof(lk));
}

static void rt_kernel_ht_insert(RtState *st, int slot) {
    CkHtDesc d = rt_ck_ht_desc(st, slot);
    st->kernel_ht_used = (int)ck_as_kernel_ht_insert(
        (uint8_t *)st->kernel_ht, (int64_t)sizeof(st->kernel_ht),
        (uint8_t *)st->kernels, (int64_t)sizeof(st->kernels), (const uint8_t *)&d, (int64_t)sizeof(d));
}

static void rt_kernel_ht_remove(RtState *st, int slot) {
    CkHtDesc d = rt_ck_ht_desc(st, slot);
    (void)ck_as_kernel_ht_remove(
        (uint8_t *)st->kernel_ht, (int64_t)sizeof(st->kernel_ht),
        (uint8_t *)st->kernels, (int64_t)sizeof(st->kernels), (const uint8_t *)&d, (int64_t)sizeof(d));
}

/* Frees one kernel slot in O(1), releasing its CUDA module or dlopen handle, tombstoning
 * its dedup entry, and pushing its slot ID onto the O(1) LIFO free-ID stack. */
static inline bool rt_kernel_free_slot(RtState *st, int slot) {
    if (!st || slot <= 0 || slot >= RT_MAX_KERNELS || !st->kernels[slot].in_use) return false;
    RtKernel *k = &st->kernels[slot];
    rt_kernel_ht_remove(st, slot);
    if (k->is_ptx && k->cu_mod) {
        rt_cuda_unload_mod_safe(st, &k->cu_mod);
    } else if (!k->is_ptx && k->dl_handle) {
        dlclose(k->dl_handle);
    }
    memset(k, 0, sizeof(*k));
    if (st->kernel_count > 0) st->kernel_count--;
    if (st->kernel_free_top < RT_MAX_KERNELS) {
        st->kernel_free_stack[st->kernel_free_top++] = (uint16_t)slot;
    }
    return true;
}

#define CK_ERR(c, ...) rt_op_errf(errcode, errbuf, errsz, (c), __VA_ARGS__)
#define CK_FAIL(c, ...) (rt_op_errf(errcode, errbuf, errsz, (c), __VA_ARGS__), -1)

static int rt_kernel_load(RtState *st, bool is_ptx, const char *name,
                          uint32_t bx, uint32_t by, uint32_t bz, uint32_t smem_bytes,
                          uint32_t dyn_smem_bytes,
                          int naliases, const RtAlias *aliases,
                          const uint8_t *code, size_t code_len,
                          char *errcode, char *errbuf, size_t errsz) {
    if (!name || !name[0] || strlen(name) >= sizeof(st->kernels[0].name) ||
        bx == 0 || by == 0 || bz == 0 ||
        naliases < 0 || naliases > RT_MAX_ALIASES) {
        return CK_FAIL("ERR_INVALID", "invalid kernel_load args");
    }
    if (!is_ptx && dyn_smem_bytes > 0u) {
        return CK_FAIL("ERR_UNSUPPORTED", "DYN_SMEM opt-in requires a PTX kernel");
    }
    if (is_ptx && st->cu.is_capturing) {
        return CK_FAIL("ERR_CAPTURE", "cannot load PTX during capture");
    }

    RtSha256 code_ctx;
    rt_sha256_init(&code_ctx);
    if (code_len > 0 && code) {
        rt_sha256_update(&code_ctx, code, code_len);
    }
    char code_sha[65];
    rt_sha256_hex(&code_ctx, code_sha);

    /* O(1) amortized dedup lookup via per-session open-addressed hash table */
    int hit = rt_kernel_ht_find(st, 0ULL, is_ptx, name, bx, by, bz, smem_bytes, naliases, aliases, code_sha);
    if (hit > 0) {
        if (is_ptx && dyn_smem_bytes > 0u) {
            if (!rt_cuda_kernel_prepare_smem(st, &st->kernels[hit], dyn_smem_bytes, errcode, errbuf, errsz)) {
                return -1;
            }
        }
        return hit;
    }

    /* Strict O(1) slot allocation via live-count cap + LIFO free-ID stack + high-water bump.
     * Slot state is committed only after compilation/module load succeeds, so failed loads
     * never leak slot IDs. */
    if (st->kernel_count >= RT_MAX_KERNELS - 1) {
        return CK_FAIL("ERR_LIMIT", "kernel table full");
    }
    bool from_stack = (st->kernel_free_top > 0);
    int slot = from_stack ? (int)st->kernel_free_stack[st->kernel_free_top - 1]
                          : (st->kernel_bump + 1);
    if (slot <= 0 || slot >= RT_MAX_KERNELS || st->kernels[slot].in_use) {
        /* Defensive self-heal if caller mutated st->kernels[] directly; never happens in normal flow. */
        rt_kernel_free_rebuild(st);
        if (st->kernel_count >= RT_MAX_KERNELS - 1) {
            return CK_FAIL("ERR_LIMIT", "kernel table full");
        }
        from_stack = (st->kernel_free_top > 0);
        slot = from_stack ? (int)st->kernel_free_stack[st->kernel_free_top - 1]
                          : (st->kernel_bump + 1);
    }

    RtKernel *k = &st->kernels[slot];
    memset(k, 0, sizeof(*k));

    if (is_ptx) {
        if (!st->is_cuda || !st->cu.loaded) {
            return CK_FAIL("ERR_NO_CUDA", "PTX kernel requires CUDA");
        }
        char *ptx_cstr = (char *)malloc(code_len + 1);
        if (!ptx_cstr) {
            return CK_FAIL("ERR_OOM", "OOM copying PTX");
        }
        if (code_len > 0) memcpy(ptx_cstr, code, code_len);
        ptx_cstr[code_len] = '\0';
        int ptx_nparams = rt_ptx_entry_param_count(ptx_cstr, name);
        if (ptx_nparams < 0) {
            /* Fail closed: without a parameter count every launch would go unchecked
             * and cuLaunchKernel could read past the supplied argument array. */
            free(ptx_cstr);
            if (errcode) strcpy(errcode, "ERR_COMPILE");
            if (errbuf && errsz > 0)
                snprintf(errbuf, errsz, "PTX has no parseable .entry %.128s parameter list", name);
            return -1;
        }

        CUmodule mod = NULL;
        CUresult r = st->cu.cuModuleLoadDataEx(&mod, ptx_cstr, 0, NULL, NULL);
        free(ptx_cstr);
        if (r != CUDA_SUCCESS) {
            return CK_FAIL("ERR_COMPILE", "cuModuleLoadDataEx failed: %d", r);
        }

        CUfunction fn = NULL;
        r = st->cu.cuModuleGetFunction(&fn, mod, name);
        if (r != CUDA_SUCCESS) {
            st->cu.cuModuleUnload(mod);
            return CK_FAIL("ERR_COMPILE", "cuModuleGetFunction(%s) failed: %d", name, r);
        }

        k->cu_mod = mod;
        k->cu_fn = fn;
        k->ptx_nparams = ptx_nparams;
        k->cpu_nargs = -1;
        k->static_smem_bytes = 0u;
        k->static_smem_known = false;
        k->configured_max_dyn_smem = 0u;
        if (st->cu.cuFuncGetAttribute) {
            int st_smem = 0;
            if (st->cu.cuFuncGetAttribute(&st_smem, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, fn) == CUDA_SUCCESS &&
                st_smem >= 0) {
                k->static_smem_bytes = (uint32_t)st_smem;
                k->static_smem_known = true;
            }
        }
        /* Kernels with >= RT_CU_CARVEOUT_MIN_SMEM_BYTES (48,640 B, e.g. 2-CTA/SM Tensor Core
         * FlashAttention/Conv3x3) need the 100% SMEM carveout hint so SM80+ allocates >= 100 KiB
         * SMEM per SM instead of capping occupancy at 1 CTA/SM; smaller kernels keep the default split. */
#define RT_CU_CARVEOUT_MIN_SMEM_BYTES 48640u
        if (k->static_smem_known && k->static_smem_bytes >= RT_CU_CARVEOUT_MIN_SMEM_BYTES &&
            st->cu.cuFuncSetAttribute) {
            (void)st->cu.cuFuncSetAttribute(fn, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100);
        }
        /* Validate combined static+dynamic SMEM against opt-in ceiling and pre-configure dynamic opt-in
         * at PTX load time (before CUDA Graph capture) only when caller explicitly requests dyn_smem_bytes > 0.
         * Legacy smem_bytes remains a static GIR hint with zero dynamic opt-in. */
        k->is_ptx = true;
        if (dyn_smem_bytes > 0u) {
            if (!rt_cuda_kernel_prepare_smem(st, k, dyn_smem_bytes, errcode, errbuf, errsz)) {
                st->cu.cuModuleUnload(mod);
                k->cu_mod = NULL;
                k->cu_fn = NULL;
                k->is_ptx = false;
                return -1;
            }
        }
        /* CR5-W1: only a byte-exact generated axis sum reroutes to the tiled kernel, which is
         * loaded now (never mid-capture). A user kernel sharing the name runs as loaded. */
        k->colred = rt_colred_kernel_tag(code, code_len, name, ptx_nparams, bx, by, bz, naliases);
        if (k->colred && !rt_cuda_ensure_colred_mod(st)) k->colred = RT_COLRED_NONE;
    } else {
        if (code_len > 0 && code && ck_as_c11_forbidden(code, (int64_t)code_len) != 0) {
            return CK_FAIL("ERR_COMPILE", "forbidden token in C11 kernel source");
        }

        /* FMA is only for explicit fma/fmaf calls. Never contract ordinary
         * multiply/add expressions. Keep the two ISA classes in separate cache entries,
         * and key every entry on the host ISA fingerprint (see rt_isa_fingerprint). */
        bool use_fma = false;
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        use_fma = __builtin_cpu_supports("avx") && __builtin_cpu_supports("fma");
#endif
        RtIsaFingerprint isa_fp;
        rt_isa_fingerprint(&isa_fp);
        char hex[65];
        rt_c11_cache_key(&isa_fp, use_fma, code, code_len, hex);

        char final_so[PATH_MAX];
        char final_sha[PATH_MAX];
        char lock_path[PATH_MAX];
        int n1 = snprintf(final_so, sizeof(final_so), "%s/k_%s.so", st->cache_dir, hex);
        int n2 = snprintf(final_sha, sizeof(final_sha), "%s/k_%s.sha", st->cache_dir, hex);
        int n3 = snprintf(lock_path, sizeof(lock_path), "%s/.compile.lock", st->cache_dir);
        if (n1 < 0 || (size_t)n1 >= sizeof(final_so) ||
            n2 < 0 || (size_t)n2 >= sizeof(final_sha) ||
            n3 < 0 || (size_t)n3 >= sizeof(lock_path)) {
            return CK_FAIL("ERR_COMPILE", "cache path too long");
        }

        int lock_fd = open(lock_path, O_CREAT | O_RDWR | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, 0600);
        struct stat lsb;
        int lock_rc = -1;
        if (lock_fd >= 0 && fstat(lock_fd, &lsb) == 0 && S_ISREG(lsb.st_mode)) {
            do {
                lock_rc = flock(lock_fd, LOCK_EX);
            } while (lock_rc < 0 && errno == EINTR);
        }
        if (lock_fd < 0 || lock_rc != 0) {
            if (lock_fd >= 0) close(lock_fd);
            return CK_FAIL("ERR_COMPILE", "failed to lock kernel cache");
        }

        if (!rt_verify_cached_so(final_so, final_sha)) {
            int seq = ++st->next_kernel_id;
            pid_t pid = getpid();
            char tmp_c[PATH_MAX + 64], tmp_so[PATH_MAX + 64], tmp_sha[PATH_MAX + 64];
            int tc_n = snprintf(tmp_c, sizeof(tmp_c), "%s/.tmp_%ld_%d.c", st->cache_dir, (long)pid, seq);
            int ts_n = snprintf(tmp_so, sizeof(tmp_so), "%s/.tmp_%ld_%d.so", st->cache_dir, (long)pid, seq);
            int th_n = snprintf(tmp_sha, sizeof(tmp_sha), "%s/.tmp_%ld_%d.sha", st->cache_dir, (long)pid, seq);
            if (tc_n < 0 || (size_t)tc_n >= sizeof(tmp_c) ||
                ts_n < 0 || (size_t)ts_n >= sizeof(tmp_so) ||
                th_n < 0 || (size_t)th_n >= sizeof(tmp_sha)) {
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "temp cache path too long");
            }

            int fd = open(tmp_c, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
            if (fd < 0) {
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "open(%.128s) failed: %.64s", tmp_c, strerror(errno));
            }
            bool w_ok = rt_write_file_all(fd, ALIEN_KERNEL_PROLOGUE, sizeof(ALIEN_KERNEL_PROLOGUE) - 1) &&
                        (code_len == 0 || rt_write_file_all(fd, code, code_len));
            close(fd);
            if (!w_ok) {
                unlink(tmp_c);
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "write temp kernel C failed");
            }

            pid_t child = fork();
            if (child < 0) {
                unlink(tmp_c);
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "fork failed: %s", strerror(errno));
            }
            if (child == 0) {
                char *const argv_gcc[] = {
                    "gcc", "-std=c11", "-O3", "-march=native",
#if defined(__x86_64__)
                    "-mprefer-vector-width=512",
#endif
                    "-ffp-contract=off", "-fno-fast-math", "-fno-math-errno", "-fno-trapping-math",
                    "-fPIC", "-shared", "-Wall", "-Wextra", "-o", tmp_so, tmp_c, "-lm",
                    use_fma ? "-mfma" : NULL, NULL
                };
                execvp("gcc", argv_gcc);
                char *const argv_cc[] = {
                    "cc", "-std=c11", "-O3", "-march=native",
                    "-ffp-contract=off", "-fno-fast-math", "-fno-math-errno", "-fno-trapping-math",
                    "-fPIC", "-shared", "-Wall", "-Wextra", "-o", tmp_so, tmp_c, "-lm",
                    use_fma ? "-mfma" : NULL, NULL
                };
                execvp("cc", argv_cc);
                _exit(127);
            }

            int status = 0;
            while (waitpid(child, &status, 0) < 0) {
                if (errno != EINTR) break;
            }
            unlink(tmp_c);

            if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
                unlink(tmp_so);
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "C11 kernel compile failed (status=%d)", status);
            }

            char so_hex[65];
            if (!rt_sha256_file(tmp_so, so_hex)) {
                unlink(tmp_so);
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "sha256 of compiled .so failed");
            }

            int sfd = open(tmp_sha, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
            if (sfd < 0) {
                unlink(tmp_so);
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "open(%.128s) failed", tmp_sha);
            }
            bool sw_ok = rt_write_file_all(sfd, so_hex, 64) && rt_write_file_all(sfd, "\n", 1);
            close(sfd);
            if (!sw_ok || rename(tmp_so, final_so) != 0 || rename(tmp_sha, final_sha) != 0) {
                unlink(tmp_so);
                unlink(tmp_sha);
                close(lock_fd);
                return CK_FAIL("ERR_COMPILE", "failed to commit compiled kernel to cache");
            }
        }

        void *h = dlopen(final_so, RTLD_NOW | RTLD_LOCAL);
        close(lock_fd);
        if (!h) {
            if (errcode) strcpy(errcode, "ERR_COMPILE");
            if (errbuf && errsz > 0) {
                const char *dlerr = dlerror();
                snprintf(errbuf, errsz, "dlopen(%.110s) failed: %.110s",
                         final_so, dlerr ? dlerr : "unknown");
            }
            return -1;
        }
        AlienKernelFn fn = NULL;
        void *sym = dlsym(h, "alien_kernel_block");
        if (!sym) {
            dlclose(h);
            return CK_FAIL("ERR_COMPILE", "dlsym(alien_kernel_block) failed");
        }
        memcpy(&fn, &sym, sizeof(fn));
        k->dl_handle = h;
        k->cpu_fn = fn;
        k->cpu_nargs = -1;
        k->ptx_nparams = -1;
        void *nsym = dlsym(h, "alien_kernel_nparams");
        if (nsym) {
            int32_t np = 0;
            memcpy(&np, nsym, sizeof(np));
            if (np >= 0 && np <= RT_MAX_KERNEL_ARGS) k->cpu_nargs = np;
        }
        k->cpu_grid_fn = NULL;
        void *gsym = dlsym(h, "alien_kernel_grid");
        if (gsym) {
            AlienKernelGridFn gfn = NULL;
            memcpy(&gfn, &gsym, sizeof(gfn));
            k->cpu_grid_fn = gfn;
        }
    }

    k->in_use = true;
    k->id = slot;
    k->is_ptx = is_ptx;
    if (from_stack) {
        st->kernel_free_top--;
    } else {
        st->kernel_bump = slot;
    }
    st->kernel_count++;
    snprintf(k->name, sizeof(k->name), "%s", name);
    memcpy(k->code_sha, code_sha, sizeof(k->code_sha));
    k->bx = bx;
    k->by = by;
    k->bz = bz;
    k->smem_bytes = smem_bytes;
    k->naliases = naliases;
    if (naliases > 0 && aliases) {
        memcpy(k->aliases, aliases, (size_t)naliases * sizeof(RtAlias));
    }
    rt_kernel_ht_insert(st, slot);
    return slot;
}

typedef struct {
    AlienKernelFn fn;
    AlienKernelGridFn grid_fn;
    uint32_t gx, gy, gz;
    uint64_t gxy;
    uint64_t total;
    const AlienArg *args;
    int32_t nargs;
    _Atomic uint32_t *err_flag;
} RtCpuLaunchPoolCtx;

static void rt_cpu_launch_pool_task(void *ctx, int tid, int nthreads) {
    RtCpuLaunchPoolCtx *c = (RtCpuLaunchPoolCtx *)ctx;
    uint64_t rng[2] = {0, 0};
    (void)ck_as_cpu_pool_range((int64_t)c->total, (int64_t)tid, (int64_t)nthreads, (uint8_t *)rng, 16);
    uint64_t start = rng[0], end = rng[1];
    if (c->gy == 1u && c->gz == 1u && c->grid_fn) {
        if (start < end) {
            c->grid_fn((uint32_t)start, (uint32_t)end, c->gx, 1u, 1u, c->args, c->nargs, c->err_flag);
        }
        return;
    }
    uint64_t gxy = c->gxy;
    uint32_t gx = c->gx, gy = c->gy, gz = c->gz;
    for (uint64_t idx = start; idx < end; ++idx) {
        uint32_t bz_i = (uint32_t)(idx / gxy);
        uint64_t r = idx % gxy;
        uint32_t by_i = (uint32_t)(r / (uint64_t)gx);
        uint32_t bx_i = (uint32_t)(r % (uint64_t)gx);
        c->fn(bx_i, by_i, bz_i, gx, gy, gz, c->args, c->nargs, c->err_flag);
    }
}

/* Resolves handle-derived slot indices (0 = scalar or no slot) to slot pointers for
 * rt_kernel_launch; an out-of-range index maps to NULL, which the launch rejects. */
static void rt_kernel_slot_ptrs(RtState *st, int nargs, const int *slots, RtSlot **out) {
    for (int i = 0; i < nargs; ++i)
        out[i] = (slots[i] > 0 && slots[i] < RT_MAX_SLOTS) ? &st->slots[slots[i]] : NULL;
}

static inline bool rt_parse_smem_opt(const char *tok, uint32_t *out_smem) {
    if (!tok || !out_smem) return false;
    uint64_t v = 0;
    if (ck_as_parse_smem_opt((const uint8_t *)tok, (int64_t)strlen(tok), (uint8_t *)&v, 8) == 0) return false;
    *out_smem = (uint32_t)v;
    return true;
}

static bool rt_cuda_kernel_validate_smem(const RtState *st, const RtKernel *k, uint32_t smem_bytes,
                                         bool *out_needs_optin, char *errcode, char *errbuf, size_t errsz) {
    if (out_needs_optin) *out_needs_optin = false;
    CkSmemReq req = {
        smem_bytes, (k && k->is_ptx) ? 1 : 0, (st->is_cuda && st->cu.loaded) ? 1 : 0,
        (k && k->static_smem_known) ? 1 : 0, k ? k->static_smem_bytes : 0,
        st->cu.max_smem_per_block, st->cu.max_smem_per_block_optin,
        k ? k->configured_max_dyn_smem : 0, st->cu.cuFuncSetAttribute ? 1 : 0,
        st->cu.is_capturing ? 1 : 0
    };
    int64_t rc = ck_as_validate_smem((const uint8_t *)&req, (int64_t)sizeof(req));
    if (rc >= 0) {
        if (out_needs_optin) *out_needs_optin = (rc == 1);
        return true;
    }
    const char *ec = rc == -2 ? "ERR_NO_CUDA" : rc == -3 ? "ERR_CUDA" : rc == -4 ? "ERR_BAD_ARG"
                   : rc == -6 ? "ERR_CAPTURE" : "ERR_UNSUPPORTED";
    return CK_ERR(ec, "invalid dynamic smem=%u (rc=%lld)", smem_bytes, (long long)rc);
}

/* Validates dynamic shared memory against device opt-in limits and configures cuFuncSetAttribute
 * before CUDA Graph capture when total smem exceeds the 48 KiB default limit. */
static bool rt_cuda_kernel_prepare_smem(RtState *st, RtKernel *k, uint32_t smem_bytes,
                                        char *errcode, char *errbuf, size_t errsz) {
    bool needs_optin = false;
    if (!rt_cuda_kernel_validate_smem(st, k, smem_bytes, &needs_optin, errcode, errbuf, errsz)) {
        return false;
    }
    if (needs_optin) {
        CUresult r = st->cu.cuFuncSetAttribute(k->cu_fn, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                                               (int)smem_bytes);
        if (r != CUDA_SUCCESS) {
            return CK_ERR("ERR_UNSUPPORTED", "cuFuncSetAttribute(MAX_DYNAMIC_SHARED_SIZE_BYTES=%u) failed: %d",
                         smem_bytes, r);
        }
        (void)st->cu.cuFuncSetAttribute(k->cu_fn, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100);
        k->configured_max_dyn_smem = smem_bytes;
    }
    return true;
}

static bool rt_kernel_launch(RtState *st, int kid,
                             uint32_t gx, uint32_t gy, uint32_t gz,
                             uint32_t bx, uint32_t by, uint32_t bz,
                             uint32_t dyn_smem_bytes,
                             bool checked, bool sync_after, bool plan_launch, int nargs,
                             const AlienArg *args, RtSlot *const *arg_slot_ptrs,
                             uint32_t *out_err_flag, bool *submitted,
                             char *errcode, char *errbuf, size_t errsz) {
    if (out_err_flag) *out_err_flag = 0;
    if (submitted) *submitted = false;
    bool kvalid = (kid > 0 && kid < RT_MAX_KERNELS && st->kernels[kid].in_use);
    RtKernel *k = kvalid ? &st->kernels[kid] : NULL;
    CkLaunchArg largs[RT_MAX_KERNEL_ARGS];
    int64_t larg_bytes = 0;
    if (args && nargs > 0 && nargs <= RT_MAX_KERNEL_ARGS) {
        larg_bytes = (int64_t)nargs * (int64_t)sizeof(CkLaunchArg);
        for (int i = 0; i < nargs; ++i) {
            const RtSlot *sp = arg_slot_ptrs ? arg_slot_ptrs[i] : NULL;
            int64_t fl = (sp && sp->in_use ? 1 : 0) | (sp && sp->is_cuda ? 2 : 0) |
                         (sp && rt_slot_is_readonly(sp) ? 4 : 0) | (sp ? 8 : 0);
            uint64_t addr = !sp ? 0u : (sp->is_cuda ? (uint64_t)sp->dev_ptr : (uint64_t)(uintptr_t)sp->host_ptr);
            largs[i] = (CkLaunchArg){args[i].kind, fl, sp ? (int64_t)sp->nbytes : 0, (int64_t)addr, (int64_t)(uintptr_t)sp};
        }
    }
    CkLaunchPlan lp = {
        kvalid ? 1 : 0, k && k->is_ptx ? 1 : 0, (st->is_cuda && st->cu.loaded) ? 1 : 0,
        st->cu.is_capturing ? 1 : 0, checked ? 1 : 0, plan_launch ? 1 : 0,
        rt_pool_cpu_budget(&st->pool), k ? k->bx : 0, k ? k->by : 0, k ? k->bz : 0,
        gx, gy, gz, bx, by, bz, dyn_smem_bytes, nargs, k ? k->cpu_nargs : -1, k ? k->ptx_nparams : -1,
        k ? k->naliases : 0, arg_slot_ptrs ? 1 : 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
    };
    int64_t lrc = ck_as_launch_validate((uint8_t *)&lp, (int64_t)sizeof(lp), (const uint8_t *)largs, larg_bytes,
                                        k ? (const uint8_t *)k->aliases : (const uint8_t *)&lp,
                                        k ? (int64_t)sizeof(k->aliases) : 0);
    if (lrc != 0) {
        const char *ec = lrc <= 3 ? "ERR_INVALID" : lrc == 9 ? "ERR_ALIAS_VIOLATION"
                       : lrc == 10 ? "ERR_NO_CUDA" : lrc == 11 ? "ERR_CAPTURE"
                       : lrc == 12 ? "ERR_UNSUPPORTED" : "ERR_INVALID_ARG";
        return CK_ERR(ec, "kernel_launch validation failed (rc=%lld, i=%lld, j=%lld)",
                      (long long)lrc, (long long)lp.err_i, (long long)lp.err_j);
    }

    if (k->is_ptx) {
        if (dyn_smem_bytes > 0u &&
            !rt_cuda_kernel_prepare_smem(st, k, dyn_smem_bytes, errcode, errbuf, errsz)) {
            return false;
        }
        void *params[RT_MAX_KERNEL_ARGS * 2 + 1] = {0};
        CUdeviceptr dev_ptrs[RT_MAX_KERNEL_ARGS];
        int64_t lens[RT_MAX_KERNEL_ARGS];
        size_t p_idx = 0;
        for (int i = 0; i < nargs; ++i) {
            if (args[i].kind == 1 || args[i].kind == 2) {
                dev_ptrs[i] = (arg_slot_ptrs && arg_slot_ptrs[i])
                                  ? arg_slot_ptrs[i]->dev_ptr
                                  : (CUdeviceptr)(uintptr_t)args[i].ptr;
                lens[i] = args[i].len;
                params[p_idx++] = &dev_ptrs[i];
                params[p_idx++] = &lens[i];
            } else {
                params[p_idx++] = (void *)&args[i].val;
            }
        }
        CUdeviceptr err_dev = 0;
        size_t err_alloc = 0;
        /* CR5-W1: a generated axis sum whose launch is proven equivalent runs block-tiled. */
        bool colred_ok = false;
        if (dyn_smem_bytes == 0u &&
            rt_colred_kernel_hook(st, k, gx, gy, gz, checked, sync_after, nargs, args, arg_slot_ptrs,
                                  submitted, &colred_ok, errcode, errbuf, errsz))
            return colred_ok;
        if (checked) {
            if (!rt_cuda_alloc_dev(st, sizeof(uint32_t), &err_dev, &err_alloc) ||
                st->cu.cuMemsetD32Async(err_dev, 0, 1, st->cu.stream) != CUDA_SUCCESS) {
                if (err_dev) rt_cuda_free_dev(st, err_dev, err_alloc);
                if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
                if (errbuf && errsz > 0) snprintf(errbuf, errsz, "failed to alloc/zero CUDA err_flag");
                return false;
            }
            params[p_idx++] = &err_dev;
        }
        CUresult r = st->cu.cuLaunchKernel(k->cu_fn, gx, gy, gz, bx, by, bz,
                                           dyn_smem_bytes, st->cu.stream, params, NULL);
        if (r == CUDA_SUCCESS) {
            if (submitted) *submitted = true;
            st->cuda_launches++;
            if (checked || sync_after) r = rt_cuda_sync(st);
        }
        uint32_t err_val = 0;
        if (checked) {
            if (r == CUDA_SUCCESS) r = st->cu.cuMemcpyDtoH_v2(&err_val, err_dev, sizeof(uint32_t));
            rt_cuda_free_dev(st, err_dev, err_alloc);
        }
        if (r != CUDA_SUCCESS || st->poisoned) {
            if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "CUDA launch/sync failed: %d", r);
            return false;
        }
        if (out_err_flag) *out_err_flag = err_val;
        return true;
    }

    _Atomic uint32_t err_flag = 0;
    uint64_t gxy = (uint64_t)lp.gxy, total = (uint64_t)lp.total;
    if (!lp.use_pool) {
        if (gy == 1u && gz == 1u && k->cpu_grid_fn) {
            k->cpu_grid_fn(0u, gx, gx, 1u, 1u, args, (int32_t)nargs, &err_flag);
        } else if (gy == 1u && gz == 1u) {
            for (uint32_t bx_i = 0u; bx_i < gx; ++bx_i)
                k->cpu_fn(bx_i, 0u, 0u, gx, 1u, 1u, args, (int32_t)nargs, &err_flag);
        } else {
            for (uint64_t idx = 0; idx < total; ++idx) {
                uint32_t bz_i = (uint32_t)(idx / gxy);
                uint64_t r = idx % gxy;
                k->cpu_fn((uint32_t)(r % (uint64_t)gx), (uint32_t)(r / (uint64_t)gx), bz_i,
                          gx, gy, gz, args, (int32_t)nargs, &err_flag);
            }
        }
    } else {
        RtCpuLaunchPoolCtx lctx = {k->cpu_fn, k->cpu_grid_fn, gx, gy, gz, gxy, total, args, (int32_t)nargs, &err_flag};
        rt_pool_run(&st->pool, (int)lp.max_t, rt_cpu_launch_pool_task, &lctx);
    }
    if (submitted) *submitted = true;
    if (out_err_flag) *out_err_flag = atomic_load(&err_flag);
    return true;
}

static void rt_kernels_cleanup(RtState *st) {
    bool removed = false;
    bool any_live = false;
    for (int i = 1; i < RT_MAX_KERNELS; ++i) {
        if (!st->kernels[i].in_use) continue;
        if (!st->kernels[i].is_ptx && st->kernels[i].dl_handle) {
            rt_kernel_ht_remove(st, i); /* strict O(1) via ht_pos_plus1, 0 hash probes */
            dlclose(st->kernels[i].dl_handle);
            st->kernels[i].dl_handle = NULL;
            st->kernels[i].cpu_fn = NULL;
            st->kernels[i].cpu_grid_fn = NULL;
            st->kernels[i].in_use = false;
            removed = true;
        } else {
            any_live = true;
        }
    }
    if (removed) {
        if (!any_live) {
            /* Zero live entries remain: O(table_size) direct clear without any hash probing. */
            memset(st->kernel_ht, 0, sizeof(st->kernel_ht));
            st->kernel_ht_used = 0;
        }
        /* When PTX entries survive, keep O(1) tombstones and defer compaction until
         * rt_kernel_ht_insert hits its load-factor threshold (avoids O(k^2) rehash on
         * same-bucket PTX collisions during CPU-only bulk cleanup). */
        rt_kernel_free_rebuild(st);
    }
}

/* -------------------------------------------------------------------------
 * Built-in PTX 7.0 Half-Precision (bf16/f16) Vectorized 64-bit Cast & Copy
 * ------------------------------------------------------------------------- */

static inline unsigned int rt_cuda_grid_1d(uint64_t work_items, unsigned int bx) {
    return (unsigned int)ck_as_grid_1d((int64_t)work_items, (int64_t)bx, 0);
}

static inline unsigned int rt_cuda_grid_1d_capped(uint64_t work_items, unsigned int bx) {
    return (unsigned int)ck_as_grid_1d((int64_t)work_items, (int64_t)bx, 1);
}

/* f64 narrowing rounds once, like rt_f64_to_f16/rt_f64_to_bf16: f16 converts directly, and
 * bf16 (sm_80 has no f64 source form) first rounds to f32 by round-to-odd. */
/* Pure-Alien PTX emitted into build-time overlay rt_cuda_kernels_ptx.h
 * by ext/ml/kernels/emit_ml_ptx.aln (source: ext/ml/kernels/emit_cuda_kernels.aln). */
#ifdef ALIEN_ML_HAVE_GENERATED_PTX
#include "rt_cuda_kernels_ptx.h"
#endif

static bool rt_cuda_ensure_half_mod(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.half_mod) return true;
    if (!st->is_cuda || !st->cu.loaded) {
        return CK_ERR("ERR_NO_CUDA", "CUDA not initialized");
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    return CK_ERR("ERR_NO_CUDA", "half_ops: built without generated PTX overlay");
#else
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_HALF_PTX, 0, NULL, NULL);
    if (r != CUDA_SUCCESS || !mod) {
        return CK_ERR("ERR_CUDA", "cuModuleLoadDataEx(half_ops) failed: %d", r);
    }
    struct { CUfunction *dst; const char *name; } hf[] = {
        {&st->cu.fn_f32_to_bf16, "alien_f32_to_bf16"}, {&st->cu.fn_bf16_to_f32, "alien_bf16_to_f32"},
        {&st->cu.fn_f32_to_f16, "alien_f32_to_f16"}, {&st->cu.fn_f16_to_f32, "alien_f16_to_f32"},
        {&st->cu.fn_f64_to_bf16, "alien_f64_to_bf16"}, {&st->cu.fn_bf16_to_f64, "alien_bf16_to_f64"},
        {&st->cu.fn_f64_to_f16, "alien_f64_to_f16"}, {&st->cu.fn_f16_to_f64, "alien_f16_to_f64"},
        {&st->cu.fn_bf16_to_f16, "alien_bf16_to_f16"}, {&st->cu.fn_f16_to_bf16, "alien_f16_to_bf16"},
        {&st->cu.fn_copy_u16, "alien_copy_u16"}, {&st->cu.fn_copy_strided_u16, "alien_copy_strided_u16"},
        {&st->cu.fn_fill_rand_f32, "alien_fill_rand_f32"}, {&st->cu.fn_fill_rand_bf16, "alien_fill_rand_bf16"},
        {&st->cu.fn_fill_rand_u32, "alien_fill_rand_u32"},
    };
    bool ok = true;
    for (size_t i = 0; ok && i < sizeof(hf) / sizeof(hf[0]); ++i)
        ok = (st->cu.cuModuleGetFunction(hf[i].dst, mod, hf[i].name) == CUDA_SUCCESS);
    if (!ok) {
        st->cu.cuModuleUnload(mod);
        return CK_ERR("ERR_CUDA", "cuModuleGetFunction(half_ops) failed");
    }
    st->cu.half_mod = mod;
    return true;
#endif
}

#include "rt_cuda_cast.h" /* CR9-W1: bit-exact vectorized f32 / bf16 / f16 CAST kernels. */

static bool rt_cuda_half_legacy_launch(RtState *st, RtDtype sdt, RtDtype ddt, CUdeviceptr in_p, CUdeviceptr out_p,
                                       uint64_t n, char *errcode, char *errbuf, size_t errsz) {
    if (!rt_cuda_ensure_half_mod(st, errcode, errbuf, errsz)) return false;
    CkHalfCastPlan hp = {(int64_t)sdt, (int64_t)ddt, (int64_t)in_p, (int64_t)out_p, (int64_t)n, -1, 0, 1, 0};
    CUfunction fns[11] = {
        st->cu.fn_f32_to_bf16, st->cu.fn_bf16_to_f32, st->cu.fn_f32_to_f16, st->cu.fn_f16_to_f32,
        st->cu.fn_f64_to_bf16, st->cu.fn_bf16_to_f64, st->cu.fn_f64_to_f16, st->cu.fn_f16_to_f64,
        st->cu.fn_bf16_to_f16, st->cu.fn_f16_to_bf16, st->cu.fn_copy_u16
    };
    if (ck_as_plan_half_cast((uint8_t *)&hp, (int64_t)sizeof(hp)) != 0 || hp.fn_id < 0 || !fns[hp.fn_id]) {
        return CK_ERR("ERR_INVALID_ARG", "unsupported CUDA half cast dtypes");
    }
    void *params[3] = { &in_p, &out_p, &n };
    CUresult r = st->cu.cuLaunchKernel(fns[hp.fn_id], (unsigned int)hp.gx, 1u, 1u, 256u, 1u, 1u, 0,
                                       st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        return CK_ERR("ERR_CUDA", "CUDA half cast launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_half_cast(RtState *st, RtDtype dst_dt, const RtSlot *src,
                              uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!src || !src->is_cuda) {
        return CK_ERR("ERR_INVALID_ARG", "CUDA half cast requires CUDA slot");
    }
    CkHalfCastPlan chk = {(int64_t)src->dtype, (int64_t)dst_dt, 0, 0, 0, -1, 0, 1, 0};
    if (ck_as_plan_half_cast((uint8_t *)&chk, (int64_t)sizeof(chk)) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "unsupported CUDA half cast dtypes");
    }
    int out_slot = rt_alloc_slot(st, dst_dt, src->numel, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    uint64_t n = (uint64_t)src->numel;
    CUdeviceptr in_p = src->dev_ptr, out_p = st->slots[out_slot].dev_ptr;
    int cast_rc = rt_cuda_cast_launch(st, src->dtype, dst_dt, in_p, out_p, n, errcode, errbuf, errsz);
    if (cast_rc > 0) return true;
    if (cast_rc < 0 || (n > 0 && !rt_cuda_half_legacy_launch(st, src->dtype, dst_dt, in_p, out_p, n, errcode, errbuf, errsz))) {
        rt_free_slot_idx(st, out_slot);
        *out_h = 0;
        return false;
    }
    return true;
}

static bool rt_strided_dense_cover(int rank, const int64_t *dims, const int64_t *ost,
                                   int64_t out_off, int64_t out_numel, int64_t iter_n) {
    CkStridedPlan sp;
    memset(&sp, 0, sizeof(sp));
    sp.rank = rank; sp.out_off = out_off; sp.out_numel = out_numel; sp.iter_n = iter_n;
    for (int d = 0; d < rank && d < 8; ++d) { sp.dims[d] = dims[d]; sp.ost[d] = ost[d]; }
    return ck_as_strided_dense_cover((const uint8_t *)&sp, (int64_t)sizeof(sp)) != 0;
}

static bool rt_cuda_half_copy_strided(RtState *st, RtSlot *src, int rank, int64_t in_off,
                                      const int64_t *shape, const int64_t *in_st,
                                      int64_t out_numel, int64_t out_off, const int64_t *out_st,
                                      uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!src || !src->is_cuda || (src->dtype != DT_BF16 && src->dtype != DT_F16)) {
        return CK_ERR("ERR_INVALID_ARG", "CUDA half copy_strided requires bf16/f16 CUDA slot");
    }
    CkStridedPlan sp;
    memset(&sp, 0, sizeof(sp));
    sp.mode = 0; sp.rank = rank; sp.in_off = in_off; sp.out_off = out_off;
    sp.src_numel = src->numel; sp.out_numel = out_numel; sp.in_ptr = (int64_t)src->dev_ptr;
    for (int d = 0; d < rank && d < 8; ++d) { sp.dims[d] = shape[d]; sp.ist[d] = in_st[d]; sp.ost[d] = out_st[d]; }
    int64_t prc = ck_as_plan_strided_copy((uint8_t *)&sp, (int64_t)sizeof(sp));
    if (prc != 0) {
        return CK_ERR(prc >= 4 ? "ERR_BOUNDS" : "ERR_INVALID_ARG",
                      "CUDA half copy_strided invalid/bounds (rc=%lld)", (long long)prc);
    }
    if (!rt_cuda_ensure_half_mod(st, errcode, errbuf, errsz)) return false;
    int out_slot = rt_alloc_slot(st, src->dtype, out_numel, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (st->slots[out_slot].nbytes > 0 && !sp.dense_cover) {
        CUresult zr = st->cu.cuMemsetD8Async(st->slots[out_slot].dev_ptr, 0, st->slots[out_slot].nbytes, st->cu.stream);
        if (zr != CUDA_SUCCESS) {
            rt_free_slot_idx(st, out_slot); *out_h = 0;
            if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_CUDA");
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "zeroing copy_strided output failed: %d", zr);
            return false;
        }
    }
    if (sp.iter_n == 0) return true;
    CUdeviceptr in_p = src->dev_ptr, out_p = st->slots[out_slot].dev_ptr;
    if ((out_p & 15ULL) != 0ULL) {
        sp.out_ptr = (int64_t)out_p;
        for (int d = 0; d < rank; ++d) { sp.dims[d] = shape[d]; sp.ist[d] = in_st[d]; sp.ost[d] = out_st[d]; }
        (void)ck_as_plan_strided_copy((uint8_t *)&sp, (int64_t)sizeof(sp));
    }
    uint64_t n = (uint64_t)sp.eff_n;
    CUresult r;
    if (sp.fast_path == 1) {
        void *cparams[3] = { &in_p, &out_p, &n };
        r = st->cu.cuLaunchKernel(st->cu.fn_copy_u16, (unsigned int)sp.gx, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, cparams, NULL);
    } else {
        int32_t rk32 = (int32_t)sp.out_rank;
        int64_t eff_in_off = sp.eff_in_off, eff_out_off = sp.eff_out_off;
        void *params[9] = { &in_p, &out_p, &n, &eff_in_off, &eff_out_off, &rk32, sp.dims, sp.ist, sp.ost };
        r = st->cu.cuLaunchKernel(st->cu.fn_copy_strided_u16, (unsigned int)sp.gx, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    }
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA half copy_strided launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

/* -------------------------------------------------------------------------
 * Built-in PTX 7.0 Vectorized 64-bit f32 Elementwise, Broadcast & Mask Kernels
 * ------------------------------------------------------------------------- */

/* RT_CUDA_VEC_PTX is emitted alongside RT_CUDA_HALF_PTX in rt_cuda_kernels_ptx.h. */

static bool rt_cuda_ensure_vec_mod(RtState *st, char *errcode, char *errbuf, size_t errsz) {
    if (st->cu.vec_mod) return true;
    if (!st->is_cuda || !st->cu.loaded) {
        return CK_ERR("ERR_NO_CUDA", "CUDA not initialized");
    }
#ifndef ALIEN_ML_HAVE_GENERATED_PTX
    return CK_ERR("ERR_NO_CUDA", "vec_ops: built without generated PTX overlay");
#else
    CUmodule mod = NULL;
    CUresult r = st->cu.cuModuleLoadDataEx(&mod, RT_CUDA_VEC_PTX, 0, NULL, NULL);
    if (r != CUDA_SUCCESS || !mod) {
        return CK_ERR("ERR_CUDA", "cuModuleLoadDataEx(vec_ops) failed: %d", r);
    }
    struct { CUfunction *dst; const char *name; } vf[] = {
        {&st->cu.fn_vec_add_f32, "alien_vec_add_f32"}, {&st->cu.fn_vec_sub_f32, "alien_vec_sub_f32"},
        {&st->cu.fn_vec_mul_f32, "alien_vec_mul_f32"}, {&st->cu.fn_vec_div_f32, "alien_vec_div_f32"},
        {&st->cu.fn_vec_max_f32, "alien_vec_max_f32"}, {&st->cu.fn_vec_bcast_f32, "alien_vec_bcast_f32"},
        {&st->cu.fn_vec_exp_f32, "alien_vec_exp_f32"}, {&st->cu.fn_vec_silu_f32, "alien_vec_silu_f32"},
        {&st->cu.fn_vec_rsqrt_f32, "alien_vec_rsqrt_f32"}, {&st->cu.fn_vec_tril_mask_f32, "alien_vec_tril_mask_f32"},
        {&st->cu.fn_vec_copy_row_strided_f32, "alien_vec_copy_row_strided_f32"},
        {&st->cu.fn_vec_copy_row_strided_u32_f32, "alien_vec_copy_row_strided_u32_f32"},
        {&st->cu.fn_vec_reduce_row_f32, "alien_vec_reduce_row_f32"},
        {&st->cu.fn_vec_softmax_row_f32, "alien_vec_softmax_row_f32"},
    };
    bool ok = true;
    for (size_t i = 0; ok && i < sizeof(vf) / sizeof(vf[0]); ++i)
        ok = (st->cu.cuModuleGetFunction(vf[i].dst, mod, vf[i].name) == CUDA_SUCCESS);
    if (!ok) {
        st->cu.cuModuleUnload(mod);
        return CK_ERR("ERR_CUDA", "cuModuleGetFunction(vec_ops) failed");
    }
    st->cu.vec_mod = mod;
    return true;
#endif
}

static bool rt_cuda_vec_bin(RtState *st, const char *op, RtSlot *a, RtSlot *b,
                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !a || !b || !a->is_cuda || !b->is_cuda || a->dtype != DT_F32 || b->dtype != DT_F32 || !op) {
        return CK_ERR("ERR_INVALID_ARG", "CUDA_VEC_BIN requires matching f32 CUDA slots");
    }
    CkVecOpPlan vp = {0, 0, 0, 0, 0, a->numel, b->numel, (int64_t)a->dev_ptr, (int64_t)b->dev_ptr, 0, 0, 0, 0, 0, 0, 0};
    if (ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op)) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "unsupported CUDA_VEC_BIN args/op");
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    CUfunction fns[5] = {st->cu.fn_vec_add_f32, st->cu.fn_vec_sub_f32, st->cu.fn_vec_mul_f32,
                         st->cu.fn_vec_div_f32, st->cu.fn_vec_max_f32};
    int out_slot = rt_alloc_slot_ex(st, DT_F32, a->numel, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (a->numel == 0) return true;
    uint64_t n = (uint64_t)a->numel;
    CUdeviceptr pa = a->dev_ptr, pb = b->dev_ptr, po = st->slots[out_slot].dev_ptr;
    if ((po & 15ULL) != 0ULL) {
        vp.po = (int64_t)po;
        (void)ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op));
    }
    void *params[4] = { &pa, &pb, &po, &n };
    CUresult r = st->cu.cuLaunchKernel(fns[vp.op_code], (unsigned int)vp.gx, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA_VEC_BIN launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_vec_bcast(RtState *st, const char *op, int32_t mode, int32_t swap,
                              int64_t rows, int64_t cols, RtSlot *a, RtSlot *b,
                              uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !a || !b || !a->is_cuda || !b->is_cuda || a->dtype != DT_F32 || b->dtype != DT_F32 || !op) {
        return CK_ERR("ERR_INVALID_ARG", "bad CUDA_VEC_BCAST args");
    }
    CkVecOpPlan vp = {1, mode, swap, rows, cols, a->numel, b->numel, (int64_t)a->dev_ptr, (int64_t)b->dev_ptr, 0, 0, 0, 0, 0, 0, 0};
    if (ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op)) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "bad CUDA_VEC_BCAST op/shape");
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    int out_slot = rt_alloc_slot_ex(st, DT_F32, vp.total, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (vp.total == 0) return true;
    uint64_t ur = (uint64_t)rows, uc = (uint64_t)cols;
    int32_t op_code = (int32_t)vp.op_code;
    CUdeviceptr pa = a->dev_ptr, pb = b->dev_ptr, po = st->slots[out_slot].dev_ptr;
    if ((po & 15ULL) != 0ULL) {
        vp.po = (int64_t)po;
        (void)ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op));
    }
    void *params[8] = { &pa, &pb, &po, &ur, &uc, &mode, &op_code, &swap };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_vec_bcast_f32, (unsigned int)vp.gx, (unsigned int)vp.gy, 1u,
                                       256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA_VEC_BCAST launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_vec_unary(RtState *st, const char *op, RtSlot *in,
                              uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !in || !in->is_cuda || in->dtype != DT_F32 || !op) {
        return CK_ERR("ERR_INVALID_ARG", "CUDA_VEC_UNARY requires f32 CUDA slot");
    }
    CkVecOpPlan vp = {2, 0, 0, 0, 0, in->numel, 0, (int64_t)in->dev_ptr, 0, 0, 0, 0, 0, 0, 0, 0};
    if (ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op)) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "unsupported CUDA_VEC_UNARY op");
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    CUfunction fns[3] = {st->cu.fn_vec_exp_f32, st->cu.fn_vec_silu_f32, st->cu.fn_vec_rsqrt_f32};
    int out_slot = rt_alloc_slot_ex(st, DT_F32, in->numel, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (in->numel == 0) return true;
    uint64_t n = (uint64_t)in->numel;
    CUdeviceptr pi = in->dev_ptr, po = st->slots[out_slot].dev_ptr;
    if ((po & 15ULL) != 0ULL) {
        vp.po = (int64_t)po;
        (void)ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op));
    }
    void *params[3] = { &pi, &po, &n };
    CUresult r = st->cu.cuLaunchKernel(fns[vp.op_code], (unsigned int)vp.gx, 1u, 1u, 256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA_VEC_UNARY launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_vec_tril_mask(RtState *st, int64_t s,
                                  uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    CkVecOpPlan vp = {3, 0, 0, s, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    if (!st->is_cuda || ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)"", 0) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "bad CUDA_TRIL_MASK args");
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    int out_slot = rt_alloc_slot_ex(st, DT_F32, vp.total, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (vp.total == 0) return true;
    uint64_t us = (uint64_t)s;
    CUdeviceptr po = st->slots[out_slot].dev_ptr;
    void *params[2] = { &po, &us };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_vec_tril_mask_f32, (unsigned int)vp.gx, (unsigned int)vp.gy, 1u,
                                       256u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA_TRIL_MASK launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_vec_copy_row_strided_into(RtState *st, RtSlot *src, RtSlot *dst,
                                              int rank, int64_t in_off,
                                              const int64_t *shape, const int64_t *in_st,
                                              int64_t out_off, const int64_t *out_st,
                                              char *errcode, char *errbuf, size_t errsz) {
    if (!st->is_cuda || !src || !dst || !src->is_cuda || !dst->is_cuda ||
        dst->is_mmap || rt_slot_is_readonly(dst) || src->dtype != DT_F32 || dst->dtype != DT_F32) {
        return CK_ERR("ERR_INVALID_ARG", "bad CUDA_COPY_STRIDED_F32 args");
    }
    CkStridedPlan sp;
    memset(&sp, 0, sizeof(sp));
    sp.mode = 1; sp.rank = rank; sp.in_off = in_off; sp.out_off = out_off;
    sp.src_numel = src->numel; sp.out_numel = dst->numel;
    for (int d = 0; d < rank && d < 8; ++d) { sp.dims[d] = shape[d]; sp.ist[d] = in_st[d]; sp.ost[d] = out_st[d]; }
    int64_t prc = ck_as_plan_strided_copy((uint8_t *)&sp, (int64_t)sizeof(sp));
    if (prc != 0) {
        return CK_ERR(prc >= 5 ? "ERR_BOUNDS" : "ERR_INVALID_ARG",
                      "CUDA_COPY_STRIDED_F32 invalid/bounds (rc=%lld)", (long long)prc);
    }
    if (sp.iter_n == 0) return true;
    if (sp.fast_path == 1 && st->cu.cuMemcpyDtoDAsync_v2) {
        CUresult cr = st->cu.cuMemcpyDtoDAsync_v2(
            dst->dev_ptr + (CUdeviceptr)((size_t)out_off * 4u),
            src->dev_ptr + (CUdeviceptr)((size_t)in_off * 4u),
            (size_t)sp.inner * 4u, st->cu.stream);
        if (cr != CUDA_SUCCESS) {
            return CK_ERR("ERR_CUDA", "CUDA_COPY_STRIDED_F32 D2D failed: %d", cr);
        }
        return true;
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    uint64_t u_outer = (uint64_t)sp.outer_rows, u_inner = (uint64_t)sp.inner;
    int32_t rk32 = (int32_t)sp.out_rank;
    CUdeviceptr in_p = src->dev_ptr, out_p = dst->dev_ptr;
    CUresult r;
    if (sp.fast_path == 2) {
        uint32_t u_outer32 = (uint32_t)sp.outer_rows;
        void *params[12] = { &in_p, &out_p, &u_outer32, &u_inner, &in_off, &out_off, &rk32,
                             sp.d32, sp.mult32, sp.sh2_32, sp.ist, sp.ost };
        r = st->cu.cuLaunchKernel(st->cu.fn_vec_copy_row_strided_u32_f32, (unsigned int)sp.gx, 1u, 1u,
                                  32u, 8u, 1u, 0, st->cu.stream, params, NULL);
    } else {
        void *params[10] = { &in_p, &out_p, &u_outer, &u_inner, &in_off, &out_off, &rk32,
                             sp.dims, sp.ist, sp.ost };
        r = st->cu.cuLaunchKernel(st->cu.fn_vec_copy_row_strided_f32, (unsigned int)sp.gx, 1u, 1u,
                                  32u, 8u, 1u, 0, st->cu.stream, params, NULL);
    }
    if (r != CUDA_SUCCESS) {
        return CK_ERR("ERR_CUDA", "CUDA_COPY_STRIDED_F32 launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_vec_softmax_row(RtState *st, RtSlot *in, int64_t rows, int64_t cols,
                                    uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    CkVecOpPlan vp = {4, 0, 0, rows, cols, in ? in->numel : 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    if (!st->is_cuda || !in || !in->is_cuda || in->dtype != DT_F32 ||
        ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)"", 0) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "bad CUDA_SOFTMAX_ROW_F32 args");
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    int out_slot = rt_alloc_slot_ex(st, DT_F32, vp.total, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (vp.total == 0) return true;
    uint64_t ur = (uint64_t)rows, uc = (uint64_t)cols;
    CUdeviceptr pi = in->dev_ptr, po = st->slots[out_slot].dev_ptr;
    void *params[4] = { &pi, &po, &ur, &uc };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_vec_softmax_row_f32, (unsigned int)vp.gx, 1u, 1u,
                                       128u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA_SOFTMAX_ROW_F32 launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

static bool rt_cuda_vec_reduce_row(RtState *st, const char *op, RtSlot *in,
                                   int64_t rows, int64_t cols,
                                   uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    CkVecOpPlan vp = {5, 0, 0, rows, cols, in ? in->numel : 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
    if (!st->is_cuda || !in || !in->is_cuda || in->dtype != DT_F32 || !op ||
        ck_as_plan_vec_op((uint8_t *)&vp, (int64_t)sizeof(vp), (const uint8_t *)op, (int64_t)strlen(op)) != 0) {
        return CK_ERR("ERR_INVALID_ARG", "bad CUDA_REDUCE_ROW_F32 args/op");
    }
    if (!rt_cuda_ensure_vec_mod(st, errcode, errbuf, errsz)) return false;
    int out_slot = rt_alloc_slot_ex(st, DT_F32, rows, false, out_h, errbuf, errsz);
    if (out_slot < 0) {
        if (errcode) strcpy(errcode, st->poisoned ? "ERR_SESSION_POISONED" : "ERR_OOM");
        return false;
    }
    if (rows == 0) return true;
    uint64_t ur = (uint64_t)rows, uc = (uint64_t)cols;
    int32_t is_max = (int32_t)vp.op_code;
    CUdeviceptr pi = in->dev_ptr, po = st->slots[out_slot].dev_ptr;
    void *params[5] = { &pi, &po, &ur, &uc, &is_max };
    CUresult r = st->cu.cuLaunchKernel(st->cu.fn_vec_reduce_row_f32, (unsigned int)vp.gx, 1u, 1u,
                                       128u, 1u, 1u, 0, st->cu.stream, params, NULL);
    if (r != CUDA_SUCCESS) {
        rt_free_slot_idx(st, out_slot); *out_h = 0;
        return CK_ERR("ERR_CUDA", "CUDA_REDUCE_ROW_F32 launch failed: %d", r);
    }
    st->cuda_launches++;
    return true;
}

#undef CK_ERR
#undef CK_FAIL
#else /* Non-PTX CPU-only build: fail closed with ERR_NO_CUDA on all CUDA/kernel ops (zero helper stubs). */
static void rt_nccl_p2p_on_cuda_dlclose(void *dl_handle);
static bool rt_cgraph_reserve_owned(RtState *st);
static void rt_cgraph_note_alloc(RtState *st, CUdeviceptr p);
static bool rt_cgraph_park_free(RtState *st, CUdeviceptr p, size_t alloc_bytes);
static bool rt_streams_has_parked(const RtState *st);
static void rt_streams_release_dev(RtState *st, CUdeviceptr p);
static void rt_cuda_streams_shutdown(RtState *st);
static bool rt_plan_join_async_all(RtState *st);
static inline bool rt_ck_no_cuda(char *ec, char *eb, size_t es, const char *op) {
    if (ec) strcpy(ec, "ERR_NO_CUDA");
    if (eb && es > 0) snprintf(eb, es, "%s requires generated PTX and W2D leaves", op ? op : "CUDA");
    return false;
}
static inline size_t rt_cuda_align_alloc(size_t n) { (void)n; return 0; }
static inline unsigned int rt_cuda_grid_1d(uint64_t w, unsigned int b) { (void)w; (void)b; return 0; }
static inline unsigned int rt_cuda_grid_1d_capped(uint64_t w, unsigned int b) { (void)w; (void)b; return 0; }
static inline void rt_cuda_load_opt_sym(void *h, const char *n, void *d) { (void)h; (void)n; if (d) *(void **)d = NULL; }
static inline RtCudaInitStatus rt_cuda_init_ex(RtState *st, bool req, int dev, char *eb, size_t es) {
    (void)st; (void)req; (void)dev;
    if (eb && es > 0) snprintf(eb, es, "CUDA requires generated PTX and W2D leaves");
    return RT_CUDA_INIT_UNAVAILABLE;
}
static inline bool rt_cuda_init(RtState *st, bool req, int dev, char *eb, size_t es) {
    return rt_cuda_init_ex(st, req, dev, eb, es) == RT_CUDA_INIT_OK;
}
static inline void rt_cuda_unload_mod_safe(RtState *st, CUmodule *p) { (void)st; if (p) *p = NULL; }
static inline void rt_cuda_destroy_event_safe(RtState *st, CUevent *p) { (void)st; if (p) *p = NULL; }
static inline void rt_cuda_destroy_stream_safe(RtState *st, CUstream *p) { (void)st; if (p) *p = NULL; }
static inline void rt_cg_alloc_log_set(RtState *st, bool on) { (void)st; (void)on; }
static inline bool rt_cu_pool_join(RtState *st) { (void)st; return false; }
static inline bool rt_cuda_alloc_dev(RtState *st, size_t n, CUdeviceptr *p, size_t *a) {
    (void)st; (void)n; if (p) *p = 0; if (a) *a = 0; return false;
}
static inline void rt_cu_pool_enforce_cap(RtState *st) { (void)st; }
static inline bool rt_cu_pool_parse_mb(const char *s, uint64_t *o) { (void)s; (void)o; return false; }
static inline bool rt_ctx_set_pool_cap_mb(RtState *st, uint64_t mb) { (void)st; (void)mb; return false; }
static inline size_t rt_ctx_trim_pool(RtState *st, size_t tb, bool *ok) { (void)st; (void)tb; if (ok) *ok = true; return 0; }
static inline void rt_ctx_pool_stats(const RtState *st, RtCtxPoolStats *o) { (void)st; if (o) memset(o, 0, sizeof(*o)); }
static inline void rt_cu_pool_cap_from_env(RtState *st) { (void)st; }
static inline void rt_cuda_free_dev(RtState *st, CUdeviceptr p, size_t a) { (void)st; (void)p; (void)a; }
static inline bool rt_kernel_free_slot(RtState *st, int s) { (void)st; (void)s; return false; }
static inline int rt_kernel_load(RtState *st, bool ip, const char *n, uint32_t bx, uint32_t by, uint32_t bz,
                                 uint32_t sm, uint32_t dsm, int na, const RtAlias *al, const uint8_t *c, size_t cl,
                                 char *ec, char *eb, size_t es) {
    (void)st; (void)ip; (void)n; (void)bx; (void)by; (void)bz; (void)sm; (void)dsm; (void)na; (void)al; (void)c; (void)cl;
    rt_ck_no_cuda(ec, eb, es, "KERNEL_LOAD"); return -1;
}
static inline void rt_kernel_slot_ptrs(RtState *st, int n, const int *s, RtSlot **o) {
    (void)st; (void)s; for (int i = 0; i < n; ++i) o[i] = NULL;
}
static inline bool rt_parse_smem_opt(const char *t, uint32_t *o) { (void)t; (void)o; return false; }
static inline bool rt_cuda_kernel_validate_smem(const RtState *st, const RtKernel *k, uint32_t sm, bool *o,
                                                char *ec, char *eb, size_t es) {
    (void)st; (void)k; (void)sm; if (o) *o = false; return rt_ck_no_cuda(ec, eb, es, "SMEM");
}
static inline bool rt_cuda_kernel_prepare_smem(RtState *st, RtKernel *k, uint32_t sm, char *ec, char *eb, size_t es) {
    (void)st; (void)k; (void)sm; return rt_ck_no_cuda(ec, eb, es, "SMEM");
}
static inline bool rt_kernel_launch(RtState *st, int kid, uint32_t gx, uint32_t gy, uint32_t gz,
                                    uint32_t bx, uint32_t by, uint32_t bz, uint32_t dsm, bool ck, bool sa, bool pl,
                                    int na, const AlienArg *a, RtSlot *const *sp, uint32_t *ef, bool *sub,
                                    char *ec, char *eb, size_t es) {
    (void)st; (void)kid; (void)gx; (void)gy; (void)gz; (void)bx; (void)by; (void)bz; (void)dsm;
    (void)ck; (void)sa; (void)pl; (void)na; (void)a; (void)sp;
    if (ef) *ef = 0;
    if (sub) *sub = false;
    return rt_ck_no_cuda(ec, eb, es, "KERNEL_LAUNCH");
}
static inline void rt_kernels_cleanup(RtState *st) { (void)st; }
static inline bool rt_cuda_ensure_half_mod(RtState *st, char *ec, char *eb, size_t es) {
    (void)st; return rt_ck_no_cuda(ec, eb, es, "CUDA_HALF");
}
static inline bool rt_cuda_half_legacy_launch(RtState *st, RtDtype s, RtDtype d, CUdeviceptr ip, CUdeviceptr op,
                                              uint64_t n, char *ec, char *eb, size_t es) {
    (void)st; (void)s; (void)d; (void)ip; (void)op; (void)n; return rt_ck_no_cuda(ec, eb, es, "CUDA_HALF");
}
static inline bool rt_cuda_half_cast(RtState *st, RtDtype d, const RtSlot *s, uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)d; (void)s; (void)o; return rt_ck_no_cuda(ec, eb, es, "CUDA_HALF_CAST");
}
static inline bool rt_strided_dense_cover(int r, const int64_t *d, const int64_t *os, int64_t oo, int64_t on, int64_t in) {
    (void)r; (void)d; (void)os; (void)oo; (void)on; (void)in; return false;
}
static inline bool rt_cuda_half_copy_strided(RtState *st, RtSlot *s, int r, int64_t io, const int64_t *sh,
                                             const int64_t *is, int64_t on, int64_t oo, const int64_t *os,
                                             uint64_t *oh, char *ec, char *eb, size_t es) {
    (void)st; (void)s; (void)r; (void)io; (void)sh; (void)is; (void)on; (void)oo; (void)os; (void)oh;
    return rt_ck_no_cuda(ec, eb, es, "CUDA_HALF_COPY_STRIDED");
}
static inline bool rt_cuda_vec_bin(RtState *st, const char *op, RtSlot *a, RtSlot *b, uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)op; (void)a; (void)b; (void)o; return rt_ck_no_cuda(ec, eb, es, "CUDA_VEC_BIN");
}
static inline bool rt_cuda_vec_bcast(RtState *st, const char *op, int32_t m, int32_t sw, int64_t r, int64_t c,
                                     RtSlot *a, RtSlot *b, uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)op; (void)m; (void)sw; (void)r; (void)c; (void)a; (void)b; (void)o;
    return rt_ck_no_cuda(ec, eb, es, "CUDA_VEC_BCAST");
}
static inline bool rt_cuda_vec_unary(RtState *st, const char *op, RtSlot *in, uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)op; (void)in; (void)o; return rt_ck_no_cuda(ec, eb, es, "CUDA_VEC_UNARY");
}
static inline bool rt_cuda_vec_tril_mask(RtState *st, int64_t s, uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)s; (void)o; return rt_ck_no_cuda(ec, eb, es, "CUDA_VEC_TRIL_MASK");
}
static inline bool rt_cuda_vec_copy_row_strided_into(RtState *st, RtSlot *s, RtSlot *d, int r, int64_t io,
                                                     const int64_t *sh, const int64_t *is, int64_t oo, const int64_t *os,
                                                     char *ec, char *eb, size_t es) {
    (void)st; (void)s; (void)d; (void)r; (void)io; (void)sh; (void)is; (void)oo; (void)os;
    return rt_ck_no_cuda(ec, eb, es, "CUDA_COPY_STRIDED_INTO");
}
static inline bool rt_cuda_vec_softmax_row(RtState *st, RtSlot *in, int64_t r, int64_t c, uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)in; (void)r; (void)c; (void)o; return rt_ck_no_cuda(ec, eb, es, "CUDA_VEC_SOFTMAX_ROW");
}
static inline bool rt_cuda_vec_reduce_row(RtState *st, const char *op, RtSlot *in, int64_t r, int64_t c,
                                          uint64_t *o, char *ec, char *eb, size_t es) {
    (void)st; (void)op; (void)in; (void)r; (void)c; (void)o; return rt_ck_no_cuda(ec, eb, es, "CUDA_VEC_REDUCE_ROW");
}
#include "rt_cuda_colred.h"
#include "rt_cuda_cast.h"
static inline void rt_cuda_shutdown(RtState *st) {
    (void)rt_cublaslt_shutdown; (void)rt_nccl_p2p_on_cuda_dlclose; (void)rt_cuda_streams_shutdown;
    (void)rt_streams_has_parked; (void)rt_streams_release_dev; (void)rt_plan_join_async_all;
    (void)rt_cgraph_reserve_owned; (void)rt_cgraph_note_alloc; (void)rt_cgraph_park_free;
    (void)rt_cuda_cast_unbind; (void)rt_colred_kernel_hook; (void)rt_colred_kernel_tag; (void)rt_cuda_colred_teardown;
    (void)st;
}
#endif /* ALIEN_ML_HAVE_W2D_LEAVES */
#endif /* ALIEN_ML_RT_CUDA_KERNELS_H */
