#ifndef ALIEN_ML_RT_CPU_BF16_H
#define ALIEN_ML_RT_CPU_BF16_H

/* -------------------------------------------------------------------------
 * Native AVX-512_BF16 (vdpbf16ps) CPU GEMM, GEMV, BMM, and Flash-HSTU tiles
 *
 * Semantics & determinism:
 *   - Uses hardware AVX-512_BF16 vdpbf16ps (_mm512_dpbf16_ps) when compiled
 *     with __AVX512BF16__ && __AVX512F__.
 *   - Hardware vdpbf16ps flushes bf16 inputs and FP32 results that are
 *     subnormal to zero and uses round-to-nearest-even (RNE). The final BF16
 *     conversion matches rt_f32_to_bf16 (including quieting NaNs). Hardware
 *     can avoid intermediate product overflow that separate FP32 multiply
 *     and add would incur, changing finite/Inf/NaN results at extreme scales.
 *   - Each output accumulates over the full K dimension on one worker, with
 *     no intermediate BF16 rounding. K-pair order is fixed; transposed GEMV
 *     (M == 1) reduces 16 lanes in a fixed tree. Results are independent of
 *     scheduling and thread count, but need not match the scalar path or,
 *     for transposed GEMV, the same row computed in an M > 1 GEMM.
 *     On the m11 fixtures: exact on small integer inputs with exact FP32
 *     sums; at most 2^-7 relative error for |reference| >= 1e-2 and at most
 *     1e-4 absolute error on smaller typical outputs.
 *     This is not a bound for arbitrary ill-conditioned dot products.
 *   - When __AVX512BF16__ is absent, all callers cleanly fall back to the
 *     portable FP32-widened path in rt_ops.h / scalar HSTU helpers here.
 * ------------------------------------------------------------------------- */

#if !defined(__x86_64__) && !defined(__SSE__)
#include <fenv.h>
#endif
#include <float.h>

#ifndef ALIEN_ML_HAVE_CPU_BF16_FFI_LEAVES
#error "ext/ml/rt_cpu_bf16.h requires -DALIEN_ML_HAVE_CPU_BF16_FFI_LEAVES + rt_cpu_bf16_ffi_leaves.o"
#endif

typedef struct { int64_t r0, r1; } RtBf16Range;
typedef struct { int64_t m0, m1, n0, n1; } RtBf16Shard;
typedef struct {
    int64_t mode, kc, kcp, npcb, npan, ngrp, a_bytes, b_bytes, acc_bytes, total_bytes, nt;
} RtBf16PpSetup;
typedef struct {
    int64_t tc, tr, m0, m1, p0, p1, pack_p0, pack_p1, need_barrier, np_blk, live;
} RtBf16DirectaPlan;
typedef struct {
    int64_t kp, abytes, bf_kc, np, gt, chunk, fuse_cvt, strips64, strips32;
} RtBf16WpbPlan;

#define BF16_F(T, f, o) (offsetof(T, f) == (o))
_Static_assert(sizeof(RtBf16Range) == 16 && BF16_F(RtBf16Range, r0, 0) && BF16_F(RtBf16Range, r1, 8), "Bf16Range ABI");
_Static_assert(sizeof(RtBf16Shard) == 32 && BF16_F(RtBf16Shard, m0, 0) && BF16_F(RtBf16Shard, m1, 8) &&
                   BF16_F(RtBf16Shard, n0, 16) && BF16_F(RtBf16Shard, n1, 24), "Bf16Shard ABI");
_Static_assert(sizeof(RtBf16PpSetup) == 88 && BF16_F(RtBf16PpSetup, mode, 0) && BF16_F(RtBf16PpSetup, kc, 8) &&
                   BF16_F(RtBf16PpSetup, kcp, 16) && BF16_F(RtBf16PpSetup, npcb, 24) &&
                   BF16_F(RtBf16PpSetup, npan, 32) && BF16_F(RtBf16PpSetup, ngrp, 40) &&
                   BF16_F(RtBf16PpSetup, a_bytes, 48) && BF16_F(RtBf16PpSetup, b_bytes, 56) &&
                   BF16_F(RtBf16PpSetup, acc_bytes, 64) && BF16_F(RtBf16PpSetup, total_bytes, 72) &&
                   BF16_F(RtBf16PpSetup, nt, 80), "Bf16PpSetup ABI");
_Static_assert(sizeof(RtBf16DirectaPlan) == 88 && BF16_F(RtBf16DirectaPlan, tc, 0) &&
                   BF16_F(RtBf16DirectaPlan, tr, 8) && BF16_F(RtBf16DirectaPlan, m0, 16) &&
                   BF16_F(RtBf16DirectaPlan, m1, 24) && BF16_F(RtBf16DirectaPlan, p0, 32) &&
                   BF16_F(RtBf16DirectaPlan, p1, 40) && BF16_F(RtBf16DirectaPlan, pack_p0, 48) &&
                   BF16_F(RtBf16DirectaPlan, pack_p1, 56) && BF16_F(RtBf16DirectaPlan, need_barrier, 64) &&
                   BF16_F(RtBf16DirectaPlan, np_blk, 72) && BF16_F(RtBf16DirectaPlan, live, 80), "Bf16DirectaPlan ABI");
_Static_assert(sizeof(RtBf16WpbPlan) == 72 && BF16_F(RtBf16WpbPlan, kp, 0) && BF16_F(RtBf16WpbPlan, abytes, 8) &&
                   BF16_F(RtBf16WpbPlan, bf_kc, 16) && BF16_F(RtBf16WpbPlan, np, 24) &&
                   BF16_F(RtBf16WpbPlan, gt, 32) && BF16_F(RtBf16WpbPlan, chunk, 40) &&
                   BF16_F(RtBf16WpbPlan, fuse_cvt, 48) && BF16_F(RtBf16WpbPlan, strips64, 56) &&
                   BF16_F(RtBf16WpbPlan, strips32, 64), "Bf16WpbPlan ABI");
#undef BF16_F

extern int64_t bf16ffi_as_ws_round_page(int64_t);
extern int64_t bf16ffi_as_scratch_grow_cap(int64_t);
extern int64_t bf16ffi_as_hugepage_span(int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_wpack_bf16_bytes(int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_wp_decode_cap(int64_t, int64_t, int64_t);
extern int64_t bf16ffi_as_work_range(int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_hstu_rhs_nonfinite(const uint8_t *, int64_t, int64_t, int64_t, int64_t);
extern int64_t bf16ffi_as_pool_workers(int64_t, int64_t, int64_t);
extern int64_t bf16ffi_as_pp_setup(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_pp_shard(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_pp_directa_plan(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t,
                                          uint8_t *, int64_t);
extern int64_t bf16ffi_as_gemv_slice(int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_gemv_dispatch_cap(int64_t, int64_t, int64_t);
extern int64_t bf16ffi_as_wpb_gemm_plan(int64_t, int64_t, int64_t, int64_t, uint8_t *, int64_t);
extern int64_t bf16ffi_as_wpb_worker_range(int64_t, int64_t, int64_t, uint8_t *, int64_t);

#if defined(__AVX512F__) || defined(__AVX2__)
#include <immintrin.h>
#endif

#if defined(__AVX512BF16__) && defined(__AVX512F__)
#define RT_CPU_HAS_AVX512_BF16 1
#else
#define RT_CPU_HAS_AVX512_BF16 0
#endif

typedef union RtBf16GemmScratch RtBf16GemmScratch;

#ifdef ALIEN_ML_RT_FFI_SELFTEST
/* Selftest-only OOM injection: when nonzero, rt_bf16_ws_acquire fails any request above this size. */
static _Atomic size_t g_rt_bf16_ws_fail_above = 0;
#endif

/* Session BF16 GEMM workspace: grow-only and reused across calls, so steady-state GEMMs pay no
 * aligned_alloc/free and no first-touch page faults. One caller at a time owns it; a nested or
 * concurrent caller gets a private allocation instead (owned = true). Returns NULL on OOM and for
 * an empty request (which never takes the busy flag, so a NULL result needs no release). */
RT_MAYBE_UNUSED static void *rt_bf16_ws_acquire(RtState *st, size_t bytes, bool *owned) {
    *owned = false;
    if (bytes == 0) return NULL;
#ifdef ALIEN_ML_RT_FFI_SELFTEST
    {
        const size_t fail_above = atomic_load_explicit(&g_rt_bf16_ws_fail_above, memory_order_relaxed);
        if (fail_above != 0 && bytes > fail_above) return NULL;
    }
#endif
    size_t c = (size_t)bf16ffi_as_ws_round_page((int64_t)bytes);
    if (c == 0) return NULL;
    if (st && atomic_exchange_explicit(&st->bf16_ws_busy, 1, memory_order_acquire) == 0) {
        if (c <= st->bf16_ws_cap) return st->bf16_ws;
        void *p = aligned_alloc(64, c);
        if (p) {
            free(st->bf16_ws);
            st->bf16_ws = p;
            st->bf16_ws_cap = c;
            return p;
        }
        atomic_store_explicit(&st->bf16_ws_busy, 0, memory_order_release);
        return NULL;
    }
    *owned = true;
    return aligned_alloc(64, c);
}

/* Returns a workspace from rt_bf16_ws_acquire. */
RT_MAYBE_UNUSED static void rt_bf16_ws_release(RtState *st, void *p, bool owned) {
    if (owned) {
        free(p);
    } else if (p) {
        atomic_store_explicit(&st->bf16_ws_busy, 0, memory_order_release);
    }
}

/* Frees the session workspace (rt_cleanup_all and the forked-child teardown). */
static void rt_bf16_ws_free(RtState *st) {
    if (!st) return;
    free(st->bf16_ws);
    st->bf16_ws = NULL;
    st->bf16_ws_cap = 0;
}

#if RT_CPU_HAS_AVX512_BF16

#if defined(__GNUC__) || defined(__clang__)
#define RT_BF16_NOINLINE __attribute__((noinline))
#else
#define RT_BF16_NOINLINE
#endif

/* Exact IEEE-754 RNE f32 -> bf16 conversion for 16 lanes, bit-identical to rt_f32_to_bf16
 * (including subnormal preservation and NaN quieting; hardware vcvtneps2bf16 flushes subnormals). */
static inline __m256i rt_bf16_cvt16_rne(__m512 v) {
    const __m512i ones     = _mm512_set1_epi32(1);
    const __m512i bias     = _mm512_set1_epi32(0x7fff);
    const __m512i abs_mask = _mm512_set1_epi32(0x7fffffff);
    const __m512i inf      = _mm512_set1_epi32(0x7f800000);
    const __m512i quiet    = _mm512_set1_epi32(0x0040);
    __m512i bits    = _mm512_castps_si512(v);
    __m512i top     = _mm512_srli_epi32(bits, 16);
    __m512i lsb     = _mm512_and_si512(top, ones);
    __m512i rounded = _mm512_srli_epi32(_mm512_add_epi32(bits, _mm512_add_epi32(bias, lsb)), 16);
    __mmask16 nan_m = _mm512_cmpgt_epi32_mask(_mm512_and_si512(bits, abs_mask), inf);
    __m512i half    = _mm512_mask_mov_epi32(rounded, nan_m, _mm512_or_si512(top, quiet));
    return _mm512_cvtepi32_epi16(half);
}

static inline void rt_bf16_store_partial16_ftz(uint16_t *dst, __m512 v, int rem) {
    if (rem <= 0) return;
    /* Hardware vdpbf16ps flushes FP32 subnormals to zero; on all non-subnormal FP32 values
     * (including +-0, +-Inf, qNaN/sNaN payloads, RNE ties), vcvtneps2bf16 matches rt_f32_to_bf16
     * bit for bit. */
    __m256i h = (__m256i)_mm512_cvtneps_pbh(v);
    if (rem >= 16) {
        _mm256_storeu_si256((__m256i *)(void *)dst, h);
    } else {
#if defined(__AVX512BW__) && defined(__AVX512VL__)
        __mmask16 m = (__mmask16)((1u << (unsigned)rem) - 1u);
        _mm256_mask_storeu_epi16(dst, m, h);
#else
        _Alignas(32) uint16_t tmp[16];
        _mm256_store_si256((__m256i *)(void *)tmp, h);
        memcpy(dst, tmp, (size_t)rem * sizeof(uint16_t));
#endif
    }
}

static inline void rt_bf16_store_row32(uint16_t *dst, __m512 v0, __m512 v1, int nc_valid) {
    if (nc_valid >= 32) {
        _mm512_storeu_si512((void *)dst, (__m512i)_mm512_cvtne2ps_pbh(v1, v0));
    } else {
        rt_bf16_store_partial16_ftz(dst, v0, nc_valid);
        if (nc_valid > 16) {
            rt_bf16_store_partial16_ftz(dst + 16, v1, nc_valid - 16);
        }
    }
}

#if defined(__AVX512BW__)
static const uint16_t RT_BF16_PERM_LO[32] = {
     0, 32,  1, 33,  2, 34,  3, 35,  4, 36,  5, 37,  6, 38,  7, 39,
     8, 40,  9, 41, 10, 42, 11, 43, 12, 44, 13, 45, 14, 46, 15, 47};
static const uint16_t RT_BF16_PERM_HI[32] = {
    16, 48, 17, 49, 18, 50, 19, 51, 20, 52, 21, 53, 22, 54, 23, 55,
    24, 56, 25, 57, 26, 58, 27, 59, 28, 60, 29, 61, 30, 62, 31, 63};
#endif

static inline int64_t rt_bf16_pp_mr(int64_t rem) {
    return (rem >= 12) ? 12 : (rem >= 8) ? 8 : (rem >= 4) ? 4 : rem;
}

/* 8x8 u32 (bf16-pair) AVX2 transpose from row-major B_src[8][ldb] into dst[8][dst_stride]. */
static inline void rt_bf16_transpose8x8_u32(const uint16_t * __restrict__ src, int64_t ldb,
                                            uint32_t * __restrict__ dst, int64_t dst_stride) {
    __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 0 * ldb));
    __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 1 * ldb));
    __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 2 * ldb));
    __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 3 * ldb));
    __m256i r4 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 4 * ldb));
    __m256i r5 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 5 * ldb));
    __m256i r6 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 6 * ldb));
    __m256i r7 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 7 * ldb));
    __m256i t0 = _mm256_unpacklo_epi32(r0, r1), t1 = _mm256_unpackhi_epi32(r0, r1);
    __m256i t2 = _mm256_unpacklo_epi32(r2, r3), t3 = _mm256_unpackhi_epi32(r2, r3);
    __m256i t4 = _mm256_unpacklo_epi32(r4, r5), t5 = _mm256_unpackhi_epi32(r4, r5);
    __m256i t6 = _mm256_unpacklo_epi32(r6, r7), t7 = _mm256_unpackhi_epi32(r6, r7);
    __m256i u0 = _mm256_unpacklo_epi64(t0, t2), u1 = _mm256_unpackhi_epi64(t0, t2);
    __m256i u2 = _mm256_unpacklo_epi64(t1, t3), u3 = _mm256_unpackhi_epi64(t1, t3);
    __m256i u4 = _mm256_unpacklo_epi64(t4, t6), u5 = _mm256_unpackhi_epi64(t4, t6);
    __m256i u6 = _mm256_unpacklo_epi64(t5, t7), u7 = _mm256_unpackhi_epi64(t5, t7);
    _mm256_storeu_si256((__m256i *)(void *)(dst + 0 * dst_stride), _mm256_permute2x128_si256(u0, u4, 0x20));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 1 * dst_stride), _mm256_permute2x128_si256(u1, u5, 0x20));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 2 * dst_stride), _mm256_permute2x128_si256(u2, u6, 0x20));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 3 * dst_stride), _mm256_permute2x128_si256(u3, u7, 0x20));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 4 * dst_stride), _mm256_permute2x128_si256(u0, u4, 0x31));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 5 * dst_stride), _mm256_permute2x128_si256(u1, u5, 0x31));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 6 * dst_stride), _mm256_permute2x128_si256(u2, u6, 0x31));
    _mm256_storeu_si256((__m256i *)(void *)(dst + 7 * dst_stride), _mm256_permute2x128_si256(u3, u7, 0x31));
}

static inline uint32_t rt_bf16_load_pair_u32(const uint16_t *p) {
    uint32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

/* Pack B panel [0..kc) x [0..nc) (nc <= 32) into [kc_pairs][32] of uint32_t
 * (each uint32_t is one (b[2*kp, j], b[2*kp+1, j]) bf16 pair, 64-byte aligned).
 * Odd K tail and columns j in [nc, 32) are zero-padded. */
static void rt_bf16_pack_b_nr32(const uint16_t * __restrict__ B_src, int64_t ldb,
                                uint32_t * __restrict__ dst,
                                int64_t kc, int64_t nc, bool trans_b) {
    const int64_t kc_pairs = (kc + 1) / 2;
    if (!trans_b) {
        int64_t kp = 0;
        const int64_t full_pairs = kc / 2;
        if (nc == 32) {
#if defined(__AVX512BW__)
            const __m512i plo = _mm512_loadu_si512((const void *)RT_BF16_PERM_LO);
            const __m512i phi = _mm512_loadu_si512((const void *)RT_BF16_PERM_HI);
            for (; kp < full_pairs; ++kp) {
                const uint16_t *r0 = B_src + (2 * kp) * ldb;
                const uint16_t *r1 = r0 + ldb;
                __m512i x = _mm512_loadu_si512((const void *)r0);
                __m512i y = _mm512_loadu_si512((const void *)r1);
                _mm512_store_si512((void *)(dst + kp * 32), _mm512_permutex2var_epi16(x, plo, y));
                _mm512_store_si512((void *)(dst + kp * 32 + 16), _mm512_permutex2var_epi16(x, phi, y));
            }
#else
            for (; kp < full_pairs; ++kp) {
                const uint16_t *r0 = B_src + (2 * kp) * ldb;
                const uint16_t *r1 = r0 + ldb;
                __m256i lo0 = _mm256_loadu_si256((const __m256i *)(const void *)r0);
                __m256i hi0 = _mm256_loadu_si256((const __m256i *)(const void *)(r0 + 16));
                __m256i lo1 = _mm256_loadu_si256((const __m256i *)(const void *)r1);
                __m256i hi1 = _mm256_loadu_si256((const __m256i *)(const void *)(r1 + 16));
                __m512i p0 = _mm512_or_si512(_mm512_cvtepu16_epi32(lo0),
                                             _mm512_slli_epi32(_mm512_cvtepu16_epi32(lo1), 16));
                __m512i p1 = _mm512_or_si512(_mm512_cvtepu16_epi32(hi0),
                                             _mm512_slli_epi32(_mm512_cvtepu16_epi32(hi1), 16));
                _mm512_store_si512((void *)(dst + kp * 32), p0);
                _mm512_store_si512((void *)(dst + kp * 32 + 16), p1);
            }
#endif
            if (kc & 1) {
                const uint16_t *r0 = B_src + (2 * full_pairs) * ldb;
                __m256i lo0 = _mm256_loadu_si256((const __m256i *)(const void *)r0);
                __m256i hi0 = _mm256_loadu_si256((const __m256i *)(const void *)(r0 + 16));
                _mm512_store_si512((void *)(dst + full_pairs * 32), _mm512_cvtepu16_epi32(lo0));
                _mm512_store_si512((void *)(dst + full_pairs * 32 + 16), _mm512_cvtepu16_epi32(hi0));
            }
        } else {
            for (; kp < full_pairs; ++kp) {
                const uint16_t *r0 = B_src + (2 * kp) * ldb;
                const uint16_t *r1 = r0 + ldb;
                uint32_t *d = dst + kp * 32;
                int64_t j = 0;
                if (nc >= 16) {
                    __m256i lo0 = _mm256_loadu_si256((const __m256i *)(const void *)r0);
                    __m256i lo1 = _mm256_loadu_si256((const __m256i *)(const void *)r1);
                    __m512i p0 = _mm512_or_si512(_mm512_cvtepu16_epi32(lo0),
                                                 _mm512_slli_epi32(_mm512_cvtepu16_epi32(lo1), 16));
                    _mm512_store_si512((void *)d, p0);
                    j = 16;
                }
                for (; j < nc; ++j) d[j] = (uint32_t)r0[j] | ((uint32_t)r1[j] << 16);
                for (; j < 32; ++j) d[j] = 0u;
            }
            if (kc & 1) {
                const uint16_t *r0 = B_src + (2 * full_pairs) * ldb;
                uint32_t *d = dst + full_pairs * 32;
                int64_t j = 0;
                for (; j < nc; ++j) d[j] = (uint32_t)r0[j];
                for (; j < 32; ++j) d[j] = 0u;
            }
        }
        return;
    }

    /* trans_b == true: B_src is [nc, kc] with row stride ldb; each row already has K-pairs contiguous. */
    const int64_t full_pairs = kc / 2;
    int64_t j = 0;
    for (; j + 8 <= nc; j += 8) {
        int64_t kp = 0;
        for (; kp + 8 <= full_pairs; kp += 8)
            rt_bf16_transpose8x8_u32(B_src + j * ldb + 2 * kp, ldb, dst + kp * 32 + j, 32);
        for (; kp < full_pairs; ++kp) {
            for (int r = 0; r < 8; ++r) {
                dst[kp * 32 + j + r] = rt_bf16_load_pair_u32(B_src + (j + r) * ldb + 2 * kp);
            }
        }
        if (kc & 1) {
            for (int r = 0; r < 8; ++r) {
                dst[full_pairs * 32 + j + r] = (uint32_t)B_src[(j + r) * ldb + 2 * full_pairs];
            }
        }
    }
    for (; j < nc; ++j) {
        const uint16_t *brow = B_src + j * ldb;
        for (int64_t kp = 0; kp < full_pairs; ++kp) {
            dst[kp * 32 + j] = rt_bf16_load_pair_u32(brow + 2 * kp);
        }
        if (kc & 1) {
            dst[full_pairs * 32 + j] = (uint32_t)brow[2 * full_pairs];
        }
    }
    if (nc < 32) {
        for (int64_t kp = 0; kp < kc_pairs; ++kp) {
            uint32_t *d = dst + kp * 32;
            for (int64_t jj = nc; jj < 32; ++jj) d[jj] = 0u;
        }
    }
}

/* Pack A micro-panel [0..mr) x [0..kc) into [kc_pairs][mr] of uint32_t (K-pairs contiguous per row). */
static void rt_bf16_pack_a_strip(const uint16_t * __restrict__ A_src, int64_t lda,
                                 uint32_t * __restrict__ dst,
                                 int64_t mr, int64_t kc, bool trans_a) {
    const int64_t full_pairs = kc / 2;
    if (!trans_a) {
        if (mr == 12 || mr == 8 || mr == 4) {
            int64_t kp = 0;
            for (; kp + 4 <= full_pairs; kp += 4) {
                for (int64_t b = 0; b < mr; b += 4) {
                    __m128 a = _mm_loadu_ps((const float *)(const void *)(A_src + (b + 0) * lda + 2 * kp));
                    __m128 c = _mm_loadu_ps((const float *)(const void *)(A_src + (b + 1) * lda + 2 * kp));
                    __m128 e = _mm_loadu_ps((const float *)(const void *)(A_src + (b + 2) * lda + 2 * kp));
                    __m128 g = _mm_loadu_ps((const float *)(const void *)(A_src + (b + 3) * lda + 2 * kp));
                    _MM_TRANSPOSE4_PS(a, c, e, g);
                    _mm_storeu_ps((float *)(void *)(dst + (kp + 0) * mr + b), a);
                    _mm_storeu_ps((float *)(void *)(dst + (kp + 1) * mr + b), c);
                    _mm_storeu_ps((float *)(void *)(dst + (kp + 2) * mr + b), e);
                    _mm_storeu_ps((float *)(void *)(dst + (kp + 3) * mr + b), g);
                }
            }
            for (; kp < full_pairs; ++kp) {
                for (int64_t i = 0; i < mr; ++i) {
                    dst[kp * mr + i] = rt_bf16_load_pair_u32(A_src + i * lda + 2 * kp);
                }
            }
            if (kc & 1) {
                for (int64_t i = 0; i < mr; ++i) {
                    dst[full_pairs * mr + i] = (uint32_t)A_src[i * lda + 2 * full_pairs];
                }
            }
            return;
        }
        for (int64_t i = 0; i < mr; ++i) {
            const uint16_t *arow = A_src + i * lda;
            uint32_t *d = dst + i;
            for (int64_t kp = 0; kp < full_pairs; ++kp) {
                d[kp * mr] = rt_bf16_load_pair_u32(arow + 2 * kp);
            }
            if (kc & 1) {
                d[full_pairs * mr] = (uint32_t)arow[2 * full_pairs];
            }
        }
    } else {
        /* trans_a == true: A_src is [kc, mr] with stride lda (M). */
        for (int64_t kp = 0; kp < full_pairs; ++kp) {
            const uint16_t *r0 = A_src + (2 * kp) * lda;
            const uint16_t *r1 = r0 + lda;
            uint32_t *d = dst + kp * mr;
            for (int64_t i = 0; i < mr; ++i) {
                d[i] = (uint32_t)r0[i] | ((uint32_t)r1[i] << 16);
            }
        }
        if (kc & 1) {
            const uint16_t *r0 = A_src + (2 * full_pairs) * lda;
            uint32_t *d = dst + full_pairs * mr;
            for (int64_t i = 0; i < mr; ++i) {
                d[i] = (uint32_t)r0[i];
            }
        }
    }
}

/* 12 x 32 AVX-512_BF16 register-blocked microkernel (24 ZMM accumulators, 0 spills). */
static RT_BF16_NOINLINE void rt_bf16_ukernel_12x32(const uint32_t * __restrict__ ap,
                                  const uint32_t * __restrict__ bp,
                                  float * __restrict__ acc, int64_t ld_acc,
                                  uint16_t * __restrict__ C, int64_t ldc,
                                  int64_t kc_pairs, int nc_valid,
                                  bool first_k, bool last_k) {
    __m512 c00, c01, c10, c11, c20, c21, c30, c31;
    __m512 c40, c41, c50, c51, c60, c61, c70, c71;
    __m512 c80, c81, c90, c91, cA0, cA1, cB0, cB1;
    if (first_k) {
        c00 = c01 = c10 = c11 = _mm512_setzero_ps();
        c20 = c21 = c30 = c31 = _mm512_setzero_ps();
        c40 = c41 = c50 = c51 = _mm512_setzero_ps();
        c60 = c61 = c70 = c71 = _mm512_setzero_ps();
        c80 = c81 = c90 = c91 = _mm512_setzero_ps();
        cA0 = cA1 = cB0 = cB1 = _mm512_setzero_ps();
    } else {
        c00 = _mm512_load_ps(acc +  0 * ld_acc); c01 = _mm512_load_ps(acc +  0 * ld_acc + 16);
        c10 = _mm512_load_ps(acc +  1 * ld_acc); c11 = _mm512_load_ps(acc +  1 * ld_acc + 16);
        c20 = _mm512_load_ps(acc +  2 * ld_acc); c21 = _mm512_load_ps(acc +  2 * ld_acc + 16);
        c30 = _mm512_load_ps(acc +  3 * ld_acc); c31 = _mm512_load_ps(acc +  3 * ld_acc + 16);
        c40 = _mm512_load_ps(acc +  4 * ld_acc); c41 = _mm512_load_ps(acc +  4 * ld_acc + 16);
        c50 = _mm512_load_ps(acc +  5 * ld_acc); c51 = _mm512_load_ps(acc +  5 * ld_acc + 16);
        c60 = _mm512_load_ps(acc +  6 * ld_acc); c61 = _mm512_load_ps(acc +  6 * ld_acc + 16);
        c70 = _mm512_load_ps(acc +  7 * ld_acc); c71 = _mm512_load_ps(acc +  7 * ld_acc + 16);
        c80 = _mm512_load_ps(acc +  8 * ld_acc); c81 = _mm512_load_ps(acc +  8 * ld_acc + 16);
        c90 = _mm512_load_ps(acc +  9 * ld_acc); c91 = _mm512_load_ps(acc +  9 * ld_acc + 16);
        cA0 = _mm512_load_ps(acc + 10 * ld_acc); cA1 = _mm512_load_ps(acc + 10 * ld_acc + 16);
        cB0 = _mm512_load_ps(acc + 11 * ld_acc); cB1 = _mm512_load_ps(acc + 11 * ld_acc + 16);
    }

#define RT_BF16_STEP_12x32(AP, BP) do { \
    __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(BP)); \
    __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)((BP) + 16)); \
    __m512bh a0 = (__m512bh)_mm512_set1_epi32((int)(AP)[0]); \
    c00 = _mm512_dpbf16_ps(c00, a0, b0); c01 = _mm512_dpbf16_ps(c01, a0, b1); \
    __m512bh a1 = (__m512bh)_mm512_set1_epi32((int)(AP)[1]); \
    c10 = _mm512_dpbf16_ps(c10, a1, b0); c11 = _mm512_dpbf16_ps(c11, a1, b1); \
    __m512bh a2 = (__m512bh)_mm512_set1_epi32((int)(AP)[2]); \
    c20 = _mm512_dpbf16_ps(c20, a2, b0); c21 = _mm512_dpbf16_ps(c21, a2, b1); \
    __m512bh a3 = (__m512bh)_mm512_set1_epi32((int)(AP)[3]); \
    c30 = _mm512_dpbf16_ps(c30, a3, b0); c31 = _mm512_dpbf16_ps(c31, a3, b1); \
    __m512bh a4 = (__m512bh)_mm512_set1_epi32((int)(AP)[4]); \
    c40 = _mm512_dpbf16_ps(c40, a4, b0); c41 = _mm512_dpbf16_ps(c41, a4, b1); \
    __m512bh a5 = (__m512bh)_mm512_set1_epi32((int)(AP)[5]); \
    c50 = _mm512_dpbf16_ps(c50, a5, b0); c51 = _mm512_dpbf16_ps(c51, a5, b1); \
    __m512bh a6 = (__m512bh)_mm512_set1_epi32((int)(AP)[6]); \
    c60 = _mm512_dpbf16_ps(c60, a6, b0); c61 = _mm512_dpbf16_ps(c61, a6, b1); \
    __m512bh a7 = (__m512bh)_mm512_set1_epi32((int)(AP)[7]); \
    c70 = _mm512_dpbf16_ps(c70, a7, b0); c71 = _mm512_dpbf16_ps(c71, a7, b1); \
    __m512bh a8 = (__m512bh)_mm512_set1_epi32((int)(AP)[8]); \
    c80 = _mm512_dpbf16_ps(c80, a8, b0); c81 = _mm512_dpbf16_ps(c81, a8, b1); \
    __m512bh a9 = (__m512bh)_mm512_set1_epi32((int)(AP)[9]); \
    c90 = _mm512_dpbf16_ps(c90, a9, b0); c91 = _mm512_dpbf16_ps(c91, a9, b1); \
    __m512bh aA = (__m512bh)_mm512_set1_epi32((int)(AP)[10]); \
    cA0 = _mm512_dpbf16_ps(cA0, aA, b0); cA1 = _mm512_dpbf16_ps(cA1, aA, b1); \
    __m512bh aB = (__m512bh)_mm512_set1_epi32((int)(AP)[11]); \
    cB0 = _mm512_dpbf16_ps(cB0, aB, b0); cB1 = _mm512_dpbf16_ps(cB1, aB, b1); \
} while (0)

    int64_t kp = 0;
    for (; kp + 4 <= kc_pairs; kp += 4) {
        RT_BF16_STEP_12x32(ap, bp);
        RT_BF16_STEP_12x32(ap + 12, bp + 32);
        RT_BF16_STEP_12x32(ap + 24, bp + 64);
        RT_BF16_STEP_12x32(ap + 36, bp + 96);
        ap += 48;
        bp += 128;
    }
    for (; kp < kc_pairs; ++kp) {
        RT_BF16_STEP_12x32(ap, bp);
        ap += 12;
        bp += 32;
    }
#undef RT_BF16_STEP_12x32

    if (last_k) {
        rt_bf16_store_row32(C +  0 * ldc, c00, c01, nc_valid);
        rt_bf16_store_row32(C +  1 * ldc, c10, c11, nc_valid);
        rt_bf16_store_row32(C +  2 * ldc, c20, c21, nc_valid);
        rt_bf16_store_row32(C +  3 * ldc, c30, c31, nc_valid);
        rt_bf16_store_row32(C +  4 * ldc, c40, c41, nc_valid);
        rt_bf16_store_row32(C +  5 * ldc, c50, c51, nc_valid);
        rt_bf16_store_row32(C +  6 * ldc, c60, c61, nc_valid);
        rt_bf16_store_row32(C +  7 * ldc, c70, c71, nc_valid);
        rt_bf16_store_row32(C +  8 * ldc, c80, c81, nc_valid);
        rt_bf16_store_row32(C +  9 * ldc, c90, c91, nc_valid);
        rt_bf16_store_row32(C + 10 * ldc, cA0, cA1, nc_valid);
        rt_bf16_store_row32(C + 11 * ldc, cB0, cB1, nc_valid);
    } else {
        _mm512_store_ps(acc +  0 * ld_acc, c00); _mm512_store_ps(acc +  0 * ld_acc + 16, c01);
        _mm512_store_ps(acc +  1 * ld_acc, c10); _mm512_store_ps(acc +  1 * ld_acc + 16, c11);
        _mm512_store_ps(acc +  2 * ld_acc, c20); _mm512_store_ps(acc +  2 * ld_acc + 16, c21);
        _mm512_store_ps(acc +  3 * ld_acc, c30); _mm512_store_ps(acc +  3 * ld_acc + 16, c31);
        _mm512_store_ps(acc +  4 * ld_acc, c40); _mm512_store_ps(acc +  4 * ld_acc + 16, c41);
        _mm512_store_ps(acc +  5 * ld_acc, c50); _mm512_store_ps(acc +  5 * ld_acc + 16, c51);
        _mm512_store_ps(acc +  6 * ld_acc, c60); _mm512_store_ps(acc +  6 * ld_acc + 16, c61);
        _mm512_store_ps(acc +  7 * ld_acc, c70); _mm512_store_ps(acc +  7 * ld_acc + 16, c71);
        _mm512_store_ps(acc +  8 * ld_acc, c80); _mm512_store_ps(acc +  8 * ld_acc + 16, c81);
        _mm512_store_ps(acc +  9 * ld_acc, c90); _mm512_store_ps(acc +  9 * ld_acc + 16, c91);
        _mm512_store_ps(acc + 10 * ld_acc, cA0); _mm512_store_ps(acc + 10 * ld_acc + 16, cA1);
        _mm512_store_ps(acc + 11 * ld_acc, cB0); _mm512_store_ps(acc + 11 * ld_acc + 16, cB1);
    }
}

/* 8 x 32 AVX-512_BF16 microkernel (used for M=8 shapes and M-tail remainders). */
static RT_BF16_NOINLINE void rt_bf16_ukernel_8x32(const uint32_t * __restrict__ ap,
                                 const uint32_t * __restrict__ bp,
                                 float * __restrict__ acc, int64_t ld_acc,
                                 uint16_t * __restrict__ C, int64_t ldc,
                                 int64_t kc_pairs, int nc_valid,
                                 bool first_k, bool last_k) {
    __m512 c00, c01, c10, c11, c20, c21, c30, c31;
    __m512 c40, c41, c50, c51, c60, c61, c70, c71;
    if (first_k) {
        c00 = c01 = c10 = c11 = _mm512_setzero_ps();
        c20 = c21 = c30 = c31 = _mm512_setzero_ps();
        c40 = c41 = c50 = c51 = _mm512_setzero_ps();
        c60 = c61 = c70 = c71 = _mm512_setzero_ps();
    } else {
        c00 = _mm512_load_ps(acc + 0 * ld_acc); c01 = _mm512_load_ps(acc + 0 * ld_acc + 16);
        c10 = _mm512_load_ps(acc + 1 * ld_acc); c11 = _mm512_load_ps(acc + 1 * ld_acc + 16);
        c20 = _mm512_load_ps(acc + 2 * ld_acc); c21 = _mm512_load_ps(acc + 2 * ld_acc + 16);
        c30 = _mm512_load_ps(acc + 3 * ld_acc); c31 = _mm512_load_ps(acc + 3 * ld_acc + 16);
        c40 = _mm512_load_ps(acc + 4 * ld_acc); c41 = _mm512_load_ps(acc + 4 * ld_acc + 16);
        c50 = _mm512_load_ps(acc + 5 * ld_acc); c51 = _mm512_load_ps(acc + 5 * ld_acc + 16);
        c60 = _mm512_load_ps(acc + 6 * ld_acc); c61 = _mm512_load_ps(acc + 6 * ld_acc + 16);
        c70 = _mm512_load_ps(acc + 7 * ld_acc); c71 = _mm512_load_ps(acc + 7 * ld_acc + 16);
    }

    for (int64_t kp = 0; kp < kc_pairs; ++kp) {
        __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(bp + kp * 32));
        __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(bp + kp * 32 + 16));
        const uint32_t *a = ap + kp * 8;
        __m512bh a0 = (__m512bh)_mm512_set1_epi32((int)a[0]);
        c00 = _mm512_dpbf16_ps(c00, a0, b0); c01 = _mm512_dpbf16_ps(c01, a0, b1);
        __m512bh a1 = (__m512bh)_mm512_set1_epi32((int)a[1]);
        c10 = _mm512_dpbf16_ps(c10, a1, b0); c11 = _mm512_dpbf16_ps(c11, a1, b1);
        __m512bh a2 = (__m512bh)_mm512_set1_epi32((int)a[2]);
        c20 = _mm512_dpbf16_ps(c20, a2, b0); c21 = _mm512_dpbf16_ps(c21, a2, b1);
        __m512bh a3 = (__m512bh)_mm512_set1_epi32((int)a[3]);
        c30 = _mm512_dpbf16_ps(c30, a3, b0); c31 = _mm512_dpbf16_ps(c31, a3, b1);
        __m512bh a4 = (__m512bh)_mm512_set1_epi32((int)a[4]);
        c40 = _mm512_dpbf16_ps(c40, a4, b0); c41 = _mm512_dpbf16_ps(c41, a4, b1);
        __m512bh a5 = (__m512bh)_mm512_set1_epi32((int)a[5]);
        c50 = _mm512_dpbf16_ps(c50, a5, b0); c51 = _mm512_dpbf16_ps(c51, a5, b1);
        __m512bh a6 = (__m512bh)_mm512_set1_epi32((int)a[6]);
        c60 = _mm512_dpbf16_ps(c60, a6, b0); c61 = _mm512_dpbf16_ps(c61, a6, b1);
        __m512bh a7 = (__m512bh)_mm512_set1_epi32((int)a[7]);
        c70 = _mm512_dpbf16_ps(c70, a7, b0); c71 = _mm512_dpbf16_ps(c71, a7, b1);
    }

    if (last_k) {
        rt_bf16_store_row32(C + 0 * ldc, c00, c01, nc_valid);
        rt_bf16_store_row32(C + 1 * ldc, c10, c11, nc_valid);
        rt_bf16_store_row32(C + 2 * ldc, c20, c21, nc_valid);
        rt_bf16_store_row32(C + 3 * ldc, c30, c31, nc_valid);
        rt_bf16_store_row32(C + 4 * ldc, c40, c41, nc_valid);
        rt_bf16_store_row32(C + 5 * ldc, c50, c51, nc_valid);
        rt_bf16_store_row32(C + 6 * ldc, c60, c61, nc_valid);
        rt_bf16_store_row32(C + 7 * ldc, c70, c71, nc_valid);
    } else {
        _mm512_store_ps(acc + 0 * ld_acc, c00); _mm512_store_ps(acc + 0 * ld_acc + 16, c01);
        _mm512_store_ps(acc + 1 * ld_acc, c10); _mm512_store_ps(acc + 1 * ld_acc + 16, c11);
        _mm512_store_ps(acc + 2 * ld_acc, c20); _mm512_store_ps(acc + 2 * ld_acc + 16, c21);
        _mm512_store_ps(acc + 3 * ld_acc, c30); _mm512_store_ps(acc + 3 * ld_acc + 16, c31);
        _mm512_store_ps(acc + 4 * ld_acc, c40); _mm512_store_ps(acc + 4 * ld_acc + 16, c41);
        _mm512_store_ps(acc + 5 * ld_acc, c50); _mm512_store_ps(acc + 5 * ld_acc + 16, c51);
        _mm512_store_ps(acc + 6 * ld_acc, c60); _mm512_store_ps(acc + 6 * ld_acc + 16, c61);
        _mm512_store_ps(acc + 7 * ld_acc, c70); _mm512_store_ps(acc + 7 * ld_acc + 16, c71);
    }
}

/* 4 x 32 AVX-512_BF16 microkernel. */
static void rt_bf16_ukernel_4x32(const uint32_t * __restrict__ ap,
                                 const uint32_t * __restrict__ bp,
                                 float * __restrict__ acc, int64_t ld_acc,
                                 uint16_t * __restrict__ C, int64_t ldc,
                                 int64_t kc_pairs, int nc_valid,
                                 bool first_k, bool last_k) {
    __m512 c00, c01, c10, c11, c20, c21, c30, c31;
    if (first_k) {
        c00 = c01 = c10 = c11 = _mm512_setzero_ps();
        c20 = c21 = c30 = c31 = _mm512_setzero_ps();
    } else {
        c00 = _mm512_load_ps(acc + 0 * ld_acc); c01 = _mm512_load_ps(acc + 0 * ld_acc + 16);
        c10 = _mm512_load_ps(acc + 1 * ld_acc); c11 = _mm512_load_ps(acc + 1 * ld_acc + 16);
        c20 = _mm512_load_ps(acc + 2 * ld_acc); c21 = _mm512_load_ps(acc + 2 * ld_acc + 16);
        c30 = _mm512_load_ps(acc + 3 * ld_acc); c31 = _mm512_load_ps(acc + 3 * ld_acc + 16);
    }

    for (int64_t kp = 0; kp < kc_pairs; ++kp) {
        __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(bp + kp * 32));
        __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(bp + kp * 32 + 16));
        const uint32_t *a = ap + kp * 4;
        __m512bh a0 = (__m512bh)_mm512_set1_epi32((int)a[0]);
        c00 = _mm512_dpbf16_ps(c00, a0, b0); c01 = _mm512_dpbf16_ps(c01, a0, b1);
        __m512bh a1 = (__m512bh)_mm512_set1_epi32((int)a[1]);
        c10 = _mm512_dpbf16_ps(c10, a1, b0); c11 = _mm512_dpbf16_ps(c11, a1, b1);
        __m512bh a2 = (__m512bh)_mm512_set1_epi32((int)a[2]);
        c20 = _mm512_dpbf16_ps(c20, a2, b0); c21 = _mm512_dpbf16_ps(c21, a2, b1);
        __m512bh a3 = (__m512bh)_mm512_set1_epi32((int)a[3]);
        c30 = _mm512_dpbf16_ps(c30, a3, b0); c31 = _mm512_dpbf16_ps(c31, a3, b1);
    }

    if (last_k) {
        rt_bf16_store_row32(C + 0 * ldc, c00, c01, nc_valid);
        rt_bf16_store_row32(C + 1 * ldc, c10, c11, nc_valid);
        rt_bf16_store_row32(C + 2 * ldc, c20, c21, nc_valid);
        rt_bf16_store_row32(C + 3 * ldc, c30, c31, nc_valid);
    } else {
        _mm512_store_ps(acc + 0 * ld_acc, c00); _mm512_store_ps(acc + 0 * ld_acc + 16, c01);
        _mm512_store_ps(acc + 1 * ld_acc, c10); _mm512_store_ps(acc + 1 * ld_acc + 16, c11);
        _mm512_store_ps(acc + 2 * ld_acc, c20); _mm512_store_ps(acc + 2 * ld_acc + 16, c21);
        _mm512_store_ps(acc + 3 * ld_acc, c30); _mm512_store_ps(acc + 3 * ld_acc + 16, c31);
    }
}

/* Generic 1..3 x 32 AVX-512_BF16 microkernel for small M tails. */
static void rt_bf16_ukernel_mx32(const uint32_t * __restrict__ ap,
                                 const uint32_t * __restrict__ bp,
                                 float * __restrict__ acc, int64_t ld_acc,
                                 uint16_t * __restrict__ C, int64_t ldc,
                                 int mr, int64_t kc_pairs, int nc_valid,
                                 bool first_k, bool last_k) {
    __m512 c0[3], c1[3];
    for (int r = 0; r < mr; ++r) {
        if (first_k) {
            c0[r] = _mm512_setzero_ps();
            c1[r] = _mm512_setzero_ps();
        } else {
            c0[r] = _mm512_load_ps(acc + r * ld_acc);
            c1[r] = _mm512_load_ps(acc + r * ld_acc + 16);
        }
    }
    for (int64_t kp = 0; kp < kc_pairs; ++kp) {
        __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(bp + kp * 32));
        __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(bp + kp * 32 + 16));
        const uint32_t *a = ap + kp * mr;
        for (int r = 0; r < mr; ++r) {
            __m512bh ar = (__m512bh)_mm512_set1_epi32((int)a[r]);
            c0[r] = _mm512_dpbf16_ps(c0[r], ar, b0);
            c1[r] = _mm512_dpbf16_ps(c1[r], ar, b1);
        }
    }
    if (last_k) {
        for (int r = 0; r < mr; ++r) {
            rt_bf16_store_row32(C + r * ldc, c0[r], c1[r], nc_valid);
        }
    } else {
        for (int r = 0; r < mr; ++r) {
            _mm512_store_ps(acc + r * ld_acc, c0[r]);
            _mm512_store_ps(acc + r * ld_acc + 16, c1[r]);
        }
    }
}

enum {
    SK_MC = 96,   /* 8 * 12 */
    SK_NC = 256,  /* 8 * 32 */
    SK_KC = 512,  /* 256 pairs */
    SK_NR = 32,
    BF16_MC = 264, /* 22 * 12: covers full 256-row 8T shards of M=2048 with 0 B repacking */
    BF16_NC = 256, /* 8 * 32: evenly divides 256/512/1024/4096 */
    BF16_KC = 512, /* 256 pairs: halves accC reload/store traffic vs KC=256 */
    BF16_NR = 32
};
_Static_assert(SK_MC == 96 && SK_NC == 256 && SK_KC == 512 && SK_NR == 32 &&
                   BF16_MC == 264 && BF16_NC == 256 && BF16_KC == 512 && BF16_NR == 32 &&
                   BF16_MC * BF16_NC == 67584, "BF16 blocking constants pinned to W9A leaves");

static inline void rt_bf16_ukernel_dispatch(const uint32_t *ap, const uint32_t *bp, float *acc,
                                            int64_t ld_acc, uint16_t *C, int64_t ldc, int64_t mr,
                                            int64_t kc_pairs, int nc_valid, bool first_k, bool last_k) {
    if (mr == 12) rt_bf16_ukernel_12x32(ap, bp, acc, ld_acc, C, ldc, kc_pairs, nc_valid, first_k, last_k);
    else if (mr == 8) rt_bf16_ukernel_8x32(ap, bp, acc, ld_acc, C, ldc, kc_pairs, nc_valid, first_k, last_k);
    else if (mr == 4) rt_bf16_ukernel_4x32(ap, bp, acc, ld_acc, C, ldc, kc_pairs, nc_valid, first_k, last_k);
    else rt_bf16_ukernel_mx32(ap, bp, acc, ld_acc, C, ldc, (int)mr, kc_pairs, nc_valid, first_k, last_k);
}

/* One aligned workspace per participating worker, owned by the operation.
 * Keeping the panels off stack also keeps small pthread stacks usable. */
union RtBf16GemmScratch {
    struct {
        _Alignas(64) uint32_t packA[SK_MC * (SK_KC / 2)];
        _Alignas(64) uint32_t packB[SK_NC * (SK_KC / 2)];
    } singlek;
    struct {
        _Alignas(64) uint32_t packA[BF16_MC * (BF16_KC / 2)];
        _Alignas(64) uint32_t packB[BF16_NC * (BF16_KC / 2)];
        _Alignas(64) float accC[BF16_MC * BF16_NC];
    } multik;
};

/* Number of workers rt_pool_run(pool, max_t, ...) will use (it initializes the pool first). */
static int rt_bf16_pool_workers(RtPool *pool, int max_t) {
    if (max_t <= 1) return 1;
    if (!pool->initialized) rt_pool_init(pool);
    return (int)bf16ffi_as_pool_workers(max_t, pool->nthreads, RT_POOL_MAX_THREADS);
}

/* Reserves per-worker scratch from the session workspace for the threads rt_pool_run can use.
 * Release with rt_bf16_ws_release(st, ptr, *owned). */
static RtBf16GemmScratch *rt_bf16_acquire_gemm_scratch(RtState *st, int max_t, bool *owned) {
    int nt = rt_bf16_pool_workers(&st->pool, max_t);
    return (RtBf16GemmScratch *)rt_bf16_ws_acquire(st, (size_t)nt * sizeof(RtBf16GemmScratch), owned);
}

/* Single-K-pass BF16 GEMM (K <= 512): packs each B macro-panel once across all
 * rows [m_start, m_end) and accumulates purely in ZMM registers (zero accC traffic). */
static void rt_cpu_bf16_gemm_tile_singlek(const uint16_t *A, const uint16_t *B, uint16_t *C,
                                          int64_t M, int64_t N, int64_t K,
                                          bool trans_a, bool trans_b,
                                          int64_t m_start, int64_t m_end,
                                          int64_t n_start, int64_t n_end,
                                          RtBf16GemmScratch *scratch) {
    const int64_t kc_pairs = (K + 1) / 2;
    uint32_t *packA = scratch->singlek.packA;
    uint32_t *packB = scratch->singlek.packB;

    for (int64_t jc = n_start; jc < n_end; jc += SK_NC) {
        const int64_t nc = (n_end - jc < SK_NC) ? (n_end - jc) : SK_NC;
        const int64_t n_panels = (nc + SK_NR - 1) / SK_NR;

        /* Pack B macro-panel once for all row blocks in [m_start, m_end). */
        for (int64_t np = 0; np < n_panels; ++np) {
            const int64_t j0 = jc + np * SK_NR;
            const int64_t jlen = (jc + nc - j0 < SK_NR) ? (jc + nc - j0) : SK_NR;
            const uint16_t *bsrc = trans_b ? (B + j0 * K) : (B + j0);
            const int64_t ldb = trans_b ? K : N;
            rt_bf16_pack_b_nr32(bsrc, ldb,
                                packB + np * (kc_pairs * SK_NR),
                                K, jlen, trans_b);
        }

        for (int64_t ic = m_start; ic < m_end; ic += SK_MC) {
            const int64_t mc = (m_end - ic < SK_MC) ? (m_end - ic) : SK_MC;
            int64_t a_off = 0;
            for (int64_t ir = 0; ir < mc; ) {
                int64_t mr = rt_bf16_pp_mr(mc - ir);
                const uint16_t *asrc = trans_a ? (A + (ic + ir)) : (A + (ic + ir) * K);
                const int64_t lda = trans_a ? M : K;
                rt_bf16_pack_a_strip(asrc, lda, packA + a_off, mr, K, trans_a);
                a_off += kc_pairs * mr;
                ir += mr;
            }
            for (int64_t np = 0; np < n_panels; ++np) {
                const int64_t j_rel = np * SK_NR;
                const int jlen = (int)((nc - j_rel < SK_NR) ? (nc - j_rel) : SK_NR);
                const uint32_t *bp = packB + np * (kc_pairs * SK_NR);
                int64_t ap_off = 0;
                for (int64_t ir = 0; ir < mc; ) {
                    int64_t mr = rt_bf16_pp_mr(mc - ir);
                    const uint32_t *ap = packA + ap_off;
                    uint16_t *c_ptr = C + (ic + ir) * N + (jc + j_rel);
                    rt_bf16_ukernel_dispatch(ap, bp, NULL, 0, c_ptr, N, mr, kc_pairs, jlen, true, true);
                    ap_off += kc_pairs * mr;
                    ir += mr;
                }
            }
        }
    }
}

/* Multi-K-block BF16 GEMM (K > 512): keeps FP32 accC hot in Genoa's 1 MiB L2
 * (MC=264, NC=256, KC=512 -> packA 264 KiB + packB 256 KiB + accC 264 KiB = 784 KiB). */
static void rt_cpu_bf16_gemm_tile_multik(const uint16_t *A, const uint16_t *B, uint16_t *C,
                                         int64_t M, int64_t N, int64_t K,
                                         bool trans_a, bool trans_b,
                                         int64_t m_start, int64_t m_end,
                                         int64_t n_start, int64_t n_end,
                                         RtBf16GemmScratch *scratch) {
    uint32_t *packA = scratch->multik.packA;
    uint32_t *packB = scratch->multik.packB;
    float *accC = scratch->multik.accC;

    for (int64_t jc = n_start; jc < n_end; jc += BF16_NC) {
        const int64_t nc = (n_end - jc < BF16_NC) ? (n_end - jc) : BF16_NC;
        const int64_t n_panels = (nc + BF16_NR - 1) / BF16_NR;
        for (int64_t ic = m_start; ic < m_end; ic += BF16_MC) {
            const int64_t mc = (m_end - ic < BF16_MC) ? (m_end - ic) : BF16_MC;
            for (int64_t pc = 0; pc < K; pc += BF16_KC) {
                const int64_t kc = (K - pc < BF16_KC) ? (K - pc) : BF16_KC;
                const int64_t kc_pairs = (kc + 1) / 2;
                const bool first_k = (pc == 0);
                const bool last_k  = (pc + kc >= K);

                for (int64_t np = 0; np < n_panels; ++np) {
                    const int64_t j0 = jc + np * BF16_NR;
                    const int64_t jlen = (jc + nc - j0 < BF16_NR) ? (jc + nc - j0) : BF16_NR;
                    const uint16_t *bsrc = trans_b ? (B + j0 * K + pc) : (B + pc * N + j0);
                    const int64_t ldb = trans_b ? K : N;
                    rt_bf16_pack_b_nr32(bsrc, ldb,
                                        packB + np * (kc_pairs * BF16_NR),
                                        kc, jlen, trans_b);
                }

                int64_t a_off = 0;
                for (int64_t ir = 0; ir < mc; ) {
                    int64_t mr = rt_bf16_pp_mr(mc - ir);
                    const uint16_t *asrc = trans_a ? (A + pc * M + (ic + ir)) : (A + (ic + ir) * K + pc);
                    const int64_t lda = trans_a ? M : K;
                    rt_bf16_pack_a_strip(asrc, lda, packA + a_off, mr, kc, trans_a);
                    a_off += kc_pairs * mr;
                    ir += mr;
                }

                for (int64_t np = 0; np < n_panels; ++np) {
                    const int64_t j_rel = np * BF16_NR;
                    const int jlen = (int)((nc - j_rel < BF16_NR) ? (nc - j_rel) : BF16_NR);
                    const uint32_t *bp = packB + np * (kc_pairs * BF16_NR);
                    int64_t ap_off = 0;
                    for (int64_t ir = 0; ir < mc; ) {
                        int64_t mr = rt_bf16_pp_mr(mc - ir);
                        const uint32_t *ap = packA + ap_off;
                        float *acc_ptr = accC + ir * BF16_NC + j_rel;
                        uint16_t *c_ptr = C + (ic + ir) * N + (jc + j_rel);
                        rt_bf16_ukernel_dispatch(ap, bp, acc_ptr, BF16_NC, c_ptr, N, mr, kc_pairs, jlen,
                                                 first_k, last_k);
                        ap_off += kc_pairs * mr;
                        ir += mr;
                    }
                }
            }
        }
    }
}

/* Cache-blocked AVX-512_BF16 GEMM over rows [m_start, m_end) and cols [n_start, n_end). */
static void rt_cpu_bf16_gemm_tile(const uint16_t *A, const uint16_t *B, uint16_t *C,
                                  int64_t M, int64_t N, int64_t K,
                                  bool trans_a, bool trans_b,
                                  int64_t m_start, int64_t m_end,
                                  int64_t n_start, int64_t n_end,
                                  RtBf16GemmScratch *scratch) {
    if (m_start >= m_end || n_start >= n_end) return;
    if (K <= 0) {
        for (int64_t i = m_start; i < m_end; ++i) {
            memset(C + i * N + n_start, 0, (size_t)(n_end - n_start) * sizeof(uint16_t));
        }
        return;
    }
    if (K <= SK_KC) {
        rt_cpu_bf16_gemm_tile_singlek(A, B, C, M, N, K, trans_a, trans_b,
                                      m_start, m_end, n_start, n_end, scratch);
    } else {
        rt_cpu_bf16_gemm_tile_multik(A, B, C, M, N, K, trans_a, trans_b,
                                     m_start, m_end, n_start, n_end, scratch);
    }
}

/* ---- Whole-matrix prepacked BF16 GEMM -------------------------------------------------------
 * rt_cpu_bf16_gemm_tile packs panels inside each worker's block loops: a row shard repacks its A
 * rows once per NC column block and every row shard packs all of B (every column shard packs all
 * of A). Here one pool run packs each panel exactly once into the session workspace (a worker's
 * own shard privately, the shared operand cooperatively), waits on one barrier, and then runs the
 * same microkernels over the packed panels. Shards, MC/NC/KC blocks, strip splits and FP32 accC
 * round trips match rt_gemm_pool_task + rt_cpu_bf16_gemm_tile, so every output accumulates the
 * same K-pair sequence and results are bit-identical to the tile path for any thread count.
 * Layout: the A strip starting at row r of K block p sits at pA + p*M*kcp + r*kcp_p (any strip
 * split tiles that range exactly); B panel (p, np) sits at pB + (p*npan + np)*kcp*32. */
#ifndef RT_BF16_PREPACK_MAX_BYTES
#define RT_BF16_PREPACK_MAX_BYTES ((size_t)64u << 20)
#endif
/* rt_gemm_run keeps smaller products on the single-pass tile path: there the extra barrier costs
 * more than the redundant packing saves. */
#ifndef RT_BF16_PREPACK_MIN_MACS
#define RT_BF16_PREPACK_MIN_MACS 268435456.0
#endif

/* Shared one-shot spin+futex barrier used by prepacked GEMM and fused A-convert WPack GEMM. */
typedef struct {
    _Alignas(64) _Atomic uint32_t arrived;
    _Alignas(64) _Atomic uint32_t gen;
    _Atomic uint32_t waiters;
} RtBf16Barrier;

static void rt_bf16_barrier_wait(RtBf16Barrier *b, int nt) {
    if (nt <= 1) return;
    if (atomic_fetch_add_explicit(&b->arrived, 1u, memory_order_acq_rel) == (uint32_t)nt - 1u) {
        atomic_store_explicit(&b->gen, 1u, memory_order_seq_cst);
        if (atomic_load_explicit(&b->waiters, memory_order_seq_cst) != 0u)
            rt_pool_futex_wake(&b->gen, INT_MAX);
        return;
    }
    for (int spin = 0; spin < 8192; ++spin) {
        if (atomic_load_explicit(&b->gen, memory_order_acquire) != 0u) return;
        rt_cpu_relax();
    }
    atomic_fetch_add_explicit(&b->waiters, 1u, memory_order_seq_cst);
    while (atomic_load_explicit(&b->gen, memory_order_seq_cst) == 0u)
        rt_pool_futex_wait(&b->gen, 0u);
    atomic_fetch_sub_explicit(&b->waiters, 1u, memory_order_relaxed);
}

typedef struct {
    const uint16_t *A, *B;
    uint16_t *C;
    int64_t M, N, K;
    bool trans_a, trans_b;
    bool col;                    /* shard 32-column units (all rows); otherwise shard rows */
    int64_t kc, kcp;             /* K block (BF16_KC, or all of K when K <= SK_KC) and its pairs */
    int64_t npcb, npan, ngrp;    /* K blocks, 32-column panels, 12-row A strip groups */
    uint32_t *pA, *pB;
    float *acc;                  /* per-worker BF16_MC x BF16_NC accumulators (multi-K only) */
    RtBf16Barrier bar;
} RtBf16PpCtx;

/* Shard of worker tid: rows [m0, m1) x columns [n0, n1), split exactly as rt_gemm_pool_task. */
static bool rt_bf16_pp_shard(const RtBf16PpCtx *c, int tid, int nt,
                             int64_t *m0, int64_t *m1, int64_t *n0, int64_t *n1) {
    RtBf16Shard sh = {0, 0, 0, 0};
    int64_t rc = bf16ffi_as_pp_shard(c->M, c->N, c->npan, c->col ? 1 : 0, tid, nt,
                                     (uint8_t *)&sh, (int64_t)sizeof(sh));
    if (rc < 0) return false;
    *m0 = sh.m0; *m1 = sh.m1; *n0 = sh.n0; *n1 = sh.n1;
    return rc == 1;
}

/* Packs the A strips of rows [r0, r1) (split into MC blocks, then 12/8/4/<4-row strips) of K block p. */
static void rt_bf16_pp_pack_a(const RtBf16PpCtx *c, int64_t r0, int64_t r1, int64_t p) {
    const int64_t pc = p * c->kc, kcb = (c->K - pc < c->kc) ? (c->K - pc) : c->kc, kcp = (kcb + 1) / 2;
    uint32_t *base = c->pA + p * c->M * c->kcp;
    for (int64_t ic = r0; ic < r1; ic += BF16_MC) {
        const int64_t ie = (r1 - ic < BF16_MC) ? r1 : ic + BF16_MC;
        for (int64_t r = ic; r < ie; ) {
            const int64_t mr = rt_bf16_pp_mr(ie - r);
            const uint16_t *src = c->trans_a ? (c->A + pc * c->M + r) : (c->A + r * c->K + pc);
            rt_bf16_pack_a_strip(src, c->trans_a ? c->M : c->K, base + r * kcp, mr, kcb, c->trans_a);
            r += mr;
        }
    }
}

/* Packs 32-column B panel np of K block p. */
static void rt_bf16_pp_pack_b(const RtBf16PpCtx *c, int64_t np, int64_t p) {
    const int64_t pc = p * c->kc, kcb = (c->K - pc < c->kc) ? (c->K - pc) : c->kc;
    const int64_t j0 = np * BF16_NR, jlen = (c->N - j0 < BF16_NR) ? (c->N - j0) : BF16_NR;
    const uint16_t *src = c->trans_b ? (c->B + j0 * c->K + pc) : (c->B + pc * c->N + j0);
    rt_bf16_pack_b_nr32(src, c->trans_b ? c->K : c->N, c->pB + (p * c->npan + np) * c->kcp * BF16_NR,
                        kcb, jlen, c->trans_b);
}

/* Runs the microkernels over one MC x NC block for every K block, reading only packed panels. */
static void rt_bf16_pp_block(const RtBf16PpCtx *c, float *acc, int64_t ic, int64_t mc,
                             int64_t jc, int64_t nc) {
    const int64_t np_n = (nc + BF16_NR - 1) / BF16_NR, pan0 = jc / BF16_NR;
    for (int64_t p = 0; p < c->npcb; ++p) {
        const int64_t pc = p * c->kc, kcb = (c->K - pc < c->kc) ? (c->K - pc) : c->kc;
        const int64_t kcp = (kcb + 1) / 2;
        const bool first_k = (p == 0), last_k = (p + 1 == c->npcb);
        const uint32_t *abase = c->pA + p * c->M * c->kcp;
        for (int64_t np = 0; np < np_n; ++np) {
            const int64_t j_rel = np * BF16_NR;
            const int jlen = (int)((nc - j_rel < BF16_NR) ? (nc - j_rel) : BF16_NR);
            const uint32_t *bp = c->pB + (p * c->npan + pan0 + np) * c->kcp * BF16_NR;
            for (int64_t ir = 0; ir < mc; ) {
                const int64_t mr = rt_bf16_pp_mr(mc - ir);
                const uint32_t *ap = abase + (ic + ir) * kcp;
                float *acc_ptr = acc ? acc + ir * BF16_NC + j_rel : NULL;
                uint16_t *c_ptr = c->C + (ic + ir) * c->N + (jc + j_rel);
                rt_bf16_ukernel_dispatch(ap, bp, acc_ptr, BF16_NC, c_ptr, c->N, mr, kcp, jlen, first_k, last_k);
                ir += mr;
            }
        }
    }
}

/* Worker: pack the own shard's operand privately plus a 1/nt share of the shared operand, wait for
 * every panel, then compute the shard. A row shard owns its A rows and shares B; a column shard
 * owns its B panels and shares A (packed in 12-row groups, which every MC block split preserves). */
static void rt_bf16_pp_task(void *ctx, int tid, int nt) {
    RtBf16PpCtx *c = (RtBf16PpCtx *)ctx;
    int64_t m0, m1, n0, n1;
    const bool live = rt_bf16_pp_shard(c, tid, nt, &m0, &m1, &n0, &n1);
    if (c->col) {
        for (int64_t np = live ? n0 / BF16_NR : 0, e = live ? (n1 + BF16_NR - 1) / BF16_NR : 0; np < e; ++np)
            for (int64_t p = 0; p < c->npcb; ++p) rt_bf16_pp_pack_b(c, np, p);
        RtBf16Range wr = {0, 0};
        if (bf16ffi_as_work_range(c->ngrp * c->npcb, tid, nt, (uint8_t *)&wr, (int64_t)sizeof(wr)) == 0) {
            for (int64_t i = wr.r0; i < wr.r1; ++i) {
                const int64_t g = i / c->npcb, r0 = g * 12;
                rt_bf16_pp_pack_a(c, r0, (r0 + 12 < c->M) ? r0 + 12 : c->M, i % c->npcb);
            }
        }
    } else {
        if (live)
            for (int64_t p = 0; p < c->npcb; ++p) rt_bf16_pp_pack_a(c, m0, m1, p);
        RtBf16Range wr = {0, 0};
        if (bf16ffi_as_work_range(c->npan * c->npcb, tid, nt, (uint8_t *)&wr, (int64_t)sizeof(wr)) == 0) {
            for (int64_t i = wr.r0; i < wr.r1; ++i)
                rt_bf16_pp_pack_b(c, i / c->npcb, i % c->npcb);
        }
    }
    rt_bf16_barrier_wait(&c->bar, nt);
    if (!live) return;
    float *acc = (c->npcb > 1) ? c->acc + (size_t)tid * (BF16_MC * BF16_NC) : NULL;
    for (int64_t jc = n0; jc < n1; jc += BF16_NC) {
        const int64_t nc = (n1 - jc < BF16_NC) ? (n1 - jc) : BF16_NC;
        for (int64_t ic = m0; ic < m1; ic += BF16_MC)
            rt_bf16_pp_block(c, acc, ic, (m1 - ic < BF16_MC) ? (m1 - ic) : BF16_MC, jc, nc);
    }
}

/* Pack a 64-column B panel [0..K) x [j0..j0+nc) (nc <= 64, K even) into contiguous
 * [K/2][64] uint32_t (256 sequential bytes per K-pair, 64-byte aligned, zero-padded past nc). */
static void rt_bf16_pack_b_nr64(const uint16_t * __restrict__ B_src, int64_t ldb,
                                uint32_t * __restrict__ dst,
                                int64_t K, int64_t nc, bool trans_b) {
    const int64_t kcp = K / 2;
    if (!trans_b && nc == 64) {
#if defined(__AVX512BW__)
        const __m512i plo = _mm512_loadu_si512((const void *)RT_BF16_PERM_LO);
        const __m512i phi = _mm512_loadu_si512((const void *)RT_BF16_PERM_HI);
        for (int64_t kp = 0; kp < kcp; ++kp) {
            const uint16_t *r0 = B_src + (2 * kp) * ldb;
            const uint16_t *r1 = r0 + ldb;
            __m512i x0 = _mm512_loadu_si512((const void *)r0);
            __m512i y0 = _mm512_loadu_si512((const void *)r1);
            __m512i x1 = _mm512_loadu_si512((const void *)(r0 + 32));
            __m512i y1 = _mm512_loadu_si512((const void *)(r1 + 32));
            uint32_t *d = dst + kp * 64;
            _mm512_store_si512((void *)(d +  0), _mm512_permutex2var_epi16(x0, plo, y0));
            _mm512_store_si512((void *)(d + 16), _mm512_permutex2var_epi16(x0, phi, y0));
            _mm512_store_si512((void *)(d + 32), _mm512_permutex2var_epi16(x1, plo, y1));
            _mm512_store_si512((void *)(d + 48), _mm512_permutex2var_epi16(x1, phi, y1));
        }
        return;
#endif
    }
    if (!trans_b) {
        for (int64_t kp = 0; kp < kcp; ++kp) {
            const uint16_t *r0 = B_src + (2 * kp) * ldb;
            const uint16_t *r1 = r0 + ldb;
            uint32_t *d = dst + kp * 64;
            int64_t j = 0;
            for (; j + 16 <= nc; j += 16) {
                __m256i lo0 = _mm256_loadu_si256((const __m256i *)(const void *)(r0 + j));
                __m256i lo1 = _mm256_loadu_si256((const __m256i *)(const void *)(r1 + j));
                _mm512_store_si512((void *)(d + j),
                    _mm512_or_si512(_mm512_cvtepu16_epi32(lo0),
                                    _mm512_slli_epi32(_mm512_cvtepu16_epi32(lo1), 16)));
            }
            for (; j < nc; ++j) d[j] = (uint32_t)r0[j] | ((uint32_t)r1[j] << 16);
            for (; j < 64; ++j) d[j] = 0u;
        }
        return;
    }
    /* trans_b == true: B_src is [nc, K] with stride ldb; transpose 8x8 K-pairs into stride-64 dst. */
    int64_t j = 0;
    for (; j + 8 <= nc; j += 8) {
        int64_t kp = 0;
        for (; kp + 8 <= kcp; kp += 8)
            rt_bf16_transpose8x8_u32(B_src + j * ldb + 2 * kp, ldb, dst + kp * 64 + j, 64);
        for (; kp < kcp; ++kp)
            for (int r = 0; r < 8; ++r)
                dst[kp * 64 + j + r] = rt_bf16_load_pair_u32(B_src + (j + r) * ldb + 2 * kp);
    }
    for (; j < nc; ++j) {
        const uint16_t *brow = B_src + j * ldb;
        for (int64_t kp = 0; kp < kcp; ++kp)
            dst[kp * 64 + j] = rt_bf16_load_pair_u32(brow + 2 * kp);
    }
    if (nc < 64) {
        for (int64_t kp = 0; kp < kcp; ++kp) {
            uint32_t *d = dst + kp * 64;
            for (int64_t jj = nc; jj < 64; ++jj) d[jj] = 0u;
        }
    }
}

/* 6 x 64 direct-A AVX-512_BF16 microkernel over one contiguous 64-column packed B panel
 * ([kcp][64] uint32_t). Reads A rows directly (no packA) and accumulates the full K dimension
 * in 24 ZMM registers (no accC), producing bit-identical results to rt_cpu_bf16_gemm_tile. */
static RT_BF16_NOINLINE void rt_bf16_ukernel_6x64_directa(const uint16_t * __restrict__ A, int64_t lda,
                                                          const uint32_t * __restrict__ bp,
                                                          uint16_t * __restrict__ C, int64_t ldc,
                                                          int64_t kcp, int nc_valid) {
    __m512 c00 = _mm512_setzero_ps(), c01 = _mm512_setzero_ps(), c02 = _mm512_setzero_ps(), c03 = _mm512_setzero_ps();
    __m512 c10 = _mm512_setzero_ps(), c11 = _mm512_setzero_ps(), c12 = _mm512_setzero_ps(), c13 = _mm512_setzero_ps();
    __m512 c20 = _mm512_setzero_ps(), c21 = _mm512_setzero_ps(), c22 = _mm512_setzero_ps(), c23 = _mm512_setzero_ps();
    __m512 c30 = _mm512_setzero_ps(), c31 = _mm512_setzero_ps(), c32 = _mm512_setzero_ps(), c33 = _mm512_setzero_ps();
    __m512 c40 = _mm512_setzero_ps(), c41 = _mm512_setzero_ps(), c42 = _mm512_setzero_ps(), c43 = _mm512_setzero_ps();
    __m512 c50 = _mm512_setzero_ps(), c51 = _mm512_setzero_ps(), c52 = _mm512_setzero_ps(), c53 = _mm512_setzero_ps();
    const uint16_t *a0 = A, *a1 = a0 + lda, *a2 = a1 + lda, *a3 = a2 + lda, *a4 = a3 + lda, *a5 = a4 + lda;

#define RT_BF16_STEP_6x64_DA(KOFF, BP) do { \
    __m512bh b00 = (__m512bh)_mm512_load_si512((const void *)((BP) +  0)); \
    __m512bh b01 = (__m512bh)_mm512_load_si512((const void *)((BP) + 16)); \
    __m512bh b10 = (__m512bh)_mm512_load_si512((const void *)((BP) + 32)); \
    __m512bh b11 = (__m512bh)_mm512_load_si512((const void *)((BP) + 48)); \
    __m512bh v0 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a0 + (KOFF))); \
    c00 = _mm512_dpbf16_ps(c00, v0, b00); c01 = _mm512_dpbf16_ps(c01, v0, b01); \
    c02 = _mm512_dpbf16_ps(c02, v0, b10); c03 = _mm512_dpbf16_ps(c03, v0, b11); \
    __m512bh v1 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a1 + (KOFF))); \
    c10 = _mm512_dpbf16_ps(c10, v1, b00); c11 = _mm512_dpbf16_ps(c11, v1, b01); \
    c12 = _mm512_dpbf16_ps(c12, v1, b10); c13 = _mm512_dpbf16_ps(c13, v1, b11); \
    __m512bh v2 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a2 + (KOFF))); \
    c20 = _mm512_dpbf16_ps(c20, v2, b00); c21 = _mm512_dpbf16_ps(c21, v2, b01); \
    c22 = _mm512_dpbf16_ps(c22, v2, b10); c23 = _mm512_dpbf16_ps(c23, v2, b11); \
    __m512bh v3 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a3 + (KOFF))); \
    c30 = _mm512_dpbf16_ps(c30, v3, b00); c31 = _mm512_dpbf16_ps(c31, v3, b01); \
    c32 = _mm512_dpbf16_ps(c32, v3, b10); c33 = _mm512_dpbf16_ps(c33, v3, b11); \
    __m512bh v4 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a4 + (KOFF))); \
    c40 = _mm512_dpbf16_ps(c40, v4, b00); c41 = _mm512_dpbf16_ps(c41, v4, b01); \
    c42 = _mm512_dpbf16_ps(c42, v4, b10); c43 = _mm512_dpbf16_ps(c43, v4, b11); \
    __m512bh v5 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a5 + (KOFF))); \
    c50 = _mm512_dpbf16_ps(c50, v5, b00); c51 = _mm512_dpbf16_ps(c51, v5, b01); \
    c52 = _mm512_dpbf16_ps(c52, v5, b10); c53 = _mm512_dpbf16_ps(c53, v5, b11); \
} while (0)

    int64_t kp = 0;
    const int64_t kmain = kcp > 8 ? kcp - 8 : 0;
    for (; kp + 4 <= kmain; kp += 4) {
        _mm_prefetch((const char *)(bp + 384), _MM_HINT_T0);
        _mm_prefetch((const char *)(bp + 400), _MM_HINT_T0);
        _mm_prefetch((const char *)(bp + 416), _MM_HINT_T0);
        _mm_prefetch((const char *)(bp + 432), _MM_HINT_T0);
        RT_BF16_STEP_6x64_DA(2 * kp + 0, bp);
        RT_BF16_STEP_6x64_DA(2 * kp + 2, bp + 64);
        RT_BF16_STEP_6x64_DA(2 * kp + 4, bp + 128);
        RT_BF16_STEP_6x64_DA(2 * kp + 6, bp + 192);
        bp += 256;
    }
    for (; kp < kcp; ++kp) {
        RT_BF16_STEP_6x64_DA(2 * kp, bp);
        bp += 64;
    }
#undef RT_BF16_STEP_6x64_DA

    const int nc0 = nc_valid >= 32 ? 32 : nc_valid;
    const int nc1 = nc_valid > 32 ? nc_valid - 32 : 0;
    rt_bf16_store_row32(C + 0 * ldc, c00, c01, nc0); if (nc1) rt_bf16_store_row32(C + 0 * ldc + 32, c02, c03, nc1);
    rt_bf16_store_row32(C + 1 * ldc, c10, c11, nc0); if (nc1) rt_bf16_store_row32(C + 1 * ldc + 32, c12, c13, nc1);
    rt_bf16_store_row32(C + 2 * ldc, c20, c21, nc0); if (nc1) rt_bf16_store_row32(C + 2 * ldc + 32, c22, c23, nc1);
    rt_bf16_store_row32(C + 3 * ldc, c30, c31, nc0); if (nc1) rt_bf16_store_row32(C + 3 * ldc + 32, c32, c33, nc1);
    rt_bf16_store_row32(C + 4 * ldc, c40, c41, nc0); if (nc1) rt_bf16_store_row32(C + 4 * ldc + 32, c42, c43, nc1);
    rt_bf16_store_row32(C + 5 * ldc, c50, c51, nc0); if (nc1) rt_bf16_store_row32(C + 5 * ldc + 32, c52, c53, nc1);
}

/* M-tail (1..5 x 64) direct-A microkernel over one contiguous 64-column packed B panel. */
static RT_BF16_NOINLINE void rt_bf16_ukernel_mx64_directa(const uint16_t * __restrict__ A, int64_t lda,
                                                          const uint32_t * __restrict__ bp,
                                                          uint16_t * __restrict__ C, int64_t ldc,
                                                          int mr, int64_t kcp, int nc_valid) {
    __m512 c0[5], c1[5], c2[5], c3[5];
    for (int r = 0; r < mr; ++r)
        c0[r] = c1[r] = c2[r] = c3[r] = _mm512_setzero_ps();
    for (int64_t kp = 0; kp < kcp; ++kp) {
        const uint32_t *b = bp + kp * 64;
        __m512bh b00 = (__m512bh)_mm512_load_si512((const void *)(b +  0));
        __m512bh b01 = (__m512bh)_mm512_load_si512((const void *)(b + 16));
        __m512bh b10 = (__m512bh)_mm512_load_si512((const void *)(b + 32));
        __m512bh b11 = (__m512bh)_mm512_load_si512((const void *)(b + 48));
        for (int r = 0; r < mr; ++r) {
            __m512bh vr = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(A + r * lda + 2 * kp));
            c0[r] = _mm512_dpbf16_ps(c0[r], vr, b00);
            c1[r] = _mm512_dpbf16_ps(c1[r], vr, b01);
            c2[r] = _mm512_dpbf16_ps(c2[r], vr, b10);
            c3[r] = _mm512_dpbf16_ps(c3[r], vr, b11);
        }
    }
    const int nc0 = nc_valid >= 32 ? 32 : nc_valid;
    const int nc1 = nc_valid > 32 ? nc_valid - 32 : 0;
    for (int r = 0; r < mr; ++r) {
        rt_bf16_store_row32(C + r * ldc, c0[r], c1[r], nc0);
        if (nc1) rt_bf16_store_row32(C + r * ldc + 32, c2[r], c3[r], nc1);
    }
}

/* Maps active IEEE-754 rounding mode for Direct-A positive-cost planning (0=RNE, 1=UP, 2=DOWN/TZ).
 * Reads SSE MXCSR directly on x86-64/SSE so SSE double arithmetic stays exact even when x87 FCW differs. */
static inline int64_t rt_bf16_fenv_rm(void) {
#if defined(__x86_64__) || defined(__SSE__)
    unsigned int mxcsr = 0;
    __asm__ volatile("stmxcsr %0" : "=m"(mxcsr));
    unsigned int rc = (mxcsr >> 13) & 3u; /* 0=RN, 1=RD, 2=RU, 3=RZ */
    return rc == 0u ? 0 : (rc == 2u ? 1 : 2);
#else
    int r = fegetround();
    if (r == FE_TONEAREST) return 0;
    if (r == FE_UPWARD) return 1;
    return 2;
#endif
}

/* Direct-A prepacked worker: cooperatively packs contiguous 64-col B panels (zero-barrier when tr == 1),
 * then computes a 2D (tr x tc) shard in L2-sized panel blocks in exact ascending-K vdpbf16ps order. */
static void rt_bf16_pp_directa_task(void *ctx, int tid, int nt) {
    RtBf16PpCtx *c = (RtBf16PpCtx *)ctx;
    const int64_t pstride = c->kcp * 64;
    RtBf16DirectaPlan pl = {0};
    int64_t live = bf16ffi_as_pp_directa_plan(c->M, c->N, c->K, c->npan, c->col ? 1 : 0, tid, nt,
                                              rt_bf16_fenv_rm(), (uint8_t *)&pl, (int64_t)sizeof(pl));
    if (live < 0) return;
    for (int64_t np = pl.pack_p0; np < pl.pack_p1; ++np) {
        const int64_t j0 = np * 64;
        const int64_t jlen = (c->N - j0 < 64) ? (c->N - j0) : 64;
        const uint16_t *bsrc = c->trans_b ? (c->B + j0 * c->K) : (c->B + j0);
        rt_bf16_pack_b_nr64(bsrc, c->trans_b ? c->K : c->N, c->pB + np * pstride, c->K, jlen, c->trans_b);
    }
    if (pl.need_barrier) rt_bf16_barrier_wait(&c->bar, nt);
    if (!live) return;
    for (int64_t pb = pl.p0; pb < pl.p1; pb += pl.np_blk) {
        const int64_t pe = (pl.p1 - pb < pl.np_blk) ? pl.p1 : (pb + pl.np_blk);
        int64_t r = pl.m0;
        for (; r + 6 <= pl.m1; r += 6) {
            const uint16_t *ar = c->A + r * c->K;
            uint16_t *cr = c->C + r * c->N;
            for (int64_t np = pb; np < pe; ++np) {
                const int64_t j0 = np * 64;
                const int nc = (int)((c->N - j0 < 64) ? (c->N - j0) : 64);
                rt_bf16_ukernel_6x64_directa(ar, c->K, c->pB + np * pstride, cr + j0, c->N, c->kcp, nc);
            }
        }
        if (r < pl.m1) {
            const uint16_t *ar = c->A + r * c->K;
            uint16_t *cr = c->C + r * c->N;
            const int mr = (int)(pl.m1 - r);
            for (int64_t np = pb; np < pe; ++np) {
                const int64_t j0 = np * 64;
                const int nc = (int)((c->N - j0 < 64) ? (c->N - j0) : 64);
                rt_bf16_ukernel_mx64_directa(ar, c->K, c->pB + np * pstride, cr + j0, c->N, mr, c->kcp, nc);
            }
        }
    }
}

/* Prepacked GEMM over all of C with up to max_t workers (col: column shards). Returns 1 when done and
 * 0 when the shape is not eligible or the panel workspace cannot be allocated: the caller then keeps
 * the per-worker tile path, whose scratch is far smaller, so an OOM here is never a GEMM error. */
static int rt_cpu_bf16_gemm_prepacked(RtState *st, const uint16_t *A, const uint16_t *B, uint16_t *C,
                                      int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b,
                                      bool col, int max_t) {
    if (M < 2 || N < 1 || K < 1) return 0;
    const int nt = rt_bf16_pool_workers(&st->pool, max_t);
    RtBf16PpSetup s = {0};
    int64_t mode = bf16ffi_as_pp_setup(M, N, K, trans_a ? 1 : 0, nt, (int64_t)RT_BF16_PREPACK_MAX_BYTES,
                                       (uint8_t *)&s, (int64_t)sizeof(s));
    if (mode <= 0) return 0;
    bool owned = false;
    uint8_t *ws = (uint8_t *)rt_bf16_ws_acquire(st, (size_t)s.total_bytes, &owned);
    if (!ws) return 0;
    RtBf16PpCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.A = A; ctx.B = B; ctx.C = C; ctx.M = M; ctx.N = N; ctx.K = K;
    ctx.trans_a = trans_a; ctx.trans_b = trans_b; ctx.col = col;
    ctx.kc = s.kc; ctx.kcp = s.kcp; ctx.npcb = s.npcb; ctx.npan = s.npan; ctx.ngrp = s.ngrp;
    if (mode == 1) {
        ctx.pB = (uint32_t *)ws;
        rt_pool_run(&st->pool, nt, rt_bf16_pp_directa_task, &ctx);
    } else {
        ctx.pA = (uint32_t *)ws;
        ctx.pB = (uint32_t *)(ws + (size_t)s.a_bytes);
        ctx.acc = s.acc_bytes > 0 ? (float *)(ws + (size_t)s.a_bytes + (size_t)s.b_bytes) : NULL;
        rt_pool_run(&st->pool, nt, rt_bf16_pp_task, &ctx);
    }
    rt_bf16_ws_release(st, ws, owned);
    return 1;
}

/* Dedicated M == 1 AVX-512_BF16 GEMV over column slice [n0, n1).
 * For !trans_b: streams B row pairs without packing, bit-exact with rt_cpu_bf16_gemm_tile.
 * For trans_b: streams contiguous B[j, 0..K-1] 32 bf16 elements per vdpbf16ps, 8 rows at a time. */
static void rt_cpu_bf16_gemv_nrange(const uint16_t * __restrict__ A,
                                    const uint16_t * __restrict__ B,
                                    uint16_t * __restrict__ C,
                                    int64_t N, int64_t K, bool trans_b,
                                    int64_t n0, int64_t n1) {
    if (n0 >= n1) return;
    if (K <= 0) {
        memset(C + n0, 0, (size_t)(n1 - n0) * sizeof(uint16_t));
        return;
    }
    if (!trans_b) {
        const int64_t full_pairs = K / 2;
        const int64_t nlen = n1 - n0;
#if defined(__AVX512BW__)
        /* For wide column slices with deep K, stream B row-by-row (sequential memory
         * access, 0 TLB/row-buffer thrashing) into an L1-resident f32 accumulator.
         * Performs the exact same vdpbf16ps K-pair sequence per column -> bit-identical. */
        if (nlen >= 128 && K >= 128) {
            enum { GEMV_NBLK = 4096 };
            _Alignas(64) float acc[GEMV_NBLK];
            const __m512i plo = _mm512_loadu_si512((const void *)RT_BF16_PERM_LO);
            const __m512i phi = _mm512_loadu_si512((const void *)RT_BF16_PERM_HI);
            for (int64_t j0 = n0; j0 < n1; j0 += GEMV_NBLK) {
                int64_t nb = (n1 - j0 < GEMV_NBLK) ? (n1 - j0) : GEMV_NBLK;
                int64_t nb32 = nb & ~31LL;
                int64_t nb_tail = nb - nb32;
                if (nb32 > 0) {
                    memset(acc, 0, (size_t)nb32 * sizeof(float));
                    int64_t kp = 0;
                    for (; kp + 2 <= full_pairs; kp += 2) {
                        __m512bh va0 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(A + 2 * kp));
                        __m512bh va1 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(A + 2 * kp + 2));
                        const uint16_t *r0 = B + (2 * kp + 0) * N + j0;
                        const uint16_t *r1 = r0 + N;
                        const uint16_t *r2 = r1 + N;
                        const uint16_t *r3 = r2 + N;
                        for (int64_t j = 0; j < nb32; j += 32) {
                            __m512 a0 = _mm512_load_ps(acc + j);
                            __m512 a1 = _mm512_load_ps(acc + j + 16);
                            __m512i x0 = _mm512_loadu_si512((const void *)(r0 + j));
                            __m512i y0 = _mm512_loadu_si512((const void *)(r1 + j));
                            a0 = _mm512_dpbf16_ps(a0, va0, (__m512bh)_mm512_permutex2var_epi16(x0, plo, y0));
                            a1 = _mm512_dpbf16_ps(a1, va0, (__m512bh)_mm512_permutex2var_epi16(x0, phi, y0));
                            __m512i x1 = _mm512_loadu_si512((const void *)(r2 + j));
                            __m512i y1 = _mm512_loadu_si512((const void *)(r3 + j));
                            a0 = _mm512_dpbf16_ps(a0, va1, (__m512bh)_mm512_permutex2var_epi16(x1, plo, y1));
                            a1 = _mm512_dpbf16_ps(a1, va1, (__m512bh)_mm512_permutex2var_epi16(x1, phi, y1));
                            _mm512_store_ps(acc + j, a0);
                            _mm512_store_ps(acc + j + 16, a1);
                        }
                    }
                    if (kp < full_pairs) {
                        __m512bh va0 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(A + 2 * kp));
                        const uint16_t *r0 = B + (2 * kp) * N + j0;
                        const uint16_t *r1 = r0 + N;
                        for (int64_t j = 0; j < nb32; j += 32) {
                            __m512 a0 = _mm512_load_ps(acc + j);
                            __m512 a1 = _mm512_load_ps(acc + j + 16);
                            __m512i x0 = _mm512_loadu_si512((const void *)(r0 + j));
                            __m512i y0 = _mm512_loadu_si512((const void *)(r1 + j));
                            a0 = _mm512_dpbf16_ps(a0, va0, (__m512bh)_mm512_permutex2var_epi16(x0, plo, y0));
                            a1 = _mm512_dpbf16_ps(a1, va0, (__m512bh)_mm512_permutex2var_epi16(x0, phi, y0));
                            _mm512_store_ps(acc + j, a0);
                            _mm512_store_ps(acc + j + 16, a1);
                        }
                    }
                    if (K & 1) {
                        __m512bh va = (__m512bh)_mm512_set1_epi32((int)(uint32_t)A[K - 1]);
                        const uint16_t *r0 = B + (K - 1) * N + j0;
                        for (int64_t j = 0; j < nb32; j += 32) {
                            __m512 a0 = _mm512_load_ps(acc + j);
                            __m512 a1 = _mm512_load_ps(acc + j + 16);
                            a0 = _mm512_dpbf16_ps(a0, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(r0 + j))));
                            a1 = _mm512_dpbf16_ps(a1, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(r0 + j + 16))));
                            _mm512_store_ps(acc + j, a0);
                            _mm512_store_ps(acc + j + 16, a1);
                        }
                    }
                    for (int64_t j = 0; j < nb32; j += 32) {
                        _mm512_storeu_si512((void *)(C + j0 + j),
                            (__m512i)_mm512_cvtne2ps_pbh(_mm512_load_ps(acc + j + 16), _mm512_load_ps(acc + j)));
                    }
                }
                if (nb_tail > 0) {
                    int64_t jt = j0 + nb32;
                    for (; jt + 16 <= j0 + nb; jt += 16) {
                        __m512 r0 = _mm512_setzero_ps();
                        for (int64_t kp = 0; kp < full_pairs; ++kp) {
                            __m512bh va = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(A + 2 * kp));
                            const uint16_t *b0 = B + (2 * kp) * N + jt;
                            const uint16_t *b1 = b0 + N;
                            __m512bh vb0 = (__m512bh)_mm512_or_si512(
                                _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)b0)),
                                _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)b1)), 16));
                            r0 = _mm512_dpbf16_ps(r0, va, vb0);
                        }
                        if (K & 1) {
                            __m512bh va = (__m512bh)_mm512_set1_epi32((int)(uint32_t)A[K - 1]);
                            r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(B + (K - 1) * N + jt))));
                        }
                        _mm256_storeu_si256((__m256i *)(void *)(C + jt), (__m256i)_mm512_cvtneps_pbh(r0));
                    }
                    if (jt < j0 + nb) {
                        int rem = (int)(j0 + nb - jt);
                        __m512 r0 = _mm512_setzero_ps();
                        _Alignas(64) uint32_t bp_tail[16];
                        memset(bp_tail, 0, sizeof(bp_tail));
                        for (int64_t kp = 0; kp < full_pairs; ++kp) {
                            __m512bh va = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(A + 2 * kp));
                            const uint16_t *b0 = B + (2 * kp) * N + jt;
                            const uint16_t *b1 = b0 + N;
                            for (int j = 0; j < rem; ++j) bp_tail[j] = (uint32_t)b0[j] | ((uint32_t)b1[j] << 16);
                            r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_load_si512((const void *)bp_tail));
                        }
                        if (K & 1) {
                            __m512bh va = (__m512bh)_mm512_set1_epi32((int)(uint32_t)A[K - 1]);
                            const uint16_t *b0 = B + (K - 1) * N + jt;
                            for (int j = 0; j < rem; ++j) bp_tail[j] = (uint32_t)b0[j];
                            r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_load_si512((const void *)bp_tail));
                        }
                        rt_bf16_store_partial16_ftz(C + jt, r0, rem);
                    }
                }
            }
            return;
        }
#endif
        int64_t jc = n0;
        for (; jc + 64 <= n1; jc += 64) {
            __m512 r0 = _mm512_setzero_ps(), r1 = _mm512_setzero_ps();
            __m512 r2 = _mm512_setzero_ps(), r3 = _mm512_setzero_ps();
            for (int64_t kp = 0; kp < full_pairs; ++kp) {
                uint32_t ap = rt_bf16_load_pair_u32(A + 2 * kp);
                __m512bh va = (__m512bh)_mm512_set1_epi32((int)ap);
                const uint16_t *b0 = B + (2 * kp) * N + jc;
                const uint16_t *b1 = b0 + N;
                __m512bh vb0 = (__m512bh)_mm512_or_si512(
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 +  0))),
                    _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b1 +  0))), 16));
                __m512bh vb1 = (__m512bh)_mm512_or_si512(
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + 16))),
                    _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b1 + 16))), 16));
                __m512bh vb2 = (__m512bh)_mm512_or_si512(
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + 32))),
                    _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b1 + 32))), 16));
                __m512bh vb3 = (__m512bh)_mm512_or_si512(
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + 48))),
                    _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b1 + 48))), 16));
                r0 = _mm512_dpbf16_ps(r0, va, vb0);
                r1 = _mm512_dpbf16_ps(r1, va, vb1);
                r2 = _mm512_dpbf16_ps(r2, va, vb2);
                r3 = _mm512_dpbf16_ps(r3, va, vb3);
            }
            if (K & 1) {
                __m512bh va = (__m512bh)_mm512_set1_epi32((int)(uint32_t)A[K - 1]);
                const uint16_t *b0 = B + (K - 1) * N + jc;
                r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 +  0))));
                r1 = _mm512_dpbf16_ps(r1, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + 16))));
                r2 = _mm512_dpbf16_ps(r2, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + 32))));
                r3 = _mm512_dpbf16_ps(r3, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + 48))));
            }
            _mm512_storeu_si512((void *)(C + jc +  0), (__m512i)_mm512_cvtne2ps_pbh(r1, r0));
            _mm512_storeu_si512((void *)(C + jc + 32), (__m512i)_mm512_cvtne2ps_pbh(r3, r2));
        }
        for (; jc + 16 <= n1; jc += 16) {
            __m512 r0 = _mm512_setzero_ps();
            for (int64_t kp = 0; kp < full_pairs; ++kp) {
                uint32_t ap = rt_bf16_load_pair_u32(A + 2 * kp);
                __m512bh va = (__m512bh)_mm512_set1_epi32((int)ap);
                const uint16_t *b0 = B + (2 * kp) * N + jc;
                const uint16_t *b1 = b0 + N;
                __m512bh vb0 = (__m512bh)_mm512_or_si512(
                    _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)b0)),
                    _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)b1)), 16));
                r0 = _mm512_dpbf16_ps(r0, va, vb0);
            }
            if (K & 1) {
                __m512bh va = (__m512bh)_mm512_set1_epi32((int)(uint32_t)A[K - 1]);
                const uint16_t *b0 = B + (K - 1) * N + jc;
                r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)b0)));
            }
            _mm256_storeu_si256((__m256i *)(void *)(C + jc), (__m256i)_mm512_cvtneps_pbh(r0));
        }
        if (jc < n1) {
            int rem = (int)(n1 - jc);
            __m512 r0 = _mm512_setzero_ps();
            _Alignas(64) uint32_t bp_tail[16];
            memset(bp_tail, 0, sizeof(bp_tail));
            for (int64_t kp = 0; kp < full_pairs; ++kp) {
                uint32_t ap = rt_bf16_load_pair_u32(A + 2 * kp);
                __m512bh va = (__m512bh)_mm512_set1_epi32((int)ap);
                const uint16_t *b0 = B + (2 * kp) * N + jc;
                const uint16_t *b1 = b0 + N;
                for (int j = 0; j < rem; ++j) bp_tail[j] = (uint32_t)b0[j] | ((uint32_t)b1[j] << 16);
                r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_load_si512((const void *)bp_tail));
            }
            if (K & 1) {
                __m512bh va = (__m512bh)_mm512_set1_epi32((int)(uint32_t)A[K - 1]);
                const uint16_t *b0 = B + (K - 1) * N + jc;
                for (int j = 0; j < rem; ++j) bp_tail[j] = (uint32_t)b0[j];
                r0 = _mm512_dpbf16_ps(r0, va, (__m512bh)_mm512_load_si512((const void *)bp_tail));
            }
            rt_bf16_store_partial16_ftz(C + jc, r0, rem);
        }
        return;
    }

    /* trans_b == true: B is [N, K], contiguous dot products over K (8 rows at a time). */
    int64_t j = n0;
    for (; j + 8 <= n1; j += 8) {
        const uint16_t *b0 = B + (j + 0) * K, *b1 = B + (j + 1) * K;
        const uint16_t *b2 = B + (j + 2) * K, *b3 = B + (j + 3) * K;
        const uint16_t *b4 = B + (j + 4) * K, *b5 = B + (j + 5) * K;
        const uint16_t *b6 = B + (j + 6) * K, *b7 = B + (j + 7) * K;
        __m512 s0 = _mm512_setzero_ps(), s1 = _mm512_setzero_ps();
        __m512 s2 = _mm512_setzero_ps(), s3 = _mm512_setzero_ps();
        __m512 s4 = _mm512_setzero_ps(), s5 = _mm512_setzero_ps();
        __m512 s6 = _mm512_setzero_ps(), s7 = _mm512_setzero_ps();
        int64_t k = 0;
        for (; k + 32 <= K; k += 32) {
            __m512bh va = (__m512bh)_mm512_loadu_si512((const void *)(A + k));
            s0 = _mm512_dpbf16_ps(s0, va, (__m512bh)_mm512_loadu_si512((const void *)(b0 + k)));
            s1 = _mm512_dpbf16_ps(s1, va, (__m512bh)_mm512_loadu_si512((const void *)(b1 + k)));
            s2 = _mm512_dpbf16_ps(s2, va, (__m512bh)_mm512_loadu_si512((const void *)(b2 + k)));
            s3 = _mm512_dpbf16_ps(s3, va, (__m512bh)_mm512_loadu_si512((const void *)(b3 + k)));
            s4 = _mm512_dpbf16_ps(s4, va, (__m512bh)_mm512_loadu_si512((const void *)(b4 + k)));
            s5 = _mm512_dpbf16_ps(s5, va, (__m512bh)_mm512_loadu_si512((const void *)(b5 + k)));
            s6 = _mm512_dpbf16_ps(s6, va, (__m512bh)_mm512_loadu_si512((const void *)(b6 + k)));
            s7 = _mm512_dpbf16_ps(s7, va, (__m512bh)_mm512_loadu_si512((const void *)(b7 + k)));
        }
        if (k < K) {
            int rem = (int)(K - k);
#if defined(__AVX512BW__)
            __mmask32 km = (__mmask32)((1u << (unsigned)rem) - 1u);
            __m512bh va = (__m512bh)_mm512_maskz_loadu_epi16(km, A + k);
            s0 = _mm512_dpbf16_ps(s0, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b0 + k));
            s1 = _mm512_dpbf16_ps(s1, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b1 + k));
            s2 = _mm512_dpbf16_ps(s2, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b2 + k));
            s3 = _mm512_dpbf16_ps(s3, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b3 + k));
            s4 = _mm512_dpbf16_ps(s4, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b4 + k));
            s5 = _mm512_dpbf16_ps(s5, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b5 + k));
            s6 = _mm512_dpbf16_ps(s6, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b6 + k));
            s7 = _mm512_dpbf16_ps(s7, va, (__m512bh)_mm512_maskz_loadu_epi16(km, b7 + k));
#else
            _Alignas(64) uint16_t ta[32] = {0}, tb[8][32];
            memset(tb, 0, sizeof(tb));
            memcpy(ta, A + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[0], b0 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[1], b1 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[2], b2 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[3], b3 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[4], b4 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[5], b5 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[6], b6 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb[7], b7 + k, (size_t)rem * sizeof(uint16_t));
            __m512bh va = (__m512bh)_mm512_load_si512((const void *)ta);
            s0 = _mm512_dpbf16_ps(s0, va, (__m512bh)_mm512_load_si512((const void *)tb[0]));
            s1 = _mm512_dpbf16_ps(s1, va, (__m512bh)_mm512_load_si512((const void *)tb[1]));
            s2 = _mm512_dpbf16_ps(s2, va, (__m512bh)_mm512_load_si512((const void *)tb[2]));
            s3 = _mm512_dpbf16_ps(s3, va, (__m512bh)_mm512_load_si512((const void *)tb[3]));
            s4 = _mm512_dpbf16_ps(s4, va, (__m512bh)_mm512_load_si512((const void *)tb[4]));
            s5 = _mm512_dpbf16_ps(s5, va, (__m512bh)_mm512_load_si512((const void *)tb[5]));
            s6 = _mm512_dpbf16_ps(s6, va, (__m512bh)_mm512_load_si512((const void *)tb[6]));
            s7 = _mm512_dpbf16_ps(s7, va, (__m512bh)_mm512_load_si512((const void *)tb[7]));
#endif
        }
        C[j + 0] = rt_f32_to_bf16(_mm512_reduce_add_ps(s0));
        C[j + 1] = rt_f32_to_bf16(_mm512_reduce_add_ps(s1));
        C[j + 2] = rt_f32_to_bf16(_mm512_reduce_add_ps(s2));
        C[j + 3] = rt_f32_to_bf16(_mm512_reduce_add_ps(s3));
        C[j + 4] = rt_f32_to_bf16(_mm512_reduce_add_ps(s4));
        C[j + 5] = rt_f32_to_bf16(_mm512_reduce_add_ps(s5));
        C[j + 6] = rt_f32_to_bf16(_mm512_reduce_add_ps(s6));
        C[j + 7] = rt_f32_to_bf16(_mm512_reduce_add_ps(s7));
    }
    for (; j + 4 <= n1; j += 4) {
        const uint16_t *b0 = B + (j + 0) * K;
        const uint16_t *b1 = B + (j + 1) * K;
        const uint16_t *b2 = B + (j + 2) * K;
        const uint16_t *b3 = B + (j + 3) * K;
        __m512 s0 = _mm512_setzero_ps(), s1 = _mm512_setzero_ps();
        __m512 s2 = _mm512_setzero_ps(), s3 = _mm512_setzero_ps();
        int64_t k = 0;
        for (; k + 32 <= K; k += 32) {
            __m512bh va = (__m512bh)_mm512_loadu_si512((const void *)(A + k));
            s0 = _mm512_dpbf16_ps(s0, va, (__m512bh)_mm512_loadu_si512((const void *)(b0 + k)));
            s1 = _mm512_dpbf16_ps(s1, va, (__m512bh)_mm512_loadu_si512((const void *)(b1 + k)));
            s2 = _mm512_dpbf16_ps(s2, va, (__m512bh)_mm512_loadu_si512((const void *)(b2 + k)));
            s3 = _mm512_dpbf16_ps(s3, va, (__m512bh)_mm512_loadu_si512((const void *)(b3 + k)));
        }
        if (k < K) {
            int rem = (int)(K - k);
            _Alignas(64) uint16_t ta[32] = {0}, tb0[32] = {0}, tb1[32] = {0}, tb2[32] = {0}, tb3[32] = {0};
            memcpy(ta, A + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb0, b0 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb1, b1 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb2, b2 + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb3, b3 + k, (size_t)rem * sizeof(uint16_t));
            __m512bh va = (__m512bh)_mm512_load_si512((const void *)ta);
            s0 = _mm512_dpbf16_ps(s0, va, (__m512bh)_mm512_load_si512((const void *)tb0));
            s1 = _mm512_dpbf16_ps(s1, va, (__m512bh)_mm512_load_si512((const void *)tb1));
            s2 = _mm512_dpbf16_ps(s2, va, (__m512bh)_mm512_load_si512((const void *)tb2));
            s3 = _mm512_dpbf16_ps(s3, va, (__m512bh)_mm512_load_si512((const void *)tb3));
        }
        C[j + 0] = rt_f32_to_bf16(_mm512_reduce_add_ps(s0));
        C[j + 1] = rt_f32_to_bf16(_mm512_reduce_add_ps(s1));
        C[j + 2] = rt_f32_to_bf16(_mm512_reduce_add_ps(s2));
        C[j + 3] = rt_f32_to_bf16(_mm512_reduce_add_ps(s3));
    }
    for (; j < n1; ++j) {
        const uint16_t *bj = B + j * K;
        __m512 s0 = _mm512_setzero_ps();
        int64_t k = 0;
        for (; k + 32 <= K; k += 32) {
            __m512bh va = (__m512bh)_mm512_loadu_si512((const void *)(A + k));
            s0 = _mm512_dpbf16_ps(s0, va, (__m512bh)_mm512_loadu_si512((const void *)(bj + k)));
        }
        if (k < K) {
            int rem = (int)(K - k);
            _Alignas(64) uint16_t ta[32] = {0}, tb[32] = {0};
            memcpy(ta, A + k, (size_t)rem * sizeof(uint16_t));
            memcpy(tb, bj + k, (size_t)rem * sizeof(uint16_t));
            s0 = _mm512_dpbf16_ps(s0, (__m512bh)_mm512_load_si512((const void *)ta),
                                  (__m512bh)_mm512_load_si512((const void *)tb));
        }
        C[j] = rt_f32_to_bf16(_mm512_reduce_add_ps(s0));
    }
}

typedef struct {
    const uint16_t *A;
    const uint16_t *B;
    uint16_t *C;
    int64_t N, K;
    bool trans_b;
} RtGemvBf16PoolCtx;

/* Splits only at 16-col boundaries (multiple of 4 & 16) for thread-count-invariant reductions. */
static void rt_cpu_bf16_gemv_pool_task(void *ctx, int tid, int nthreads) {
    RtGemvBf16PoolCtx *c = (RtGemvBf16PoolCtx *)ctx;
    RtBf16Range nr = {0, 0};
    if (bf16ffi_as_gemv_slice(c->N, tid, nthreads, (uint8_t *)&nr, (int64_t)sizeof(nr)) != 1) return;
    rt_cpu_bf16_gemv_nrange(c->A, c->B, c->C, c->N, c->K, c->trans_b, nr.r0, nr.r1);
}

static void rt_cpu_bf16_gemv_dispatch(RtState *st, const uint16_t *A, const uint16_t *B,
                                      uint16_t *C, int64_t N, int64_t K, bool trans_b) {
    int cap = (int)bf16ffi_as_gemv_dispatch_cap(N, K, RT_POOL_MAX_THREADS);
    if (cap > 1) {
        int max_t = rt_pool_gemv_workers(&st->pool, cap, (double)N * (double)K, 262144.0);
        if (max_t > 1) {
            RtGemvBf16PoolCtx vctx = { A, B, C, N, K, trans_b };
            rt_pool_run(&st->pool, max_t, rt_cpu_bf16_gemv_pool_task, &vctx);
            return;
        }
    }
    rt_cpu_bf16_gemv_nrange(A, B, C, N, K, trans_b, 0, N);
}

/* -------------------------------------------------------------------------
 * Flash-HSTU BF16 AVX-512_BF16 tile kernels (m <= 32, n <= 32)
 * ------------------------------------------------------------------------- */

/* Compute C_tile[m][32] (f32) = A_bf16[0..m, 0..D] @ B_bf16[0..n, 0..D]^T. */
static void rt_hstu_qk_tile_bf16(const uint16_t *A_base, const uint16_t *B_base,
                                 int64_t row_st, int m, int n, int64_t D,
                                 float *C_tile) {
    enum { HDC = 64, HBC = 32 };
    _Alignas(64) uint32_t Bpack[(HDC / 2) * HBC];
    if (D <= 0) {
        memset(C_tile, 0, (size_t)m * HBC * sizeof(float));
        return;
    }

    for (int64_t d0 = 0; d0 < D; d0 += HDC) {
        int dc = (D - d0 < HDC) ? (int)(D - d0) : HDC;
        int dp_cnt = (dc + 1) / 2;
        int full_dp = dc / 2;
        bool first_d = (d0 == 0);

        /* Pack B[0..n, d0..d0+dc] transposed into Bpack[dp][32] of uint32_t pairs. */
        rt_bf16_pack_b_nr32(B_base + d0, row_st, Bpack, dc, n, true);

        int r = 0;
        for (; r + 8 <= m; r += 8) {
            __m512 c00, c01, c10, c11, c20, c21, c30, c31;
            __m512 c40, c41, c50, c51, c60, c61, c70, c71;
            if (first_d) {
                c00 = c01 = c10 = c11 = c20 = c21 = c30 = c31 = _mm512_setzero_ps();
                c40 = c41 = c50 = c51 = c60 = c61 = c70 = c71 = _mm512_setzero_ps();
            } else {
                c00 = _mm512_load_ps(C_tile + (int64_t)(r + 0) * HBC);
                c01 = _mm512_load_ps(C_tile + (int64_t)(r + 0) * HBC + 16);
                c10 = _mm512_load_ps(C_tile + (int64_t)(r + 1) * HBC);
                c11 = _mm512_load_ps(C_tile + (int64_t)(r + 1) * HBC + 16);
                c20 = _mm512_load_ps(C_tile + (int64_t)(r + 2) * HBC);
                c21 = _mm512_load_ps(C_tile + (int64_t)(r + 2) * HBC + 16);
                c30 = _mm512_load_ps(C_tile + (int64_t)(r + 3) * HBC);
                c31 = _mm512_load_ps(C_tile + (int64_t)(r + 3) * HBC + 16);
                c40 = _mm512_load_ps(C_tile + (int64_t)(r + 4) * HBC);
                c41 = _mm512_load_ps(C_tile + (int64_t)(r + 4) * HBC + 16);
                c50 = _mm512_load_ps(C_tile + (int64_t)(r + 5) * HBC);
                c51 = _mm512_load_ps(C_tile + (int64_t)(r + 5) * HBC + 16);
                c60 = _mm512_load_ps(C_tile + (int64_t)(r + 6) * HBC);
                c61 = _mm512_load_ps(C_tile + (int64_t)(r + 6) * HBC + 16);
                c70 = _mm512_load_ps(C_tile + (int64_t)(r + 7) * HBC);
                c71 = _mm512_load_ps(C_tile + (int64_t)(r + 7) * HBC + 16);
            }

            const uint16_t *a0 = A_base + (int64_t)(r + 0) * row_st + d0;
            const uint16_t *a1 = A_base + (int64_t)(r + 1) * row_st + d0;
            const uint16_t *a2 = A_base + (int64_t)(r + 2) * row_st + d0;
            const uint16_t *a3 = A_base + (int64_t)(r + 3) * row_st + d0;
            const uint16_t *a4 = A_base + (int64_t)(r + 4) * row_st + d0;
            const uint16_t *a5 = A_base + (int64_t)(r + 5) * row_st + d0;
            const uint16_t *a6 = A_base + (int64_t)(r + 6) * row_st + d0;
            const uint16_t *a7 = A_base + (int64_t)(r + 7) * row_st + d0;

            for (int dp = 0; dp < full_dp; ++dp) {
                __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC));
                __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC + 16));
                int off = 2 * dp;
                __m512bh q0 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a0 + off));
                __m512bh q1 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a1 + off));
                __m512bh q2 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a2 + off));
                __m512bh q3 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a3 + off));
                c00 = _mm512_dpbf16_ps(c00, q0, b0); c01 = _mm512_dpbf16_ps(c01, q0, b1);
                c10 = _mm512_dpbf16_ps(c10, q1, b0); c11 = _mm512_dpbf16_ps(c11, q1, b1);
                c20 = _mm512_dpbf16_ps(c20, q2, b0); c21 = _mm512_dpbf16_ps(c21, q2, b1);
                c30 = _mm512_dpbf16_ps(c30, q3, b0); c31 = _mm512_dpbf16_ps(c31, q3, b1);
                __m512bh q4 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a4 + off));
                __m512bh q5 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a5 + off));
                __m512bh q6 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a6 + off));
                __m512bh q7 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a7 + off));
                c40 = _mm512_dpbf16_ps(c40, q4, b0); c41 = _mm512_dpbf16_ps(c41, q4, b1);
                c50 = _mm512_dpbf16_ps(c50, q5, b0); c51 = _mm512_dpbf16_ps(c51, q5, b1);
                c60 = _mm512_dpbf16_ps(c60, q6, b0); c61 = _mm512_dpbf16_ps(c61, q6, b1);
                c70 = _mm512_dpbf16_ps(c70, q7, b0); c71 = _mm512_dpbf16_ps(c71, q7, b1);
            }
            if (dc & 1) {
                int dp = dp_cnt - 1;
                int off = 2 * full_dp;
                __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC));
                __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC + 16));
                __m512bh q0 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a0[off]);
                __m512bh q1 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a1[off]);
                __m512bh q2 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a2[off]);
                __m512bh q3 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a3[off]);
                c00 = _mm512_dpbf16_ps(c00, q0, b0); c01 = _mm512_dpbf16_ps(c01, q0, b1);
                c10 = _mm512_dpbf16_ps(c10, q1, b0); c11 = _mm512_dpbf16_ps(c11, q1, b1);
                c20 = _mm512_dpbf16_ps(c20, q2, b0); c21 = _mm512_dpbf16_ps(c21, q2, b1);
                c30 = _mm512_dpbf16_ps(c30, q3, b0); c31 = _mm512_dpbf16_ps(c31, q3, b1);
                __m512bh q4 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a4[off]);
                __m512bh q5 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a5[off]);
                __m512bh q6 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a6[off]);
                __m512bh q7 = (__m512bh)_mm512_set1_epi32((int)(uint32_t)a7[off]);
                c40 = _mm512_dpbf16_ps(c40, q4, b0); c41 = _mm512_dpbf16_ps(c41, q4, b1);
                c50 = _mm512_dpbf16_ps(c50, q5, b0); c51 = _mm512_dpbf16_ps(c51, q5, b1);
                c60 = _mm512_dpbf16_ps(c60, q6, b0); c61 = _mm512_dpbf16_ps(c61, q6, b1);
                c70 = _mm512_dpbf16_ps(c70, q7, b0); c71 = _mm512_dpbf16_ps(c71, q7, b1);
            }

            _mm512_store_ps(C_tile + (int64_t)(r + 0) * HBC, c00); _mm512_store_ps(C_tile + (int64_t)(r + 0) * HBC + 16, c01);
            _mm512_store_ps(C_tile + (int64_t)(r + 1) * HBC, c10); _mm512_store_ps(C_tile + (int64_t)(r + 1) * HBC + 16, c11);
            _mm512_store_ps(C_tile + (int64_t)(r + 2) * HBC, c20); _mm512_store_ps(C_tile + (int64_t)(r + 2) * HBC + 16, c21);
            _mm512_store_ps(C_tile + (int64_t)(r + 3) * HBC, c30); _mm512_store_ps(C_tile + (int64_t)(r + 3) * HBC + 16, c31);
            _mm512_store_ps(C_tile + (int64_t)(r + 4) * HBC, c40); _mm512_store_ps(C_tile + (int64_t)(r + 4) * HBC + 16, c41);
            _mm512_store_ps(C_tile + (int64_t)(r + 5) * HBC, c50); _mm512_store_ps(C_tile + (int64_t)(r + 5) * HBC + 16, c51);
            _mm512_store_ps(C_tile + (int64_t)(r + 6) * HBC, c60); _mm512_store_ps(C_tile + (int64_t)(r + 6) * HBC + 16, c61);
            _mm512_store_ps(C_tile + (int64_t)(r + 7) * HBC, c70); _mm512_store_ps(C_tile + (int64_t)(r + 7) * HBC + 16, c71);
        }
        for (; r < m; ++r) {
            __m512 c0 = first_d ? _mm512_setzero_ps() : _mm512_load_ps(C_tile + (int64_t)r * HBC);
            __m512 c1 = first_d ? _mm512_setzero_ps() : _mm512_load_ps(C_tile + (int64_t)r * HBC + 16);
            const uint16_t *ar = A_base + (int64_t)r * row_st + d0;
            for (int dp = 0; dp < full_dp; ++dp) {
                __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC));
                __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC + 16));
                __m512bh qr = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(ar + 2 * dp));
                c0 = _mm512_dpbf16_ps(c0, qr, b0);
                c1 = _mm512_dpbf16_ps(c1, qr, b1);
            }
            if (dc & 1) {
                int dp = dp_cnt - 1;
                __m512bh b0 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC));
                __m512bh b1 = (__m512bh)_mm512_load_si512((const void *)(Bpack + dp * HBC + 16));
                __m512bh qr = (__m512bh)_mm512_set1_epi32((int)(uint32_t)ar[2 * full_dp]);
                c0 = _mm512_dpbf16_ps(c0, qr, b0);
                c1 = _mm512_dpbf16_ps(c1, qr, b1);
            }
            _mm512_store_ps(C_tile + (int64_t)r * HBC, c0);
            _mm512_store_ps(C_tile + (int64_t)r * HBC + 16, c1);
        }
    }
}

/* Accumulate O_base[0..m, 0..D] (f32, row stride o_row_st) (+)= W_bf16[m][32] @ V_base[0..n, 0..D] (bf16).
 * Caller guarantees W_bf16[r][j] == 0 for j in [n, 32). */
static void rt_hstu_wv_tile_accum_bf16(const uint16_t *W_bf16, const uint16_t *V_base,
                                       float *O_base, int64_t v_row_st, int64_t o_row_st,
                                       int m, int n, int64_t D, bool zero_init) {
    enum { HBC = 32 };
    const int n_pairs = (n + 1) / 2;
    _Alignas(64) uint32_t Vpack[(HBC / 2) * 32];

    for (int64_t d0 = 0; d0 < D; d0 += 32) {
        int dc = (D - d0 < 32) ? (int)(D - d0) : 32;
        rt_bf16_pack_b_nr32(V_base + d0, v_row_st, Vpack, n, dc, false);

        if (dc == 32) {
            int r = 0;
            for (; r + 8 <= m; r += 8) {
                __m512 o00, o01, o10, o11, o20, o21, o30, o31;
                __m512 o40, o41, o50, o51, o60, o61, o70, o71;
                if (zero_init) {
                    o00 = o01 = o10 = o11 = o20 = o21 = o30 = o31 = _mm512_setzero_ps();
                    o40 = o41 = o50 = o51 = o60 = o61 = o70 = o71 = _mm512_setzero_ps();
                } else {
                    o00 = _mm512_loadu_ps(O_base + (int64_t)(r + 0) * o_row_st + d0);
                    o01 = _mm512_loadu_ps(O_base + (int64_t)(r + 0) * o_row_st + d0 + 16);
                    o10 = _mm512_loadu_ps(O_base + (int64_t)(r + 1) * o_row_st + d0);
                    o11 = _mm512_loadu_ps(O_base + (int64_t)(r + 1) * o_row_st + d0 + 16);
                    o20 = _mm512_loadu_ps(O_base + (int64_t)(r + 2) * o_row_st + d0);
                    o21 = _mm512_loadu_ps(O_base + (int64_t)(r + 2) * o_row_st + d0 + 16);
                    o30 = _mm512_loadu_ps(O_base + (int64_t)(r + 3) * o_row_st + d0);
                    o31 = _mm512_loadu_ps(O_base + (int64_t)(r + 3) * o_row_st + d0 + 16);
                    o40 = _mm512_loadu_ps(O_base + (int64_t)(r + 4) * o_row_st + d0);
                    o41 = _mm512_loadu_ps(O_base + (int64_t)(r + 4) * o_row_st + d0 + 16);
                    o50 = _mm512_loadu_ps(O_base + (int64_t)(r + 5) * o_row_st + d0);
                    o51 = _mm512_loadu_ps(O_base + (int64_t)(r + 5) * o_row_st + d0 + 16);
                    o60 = _mm512_loadu_ps(O_base + (int64_t)(r + 6) * o_row_st + d0);
                    o61 = _mm512_loadu_ps(O_base + (int64_t)(r + 6) * o_row_st + d0 + 16);
                    o70 = _mm512_loadu_ps(O_base + (int64_t)(r + 7) * o_row_st + d0);
                    o71 = _mm512_loadu_ps(O_base + (int64_t)(r + 7) * o_row_st + d0 + 16);
                }
                const uint16_t *w0 = W_bf16 + (r + 0) * HBC;
                const uint16_t *w1 = W_bf16 + (r + 1) * HBC;
                const uint16_t *w2 = W_bf16 + (r + 2) * HBC;
                const uint16_t *w3 = W_bf16 + (r + 3) * HBC;
                const uint16_t *w4 = W_bf16 + (r + 4) * HBC;
                const uint16_t *w5 = W_bf16 + (r + 5) * HBC;
                const uint16_t *w6 = W_bf16 + (r + 6) * HBC;
                const uint16_t *w7 = W_bf16 + (r + 7) * HBC;
                for (int jp = 0; jp < n_pairs; ++jp) {
                    __m512bh v0 = (__m512bh)_mm512_load_si512((const void *)(Vpack + jp * 32));
                    __m512bh v1 = (__m512bh)_mm512_load_si512((const void *)(Vpack + jp * 32 + 16));
                    int off = 2 * jp;
                    __m512bh p0 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w0 + off));
                    __m512bh p1 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w1 + off));
                    __m512bh p2 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w2 + off));
                    __m512bh p3 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w3 + off));
                    o00 = _mm512_dpbf16_ps(o00, p0, v0); o01 = _mm512_dpbf16_ps(o01, p0, v1);
                    o10 = _mm512_dpbf16_ps(o10, p1, v0); o11 = _mm512_dpbf16_ps(o11, p1, v1);
                    o20 = _mm512_dpbf16_ps(o20, p2, v0); o21 = _mm512_dpbf16_ps(o21, p2, v1);
                    o30 = _mm512_dpbf16_ps(o30, p3, v0); o31 = _mm512_dpbf16_ps(o31, p3, v1);
                    __m512bh p4 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w4 + off));
                    __m512bh p5 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w5 + off));
                    __m512bh p6 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w6 + off));
                    __m512bh p7 = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(w7 + off));
                    o40 = _mm512_dpbf16_ps(o40, p4, v0); o41 = _mm512_dpbf16_ps(o41, p4, v1);
                    o50 = _mm512_dpbf16_ps(o50, p5, v0); o51 = _mm512_dpbf16_ps(o51, p5, v1);
                    o60 = _mm512_dpbf16_ps(o60, p6, v0); o61 = _mm512_dpbf16_ps(o61, p6, v1);
                    o70 = _mm512_dpbf16_ps(o70, p7, v0); o71 = _mm512_dpbf16_ps(o71, p7, v1);
                }
                _mm512_storeu_ps(O_base + (int64_t)(r + 0) * o_row_st + d0, o00);
                _mm512_storeu_ps(O_base + (int64_t)(r + 0) * o_row_st + d0 + 16, o01);
                _mm512_storeu_ps(O_base + (int64_t)(r + 1) * o_row_st + d0, o10);
                _mm512_storeu_ps(O_base + (int64_t)(r + 1) * o_row_st + d0 + 16, o11);
                _mm512_storeu_ps(O_base + (int64_t)(r + 2) * o_row_st + d0, o20);
                _mm512_storeu_ps(O_base + (int64_t)(r + 2) * o_row_st + d0 + 16, o21);
                _mm512_storeu_ps(O_base + (int64_t)(r + 3) * o_row_st + d0, o30);
                _mm512_storeu_ps(O_base + (int64_t)(r + 3) * o_row_st + d0 + 16, o31);
                _mm512_storeu_ps(O_base + (int64_t)(r + 4) * o_row_st + d0, o40);
                _mm512_storeu_ps(O_base + (int64_t)(r + 4) * o_row_st + d0 + 16, o41);
                _mm512_storeu_ps(O_base + (int64_t)(r + 5) * o_row_st + d0, o50);
                _mm512_storeu_ps(O_base + (int64_t)(r + 5) * o_row_st + d0 + 16, o51);
                _mm512_storeu_ps(O_base + (int64_t)(r + 6) * o_row_st + d0, o60);
                _mm512_storeu_ps(O_base + (int64_t)(r + 6) * o_row_st + d0 + 16, o61);
                _mm512_storeu_ps(O_base + (int64_t)(r + 7) * o_row_st + d0, o70);
                _mm512_storeu_ps(O_base + (int64_t)(r + 7) * o_row_st + d0 + 16, o71);
            }
            for (; r < m; ++r) {
                float *orow = O_base + (int64_t)r * o_row_st + d0;
                __m512 o0 = zero_init ? _mm512_setzero_ps() : _mm512_loadu_ps(orow);
                __m512 o1 = zero_init ? _mm512_setzero_ps() : _mm512_loadu_ps(orow + 16);
                const uint16_t *wr = W_bf16 + (int64_t)r * HBC;
                for (int jp = 0; jp < n_pairs; ++jp) {
                    __m512bh v0 = (__m512bh)_mm512_load_si512((const void *)(Vpack + jp * 32));
                    __m512bh v1 = (__m512bh)_mm512_load_si512((const void *)(Vpack + jp * 32 + 16));
                    __m512bh p = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(wr + 2 * jp));
                    o0 = _mm512_dpbf16_ps(o0, p, v0);
                    o1 = _mm512_dpbf16_ps(o1, p, v1);
                }
                _mm512_storeu_ps(orow, o0);
                _mm512_storeu_ps(orow + 16, o1);
            }
        } else {
            __mmask16 m0 = (dc >= 16) ? (__mmask16)0xFFFFu : (__mmask16)((1u << (unsigned)dc) - 1u);
            __mmask16 m1 = (dc > 16) ? (__mmask16)((1u << (unsigned)(dc - 16)) - 1u) : (__mmask16)0u;
            for (int r = 0; r < m; ++r) {
                float *orow = O_base + (int64_t)r * o_row_st + d0;
                __m512 o0 = zero_init ? _mm512_setzero_ps() : _mm512_maskz_loadu_ps(m0, orow);
                __m512 o1 = (dc > 16) ? (zero_init ? _mm512_setzero_ps() : _mm512_maskz_loadu_ps(m1, orow + 16))
                                      : _mm512_setzero_ps();
                const uint16_t *wr = W_bf16 + r * HBC;
                for (int jp = 0; jp < n_pairs; ++jp) {
                    __m512bh v0 = (__m512bh)_mm512_load_si512((const void *)(Vpack + jp * 32));
                    __m512bh p = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(wr + 2 * jp));
                    o0 = _mm512_dpbf16_ps(o0, p, v0);
                    if (dc > 16) {
                        __m512bh v1 = (__m512bh)_mm512_load_si512((const void *)(Vpack + jp * 32 + 16));
                        o1 = _mm512_dpbf16_ps(o1, p, v1);
                    }
                }
                _mm512_mask_storeu_ps(orow, m0, o0);
                if (dc > 16) _mm512_mask_storeu_ps(orow + 16, m1, o1);
            }
        }
    }
}

/* Convert f32 tile [rows][32] to bf16 [rows][32], zeroing columns >= cols. */
static inline void rt_hstu_f32_to_bf16_tile32(const float *src, uint16_t *dst, int rows, int cols) {
    for (int r = 0; r < rows; ++r) {
        const float *sr = src + r * 32;
        uint16_t *dr = dst + r * 32;
        __m256i h0 = rt_bf16_cvt16_rne(_mm512_load_ps(sr));
        __m256i h1 = rt_bf16_cvt16_rne(_mm512_load_ps(sr + 16));
        _mm256_storeu_si256((__m256i *)(void *)dr, h0);
        _mm256_storeu_si256((__m256i *)(void *)(dr + 16), h1);
        for (int c = cols; c < 32; ++c) dr[c] = 0u;
    }
}

/* Narrow one f32 row [0..D) into bf16 dst [0..D) using exact RNE. */
static inline void rt_hstu_store_f32_to_bf16_row(const float *src, uint16_t *dst, int64_t D) {
    int64_t d = 0;
    for (; d + 16 <= D; d += 16) {
        _mm256_storeu_si256((__m256i *)(void *)(dst + d), rt_bf16_cvt16_rne(_mm512_loadu_ps(src + d)));
    }
    for (; d < D; ++d) dst[d] = rt_f32_to_bf16(src[d]);
}

#else /* !RT_CPU_HAS_AVX512_BF16: portable C11 scalar fallbacks for BF16 HSTU tiles */

static void rt_hstu_qk_tile_bf16(const uint16_t *A_base, const uint16_t *B_base,
                                 int64_t row_st, int m, int n, int64_t D,
                                 float *C_tile) {
    for (int r = 0; r < m; ++r) {
        const uint16_t *ar = A_base + (int64_t)r * row_st;
        float *cr = C_tile + r * 32;
        for (int j = 0; j < n; ++j) {
            const uint16_t *bj = B_base + (int64_t)j * row_st;
            float acc = 0.0f;
            for (int64_t d = 0; d < D; ++d) {
                acc += rt_bf16_to_f32(ar[d]) * rt_bf16_to_f32(bj[d]);
            }
            cr[j] = acc;
        }
        for (int j = n; j < 32; ++j) cr[j] = 0.0f;
    }
}

static void rt_hstu_wv_tile_accum_bf16(const uint16_t *W_bf16, const uint16_t *V_base,
                                       float *O_base, int64_t v_row_st, int64_t o_row_st,
                                       int m, int n, int64_t D, bool zero_init) {
    for (int r = 0; r < m; ++r) {
        float *orow = O_base + (int64_t)r * o_row_st;
        const uint16_t *wr = W_bf16 + r * 32;
        if (zero_init) {
            for (int64_t d = 0; d < D; ++d) orow[d] = 0.0f;
        }
        for (int j = 0; j < n; ++j) {
            float w = rt_bf16_to_f32(wr[j]);
            const uint16_t *vj = V_base + (int64_t)j * v_row_st;
            for (int64_t d = 0; d < D; ++d) {
                orow[d] += w * rt_bf16_to_f32(vj[d]);
            }
        }
    }
}

static inline void rt_hstu_f32_to_bf16_tile32(const float *src, uint16_t *dst, int rows, int cols) {
    for (int r = 0; r < rows; ++r) {
        const float *sr = src + r * 32;
        uint16_t *dr = dst + r * 32;
        for (int c = 0; c < cols; ++c) dr[c] = rt_f32_to_bf16(sr[c]);
        for (int c = cols; c < 32; ++c) dr[c] = 0u;
    }
}

static inline void rt_hstu_store_f32_to_bf16_row(const float *src, uint16_t *dst, int64_t D) {
    for (int64_t d = 0; d < D; ++d) dst[d] = rt_f32_to_bf16(src[d]);
}

#endif /* RT_CPU_HAS_AVX512_BF16 */

static void rt_hstu_qk_tile_causal_bf16(const uint16_t *A_base, const uint16_t *B_base,
                                        int64_t row_st, int m, int n, int64_t diag, int64_t D,
                                        float *C_tile) {
#if RT_CPU_HAS_AVX512_BF16
    /* vdpbf16ps does not raise FP exceptions, and callers mask out j >= diag + r. */
    (void)diag;
    rt_hstu_qk_tile_bf16(A_base, B_base, row_st, m, n, D, C_tile);
#else
    if (diag >= (int64_t)n) {
        rt_hstu_qk_tile_bf16(A_base, B_base, row_st, m, n, D, C_tile);
        return;
    }
    for (int r = 0; r < m; ++r) {
        const uint16_t *ar = A_base + (int64_t)r * row_st;
        float *cr = C_tile + r * 32;
        int64_t v = diag + r;
        int j_valid = (v <= 0) ? 0 : ((v >= (int64_t)n) ? n : (int)v);
        for (int j = 0; j < j_valid; ++j) {
            const uint16_t *bj = B_base + (int64_t)j * row_st;
            float acc = 0.0f;
            for (int64_t d = 0; d < D; ++d) {
                acc += rt_bf16_to_f32(ar[d]) * rt_bf16_to_f32(bj[d]);
            }
            cr[j] = acc;
        }
        for (int j = j_valid; j < 32; ++j) cr[j] = 0.0f;
    }
#endif
}

/* Validates row-strided byte bounds and invokes the SWAR freestanding BF16 non-finite scanner. */
static bool rt_hstu_bf16_rhs_nonfinite_leaf(const uint16_t *rhs, int64_t stride, int rows, int64_t d_rem) {
    int64_t last = 0, elems = 0, bytes = 0;
    if (!rhs || (rows > 1 && stride < 0)) return true;
    if (rows > 1 && (__builtin_mul_overflow((int64_t)(rows - 1), stride, &last) ||
                     __builtin_add_overflow(last, d_rem, &elems)))
        return true;
    if (rows == 1) elems = d_rem;
    if (__builtin_mul_overflow(elems, 2, &bytes)) return true;
    return bf16ffi_as_hstu_rhs_nonfinite((const uint8_t *)rhs, bytes, stride, rows, d_rem) != 0;
}

/* Only diagonal causal tiles need an explicit mask for non-finite RHS values.
 * Scans full 32-element vectors with AVX-512BW when available, delegating any <32 tail
 * (and non-AVX-512BW builds) to the SWAR freestanding Alien-S leaf. */
static inline bool rt_hstu_bf16_rhs_nonfinite(const uint16_t *rhs, int64_t stride, int rows, int64_t d) {
    if (rows <= 0 || d <= 0) return false;
#if defined(__AVX512F__) && defined(__AVX512BW__)
    if (!rhs) return true;
    const __m512i exponent = _mm512_set1_epi16(0x7f80);
    const int64_t d32 = d & ~31LL;
    if (d32 > 0) {
        for (int r = 0; r < rows; ++r) {
            const uint16_t *row = rhs + (int64_t)r * stride;
            for (int64_t j = 0; j < d32; j += 32) {
                __m512i bits = _mm512_loadu_si512((const void *)(row + j));
                if (_mm512_cmpeq_epi16_mask(_mm512_and_si512(bits, exponent), exponent)) return true;
            }
        }
    }
    if (d32 >= d) return false;
    return rt_hstu_bf16_rhs_nonfinite_leaf(rhs + d32, stride, rows, d - d32);
#else
    return rt_hstu_bf16_rhs_nonfinite_leaf(rhs, stride, rows, d);
#endif
}

/* Accumulate a clipped causal range. An odd K must supply a zero high
 * partner, not the next weight outside the clipped range. */
static void rt_hstu_wv_range_bf16(const uint16_t *w, const uint16_t *rhs, float *out,
                                  int64_t rhs_stride, int64_t out_stride, int m, int n, int64_t d,
                                  bool zero_init) {
    if (m <= 0) return;
    if ((n & 1) == 0) {
        rt_hstu_wv_tile_accum_bf16(w, rhs, out, rhs_stride, out_stride, m, n, d, zero_init);
        return;
    }
    uint16_t allowed[32 * 32];
    for (int r = 0; r < m; ++r) {
        memcpy(allowed + (int64_t)r * 32, w + (int64_t)r * 32, (size_t)n * sizeof(*allowed));
        allowed[(int64_t)r * 32 + n] = 0;
    }
    rt_hstu_wv_tile_accum_bf16(allowed, rhs, out, rhs_stride, out_stride, m, n, d, zero_init);
}

/* Transpose bf16 tile [rows][32] into [cols][32], zero-padding r in [rows, 32). */
static inline void rt_hstu_transpose_bf16_tile32(const uint16_t *src, uint16_t *dst, int rows, int cols) {
#if defined(__AVX2__)
    if (rows == 32 && cols == 32) {
        for (int r0 = 0; r0 < 32; r0 += 8) {
            for (int c0 = 0; c0 < 32; c0 += 8) {
                __m128i a0 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 0) * 32 + c0));
                __m128i a1 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 1) * 32 + c0));
                __m128i a2 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 2) * 32 + c0));
                __m128i a3 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 3) * 32 + c0));
                __m128i a4 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 4) * 32 + c0));
                __m128i a5 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 5) * 32 + c0));
                __m128i a6 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 6) * 32 + c0));
                __m128i a7 = _mm_loadu_si128((const __m128i *)(const void *)(src + (r0 + 7) * 32 + c0));
                __m128i t0 = _mm_unpacklo_epi16(a0, a1), t1 = _mm_unpackhi_epi16(a0, a1);
                __m128i t2 = _mm_unpacklo_epi16(a2, a3), t3 = _mm_unpackhi_epi16(a2, a3);
                __m128i t4 = _mm_unpacklo_epi16(a4, a5), t5 = _mm_unpackhi_epi16(a4, a5);
                __m128i t6 = _mm_unpacklo_epi16(a6, a7), t7 = _mm_unpackhi_epi16(a6, a7);
                __m128i u0 = _mm_unpacklo_epi32(t0, t2), u1 = _mm_unpackhi_epi32(t0, t2);
                __m128i u2 = _mm_unpacklo_epi32(t1, t3), u3 = _mm_unpackhi_epi32(t1, t3);
                __m128i u4 = _mm_unpacklo_epi32(t4, t6), u5 = _mm_unpackhi_epi32(t4, t6);
                __m128i u6 = _mm_unpacklo_epi32(t5, t7), u7 = _mm_unpackhi_epi32(t5, t7);
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 0) * 32 + r0), _mm_unpacklo_epi64(u0, u4));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 1) * 32 + r0), _mm_unpackhi_epi64(u0, u4));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 2) * 32 + r0), _mm_unpacklo_epi64(u1, u5));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 3) * 32 + r0), _mm_unpackhi_epi64(u1, u5));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 4) * 32 + r0), _mm_unpacklo_epi64(u2, u6));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 5) * 32 + r0), _mm_unpackhi_epi64(u2, u6));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 6) * 32 + r0), _mm_unpacklo_epi64(u3, u7));
                _mm_storeu_si128((__m128i *)(void *)(dst + (c0 + 7) * 32 + r0), _mm_unpackhi_epi64(u3, u7));
            }
        }
        return;
    }
#endif
    for (int c = 0; c < cols; ++c) {
        uint16_t *drow = dst + c * 32;
        for (int r = 0; r < rows; ++r) drow[r] = src[r * 32 + c];
        for (int r = rows; r < 32; ++r) drow[r] = 0;
    }
}


/* -------------------------------------------------------------------------
 * Packed BF16 inference GEMM/GEMV over CPU_WPACK bf16 weights (see rt_gemm.h).
 *
 * Layout: ceil(N / 32) panels; panel p holds, for every k pair kk in [0, ceil(K / 2)), 32
 * columns of (w[n][2kk], w[n][2kk + 1]) bf16 pairs (128 bytes), so one vdpbf16ps lane j
 * accumulates column 32p + j from a broadcast activation pair. Weights round once to bf16
 * with rt_f32_to_bf16 (RNE, NaN quieted); odd K and missing columns are zero-padded.
 * Activations round to bf16 per call with hardware RNE (vcvtneps2bf16), and every output
 * accumulates in fp32 over ascending k pairs on one worker, so results are independent of
 * the thread count. Decode (M <= 12) streams each panel once; prefill blocks K in 1024-pair
 * chunks (K = 2048) so the panel chunk stays L2-resident across all 12-row strips of A.
 * ------------------------------------------------------------------------- */

#define RT_WPB_NR 32
_Static_assert(RT_WPB_NR == 32, "RT_WPB_NR pinned to W9A leaves");

/* Optional fused epilogue of a packed product: runs on the worker owning [c0, c1) after its
 * last K chunk while cache-hot; GEMM_EPI (rt_cpu_fused_ops.h) keeps exact unfused add/act bits. */
typedef void (*RtWpEpiFn)(const void *ctx, int64_t m, int64_t c0, int64_t c1);

/* Advises page-aligned interior (>= 4 MiB) for MADV_HUGEPAGE (placement-only THP hint on Genoa). */
#define RT_WP_HUGE_MIN_BYTES ((size_t)4 << 20)
_Static_assert(RT_WP_HUGE_MIN_BYTES == 4194304u, "RT_WP_HUGE_MIN_BYTES pinned to W9A leaves");
static void rt_wp_hugepage_hint(void *p, size_t bytes) {
    size_t pg = 4096u;
#if defined(__linux__) && defined(MADV_HUGEPAGE)
    static _Atomic size_t cached_pg = 0;
    pg = atomic_load_explicit(&cached_pg, memory_order_relaxed);
    if (pg == 0) {
        long r = sysconf(_SC_PAGESIZE);
        pg = (r > 0 && (size_t)r <= RT_WP_HUGE_MIN_BYTES) ? (size_t)r : 4096u;
        atomic_store_explicit(&cached_pg, pg, memory_order_relaxed);
    }
#endif
    RtBf16Range sp = {0, 0};
    if (bf16ffi_as_hugepage_span((int64_t)(uintptr_t)p, (int64_t)bytes, (int64_t)pg,
                                 (uint8_t *)&sp, (int64_t)sizeof(sp)) == 1) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
        (void)madvise((void *)(uintptr_t)sp.r0, (size_t)sp.r1, MADV_HUGEPAGE);
#endif
    }
}

/* Per-thread grow-only scratch for packed-kernel activation staging (bf16 rows, int8 rows and
 * their scales): inference steps reuse one buffer per calling thread instead of mapping and
 * faulting fresh pages on every GEMM. A thread-exit destructor frees it. */
typedef struct { void *ptr; size_t cap; } RtWpScratch;
static pthread_key_t rt_wp_scratch_key;
static pthread_once_t rt_wp_scratch_once = PTHREAD_ONCE_INIT;

static void rt_wp_scratch_free(void *p) {
    RtWpScratch *s = (RtWpScratch *)p;
    if (s) free(s->ptr);
    free(s);
}

static void rt_wp_scratch_init(void) {
    (void)pthread_key_create(&rt_wp_scratch_key, rt_wp_scratch_free);
}

/* Returns at least bytes of 64-byte aligned scratch owned by the calling thread, or NULL. */
static inline void *rt_wp_scratch(size_t bytes) {
    pthread_once(&rt_wp_scratch_once, rt_wp_scratch_init);
    RtWpScratch *s = (RtWpScratch *)pthread_getspecific(rt_wp_scratch_key);
    if (!s) {
        s = (RtWpScratch *)calloc(1, sizeof(*s));
        if (!s) return NULL;
        if (pthread_setspecific(rt_wp_scratch_key, s) != 0) { free(s); return NULL; }
    }
    if (bytes == 0) bytes = 1;
    if (bytes <= s->cap) return s->ptr;
    size_t cap = (size_t)bf16ffi_as_scratch_grow_cap((int64_t)bytes);
    if (cap == 0) return NULL;
    void *p = NULL;
    if (posix_memalign(&p, 64, cap) != 0 || !p) return NULL;
    free(s->ptr);
    s->ptr = p;
    s->cap = cap;
    return p;
}

/* ceil(n / d) for n >= 0 without the n + d - 1 overflow. */
static inline int64_t rt_wp_ceil(int64_t n, int64_t d) { return n <= 0 ? 0 : (n - 1) / d + 1; }

static inline int64_t rt_wpb_panels(int64_t n) { return rt_wp_ceil(n, RT_WPB_NR); }

/* Caps bandwidth-bound decode (M <= 4) at 1 worker per 256 KiB of weights to avoid pool overhead. */
#define RT_WP_DECODE_BYTES 262144.0
static inline int rt_wp_decode_cap(int nt, int64_t m, double weight_bytes) {
    uint64_t wb = 0;
    memcpy(&wb, &weight_bytes, sizeof(wb));
    return (int)bf16ffi_as_wp_decode_cap(nt, m, (int64_t)wb);
}

/* Bytes of a bf16 pack: panels x ceil(K / 2) pairs x 32 columns x 4 bytes. */
static bool rt_wpack_bf16_bytes(int64_t n, int64_t k, int64_t *out) {
    return out && bf16ffi_as_wpack_bf16_bytes(n, k, (uint8_t *)out, (int64_t)sizeof(*out)) == 1;
}

/* True when this build and this CPU can run the packed bf16 kernels. */
static bool rt_wpack_bf16_supported(void) {
#if RT_CPU_HAS_AVX512_BF16 && (defined(__GNUC__) || defined(__clang__))
    static int cached = -1;
    int v = __atomic_load_n(&cached, __ATOMIC_RELAXED);
    if (v < 0) {
        __builtin_cpu_init();
        v = __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bf16") ? 1 : 0;
        __atomic_store_n(&cached, v, __ATOMIC_RELAXED);
    }
    return v == 1;
#else
    return false;
#endif
}

typedef struct {
    const float *src;
    uint16_t *dst;
    int64_t n, k;
} RtWpbPackJob;

/* Packs panels [p0, p1) of the [N, K] f32 weight into pair-interleaved bf16. */
static void rt_wpb_pack_task(void *ctx, int tid, int nt) {
    const RtWpbPackJob *j = (const RtWpbPackJob *)ctx;
    int64_t np = rt_wpb_panels(j->n), kp = (j->k + 1) / 2;
    RtBf16Range pr = {0, 0};
    if (bf16ffi_as_work_range(np, tid, nt, (uint8_t *)&pr, (int64_t)sizeof(pr)) != 0) return;
    for (int64_t p = pr.r0; p < pr.r1; ++p) {
        uint16_t *dst = j->dst + (size_t)p * (size_t)kp * RT_WPB_NR * 2u;
        int64_t r0 = p * RT_WPB_NR;
        for (int64_t r = 0; r < RT_WPB_NR; ++r) {
            bool live = r0 + r < j->n;
            const float *srow = live ? j->src + (r0 + r) * j->k : NULL;
            for (int64_t kk = 0; kk < kp; ++kk) {
                int64_t c = 2 * kk;
                uint16_t lo = live ? rt_f32_to_bf16(srow[c]) : 0u;
                uint16_t hi = (live && c + 1 < j->k) ? rt_f32_to_bf16(srow[c + 1]) : 0u;
                dst[(kk * RT_WPB_NR + r) * 2] = lo;
                dst[(kk * RT_WPB_NR + r) * 2 + 1] = hi;
            }
        }
    }
}

/* Builds a bf16 pack of src into dst; false when the CPU lacks AVX-512_BF16. */
static bool rt_wpack_build_bf16(RtState *st, const float *src, uint8_t *dst, int64_t n, int64_t k) {
    if (!rt_wpack_bf16_supported()) return false;
    int64_t bytes = 0;
    if (rt_wpack_bf16_bytes(n, k, &bytes)) rt_wp_hugepage_hint(dst, (size_t)bytes);
    RtWpbPackJob j = { src, (uint16_t *)(void *)dst, n, k };
    rt_pool_init(&st->pool);
    int nt = st->pool.nthreads > 1 ? st->pool.nthreads : 1;
    if (nt > 1) rt_pool_run(&st->pool, nt, rt_wpb_pack_task, &j);
    else rt_wpb_pack_task(&j, 0, 1);
    return true;
}

#if RT_CPU_HAS_AVX512_BF16

/* MR x 32 bf16 microkernel over kp2 pairs: 2-way K-unrolled with branchless prefetch. */
#define RT_WPB_UKR(MR)                                                                           \
    static void rt_wpb_ukr_##MR(const uint16_t * restrict a, int64_t lda,                        \
                                const uint16_t * restrict w, float * restrict c,                 \
                                int64_t ldc, int64_t kp2, bool first, __mmask16 m0,              \
                                __mmask16 m1) {                                                  \
        __m512 acc0[MR], acc1[MR];                                                               \
        _Pragma("GCC unroll 16") for (int r = 0; r < MR; ++r) {                                  \
            acc0[r] = first ? _mm512_setzero_ps() : _mm512_maskz_loadu_ps(m0, c + r * ldc);      \
            acc1[r] = (first || !m1) ? _mm512_setzero_ps() : _mm512_maskz_loadu_ps(m1, c + r * ldc + 16); \
        }                                                                                        \
        int64_t kk = 0;                                                                          \
        int64_t kmain = kp2 > 8 ? kp2 - 8 : 0;                                                   \
        for (; kk + 2 <= kmain; kk += 2) {                                                       \
            _mm_prefetch((const char *)(w + (kk + 6) * 64), _MM_HINT_T0);                        \
            _mm_prefetch((const char *)(w + (kk + 6) * 64 + 32), _MM_HINT_T0);                   \
            _Pragma("GCC unroll 2") for (int u = 0; u < 2; ++u) {                                \
                __m512bh w0 = (__m512bh)_mm512_loadu_si512((const void *)(w + (kk + u) * 64));   \
                __m512bh w1 = (__m512bh)_mm512_loadu_si512((const void *)(w + (kk + u) * 64 + 32)); \
                _Pragma("GCC unroll 16") for (int r = 0; r < MR; ++r) {                          \
                    __m512bh av = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a + r * lda + 2 * (kk + u))); \
                    acc0[r] = _mm512_dpbf16_ps(acc0[r], av, w0);                                 \
                    acc1[r] = _mm512_dpbf16_ps(acc1[r], av, w1);                                 \
                }                                                                                \
            }                                                                                    \
        }                                                                                        \
        for (; kk < kp2; ++kk) {                                                                 \
            __m512bh w0 = (__m512bh)_mm512_loadu_si512((const void *)(w + kk * 64));             \
            __m512bh w1 = (__m512bh)_mm512_loadu_si512((const void *)(w + kk * 64 + 32));        \
            _Pragma("GCC unroll 16") for (int r = 0; r < MR; ++r) {                              \
                __m512bh av = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a + r * lda + 2 * kk)); \
                acc0[r] = _mm512_dpbf16_ps(acc0[r], av, w0);                                     \
                acc1[r] = _mm512_dpbf16_ps(acc1[r], av, w1);                                     \
            }                                                                                    \
        }                                                                                        \
        _Pragma("GCC unroll 16") for (int r = 0; r < MR; ++r) {                                  \
            _mm512_mask_storeu_ps(c + r * ldc, m0, acc0[r]);                                     \
            if (m1) _mm512_mask_storeu_ps(c + r * ldc + 16, m1, acc1[r]);                        \
        }                                                                                        \
    }
RT_WPB_UKR(1)
RT_WPB_UKR(2)
RT_WPB_UKR(3)
RT_WPB_UKR(4)
RT_WPB_UKR(5)
RT_WPB_UKR(6)
RT_WPB_UKR(7)
RT_WPB_UKR(8)
RT_WPB_UKR(9)
RT_WPB_UKR(10)
RT_WPB_UKR(11)
RT_WPB_UKR(12)
#undef RT_WPB_UKR

typedef void (*RtWpbUkr)(const uint16_t *, int64_t, const uint16_t *, float *, int64_t, int64_t, bool,
                         __mmask16, __mmask16);
static const RtWpbUkr rt_wpb_ukrs[13] = {
    NULL, rt_wpb_ukr_1, rt_wpb_ukr_2, rt_wpb_ukr_3, rt_wpb_ukr_4, rt_wpb_ukr_5, rt_wpb_ukr_6,
    rt_wpb_ukr_7, rt_wpb_ukr_8, rt_wpb_ukr_9, rt_wpb_ukr_10, rt_wpb_ukr_11, rt_wpb_ukr_12
};

/* MR x 64 bf16 microkernel pairing two adjacent full 32-column panels (wa, wb): keeps 24 ZMM
 * accumulators at MR = 6 (<= 8-way L1d associativity), halves activation broadcasts vs 12x32,
 * and preserves the exact ascending-K vdpbf16ps sequence per output element. */
#define RT_WPB_UKR64(MR)                                                                         \
    static void rt_wpb_ukr64_##MR(const uint16_t * restrict a, int64_t lda,                      \
                                  const uint16_t * restrict wa, const uint16_t * restrict wb,    \
                                  float * restrict c, int64_t ldc, int64_t kp2, bool first) {    \
        __m512 acc0[MR], acc1[MR], acc2[MR], acc3[MR];                                           \
        _Pragma("GCC unroll 8") for (int r = 0; r < MR; ++r) {                                   \
            acc0[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc);                \
            acc1[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 16);           \
            acc2[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 32);           \
            acc3[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 48);           \
        }                                                                                        \
        int64_t kk = 0;                                                                          \
        int64_t kmain = kp2 > 8 ? kp2 - 8 : 0;                                                   \
        for (; kk + 2 <= kmain; kk += 2) {                                                       \
            _mm_prefetch((const char *)(wa + (kk + 6) * 64), _MM_HINT_T0);                       \
            _mm_prefetch((const char *)(wa + (kk + 6) * 64 + 32), _MM_HINT_T0);                  \
            _mm_prefetch((const char *)(wb + (kk + 6) * 64), _MM_HINT_T0);                       \
            _mm_prefetch((const char *)(wb + (kk + 6) * 64 + 32), _MM_HINT_T0);                  \
            _Pragma("GCC unroll 2") for (int u = 0; u < 2; ++u) {                                \
                const uint16_t *wau = wa + (kk + u) * 64;                                        \
                const uint16_t *wbu = wb + (kk + u) * 64;                                        \
                __m512bh w0 = (__m512bh)_mm512_loadu_si512((const void *)wau);                   \
                __m512bh w1 = (__m512bh)_mm512_loadu_si512((const void *)(wau + 32));            \
                __m512bh w2 = (__m512bh)_mm512_loadu_si512((const void *)wbu);                   \
                __m512bh w3 = (__m512bh)_mm512_loadu_si512((const void *)(wbu + 32));            \
                _Pragma("GCC unroll 8") for (int r = 0; r < MR; ++r) {                           \
                    __m512bh av = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a + r * lda + 2 * (kk + u))); \
                    acc0[r] = _mm512_dpbf16_ps(acc0[r], av, w0);                                 \
                    acc1[r] = _mm512_dpbf16_ps(acc1[r], av, w1);                                 \
                    acc2[r] = _mm512_dpbf16_ps(acc2[r], av, w2);                                 \
                    acc3[r] = _mm512_dpbf16_ps(acc3[r], av, w3);                                 \
                }                                                                                \
            }                                                                                    \
        }                                                                                        \
        for (; kk < kp2; ++kk) {                                                                 \
            const uint16_t *wau = wa + kk * 64;                                                  \
            const uint16_t *wbu = wb + kk * 64;                                                  \
            __m512bh w0 = (__m512bh)_mm512_loadu_si512((const void *)wau);                       \
            __m512bh w1 = (__m512bh)_mm512_loadu_si512((const void *)(wau + 32));                \
            __m512bh w2 = (__m512bh)_mm512_loadu_si512((const void *)wbu);                       \
            __m512bh w3 = (__m512bh)_mm512_loadu_si512((const void *)(wbu + 32));                \
            _Pragma("GCC unroll 8") for (int r = 0; r < MR; ++r) {                               \
                __m512bh av = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a + r * lda + 2 * kk)); \
                acc0[r] = _mm512_dpbf16_ps(acc0[r], av, w0);                                     \
                acc1[r] = _mm512_dpbf16_ps(acc1[r], av, w1);                                     \
                acc2[r] = _mm512_dpbf16_ps(acc2[r], av, w2);                                     \
                acc3[r] = _mm512_dpbf16_ps(acc3[r], av, w3);                                     \
            }                                                                                    \
        }                                                                                        \
        _Pragma("GCC unroll 8") for (int r = 0; r < MR; ++r) {                                   \
            _mm512_storeu_ps(c + r * ldc,      acc0[r]);                                         \
            _mm512_storeu_ps(c + r * ldc + 16, acc1[r]);                                         \
            _mm512_storeu_ps(c + r * ldc + 32, acc2[r]);                                         \
            _mm512_storeu_ps(c + r * ldc + 48, acc3[r]);                                         \
        }                                                                                        \
    }
RT_WPB_UKR64(1)
RT_WPB_UKR64(2)
RT_WPB_UKR64(3)
RT_WPB_UKR64(4)
RT_WPB_UKR64(5)
RT_WPB_UKR64(6)
#undef RT_WPB_UKR64

typedef void (*RtWpbUkr64)(const uint16_t *, int64_t, const uint16_t *, const uint16_t *,
                           float *, int64_t, int64_t, bool);
static const RtWpbUkr64 rt_wpb_ukrs64[7] = {
    NULL, rt_wpb_ukr64_1, rt_wpb_ukr64_2, rt_wpb_ukr64_3, rt_wpb_ukr64_4, rt_wpb_ukr64_5,
    rt_wpb_ukr64_6
};

/* 4 x 96 bf16 microkernel pairing three adjacent full 32-column panels (wa, wb, wc) for B=4
 * continuous-batch decode: fills 24 ZMM accumulators (6 weight loads + 4 A broadcasts = 10 loads
 * per 24 vdpbf16ps, matching 6x64 arithmetic intensity at M=4). */
static void rt_wpb_ukr96_4(const uint16_t * restrict a, int64_t lda,
                           const uint16_t * restrict wa, const uint16_t * restrict wb,
                           const uint16_t * restrict wc, float * restrict c, int64_t ldc,
                           int64_t kp2, bool first) {
    __m512 acc0[4], acc1[4], acc2[4], acc3[4], acc4[4], acc5[4];
    _Pragma("GCC unroll 4") for (int r = 0; r < 4; ++r) {
        acc0[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc);
        acc1[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 16);
        acc2[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 32);
        acc3[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 48);
        acc4[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 64);
        acc5[r] = first ? _mm512_setzero_ps() : _mm512_loadu_ps(c + r * ldc + 80);
    }
    int64_t kk = 0;
    int64_t kmain = kp2 > 8 ? kp2 - 8 : 0;
    for (; kk + 2 <= kmain; kk += 2) {
        _mm_prefetch((const char *)(wa + (kk + 6) * 64), _MM_HINT_T0);
        _mm_prefetch((const char *)(wa + (kk + 6) * 64 + 32), _MM_HINT_T0);
        _mm_prefetch((const char *)(wb + (kk + 6) * 64), _MM_HINT_T0);
        _mm_prefetch((const char *)(wb + (kk + 6) * 64 + 32), _MM_HINT_T0);
        _mm_prefetch((const char *)(wc + (kk + 6) * 64), _MM_HINT_T0);
        _mm_prefetch((const char *)(wc + (kk + 6) * 64 + 32), _MM_HINT_T0);
        _Pragma("GCC unroll 2") for (int u = 0; u < 2; ++u) {
            const uint16_t *wau = wa + (kk + u) * 64;
            const uint16_t *wbu = wb + (kk + u) * 64;
            const uint16_t *wcu = wc + (kk + u) * 64;
            __m512bh w0 = (__m512bh)_mm512_loadu_si512((const void *)wau);
            __m512bh w1 = (__m512bh)_mm512_loadu_si512((const void *)(wau + 32));
            __m512bh w2 = (__m512bh)_mm512_loadu_si512((const void *)wbu);
            __m512bh w3 = (__m512bh)_mm512_loadu_si512((const void *)(wbu + 32));
            __m512bh w4 = (__m512bh)_mm512_loadu_si512((const void *)wcu);
            __m512bh w5 = (__m512bh)_mm512_loadu_si512((const void *)(wcu + 32));
            _Pragma("GCC unroll 4") for (int r = 0; r < 4; ++r) {
                __m512bh av = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a + r * lda + 2 * (kk + u)));
                acc0[r] = _mm512_dpbf16_ps(acc0[r], av, w0);
                acc1[r] = _mm512_dpbf16_ps(acc1[r], av, w1);
                acc2[r] = _mm512_dpbf16_ps(acc2[r], av, w2);
                acc3[r] = _mm512_dpbf16_ps(acc3[r], av, w3);
                acc4[r] = _mm512_dpbf16_ps(acc4[r], av, w4);
                acc5[r] = _mm512_dpbf16_ps(acc5[r], av, w5);
            }
        }
    }
    for (; kk < kp2; ++kk) {
        const uint16_t *wau = wa + kk * 64;
        const uint16_t *wbu = wb + kk * 64;
        const uint16_t *wcu = wc + kk * 64;
        __m512bh w0 = (__m512bh)_mm512_loadu_si512((const void *)wau);
        __m512bh w1 = (__m512bh)_mm512_loadu_si512((const void *)(wau + 32));
        __m512bh w2 = (__m512bh)_mm512_loadu_si512((const void *)wbu);
        __m512bh w3 = (__m512bh)_mm512_loadu_si512((const void *)(wbu + 32));
        __m512bh w4 = (__m512bh)_mm512_loadu_si512((const void *)wcu);
        __m512bh w5 = (__m512bh)_mm512_loadu_si512((const void *)(wcu + 32));
        _Pragma("GCC unroll 4") for (int r = 0; r < 4; ++r) {
            __m512bh av = (__m512bh)_mm512_set1_epi32((int)rt_bf16_load_pair_u32(a + r * lda + 2 * kk));
            acc0[r] = _mm512_dpbf16_ps(acc0[r], av, w0);
            acc1[r] = _mm512_dpbf16_ps(acc1[r], av, w1);
            acc2[r] = _mm512_dpbf16_ps(acc2[r], av, w2);
            acc3[r] = _mm512_dpbf16_ps(acc3[r], av, w3);
            acc4[r] = _mm512_dpbf16_ps(acc4[r], av, w4);
            acc5[r] = _mm512_dpbf16_ps(acc5[r], av, w5);
        }
    }
    _Pragma("GCC unroll 4") for (int r = 0; r < 4; ++r) {
        _mm512_storeu_ps(c + r * ldc,      acc0[r]);
        _mm512_storeu_ps(c + r * ldc + 16, acc1[r]);
        _mm512_storeu_ps(c + r * ldc + 32, acc2[r]);
        _mm512_storeu_ps(c + r * ldc + 48, acc3[r]);
        _mm512_storeu_ps(c + r * ldc + 64, acc4[r]);
        _mm512_storeu_ps(c + r * ldc + 80, acc5[r]);
    }
}

typedef struct {
    const float *a32;
    uint16_t *abf;
    const uint16_t *wp;
    float *c;
    int64_t m, n, k, kp, kc;
    RtWpEpiFn epi;
    const void *epi_ctx;
    int64_t np, strips64, strips32;
    int64_t chunk;        /* > 0: decode-sized product whose panels workers claim in chunks of this size */
    _Atomic int64_t next; /* first unclaimed panel when chunk > 0 */
    bool fuse_cvt;        /* convert A -> abf inside the GEMM pool run before a one-shot barrier */
    RtBf16Barrier bar;
} RtWpbGemm;

/* Rounds rows [r0, r1) of A to bf16 pairs (zero pad at odd K). */
static void rt_wpb_cvt_rows(const RtWpbGemm *g, int64_t r0, int64_t r1) {
    for (int64_t r = r0; r < r1; ++r) {
        const float *src = g->a32 + r * g->k;
        uint16_t *dst = g->abf + r * 2 * g->kp;
        int64_t j = 0;
        for (; j + 16 <= g->k; j += 16)
            _mm256_storeu_si256((__m256i *)(void *)(dst + j), (__m256i)_mm512_cvtneps_pbh(_mm512_loadu_ps(src + j)));
        if (j < g->k) {
            /* Masked load + full conversion into a stack row keeps the tail on AVX-512F + BF16 only
             * (no BW/VL masked 16-bit store) with the same hardware rounding as the body. */
            __mmask16 mk = (__mmask16)((1u << (g->k - j)) - 1u);
            uint16_t tail[16];
            _mm256_storeu_si256((__m256i *)(void *)tail, (__m256i)_mm512_cvtneps_pbh(_mm512_maskz_loadu_ps(mk, src + j)));
            memcpy(dst + j, tail, (size_t)(g->k - j) * sizeof(uint16_t));
        }
        for (int64_t p = g->k; p < 2 * g->kp; ++p) dst[p] = 0u;
    }
}

/* Computes panel p over pairs [k0, k0 + kc) for every row strip, then runs the epilogue hook
 * on the panel's columns once its last K chunk is stored. */
static void rt_wpb_panel(const RtWpbGemm *g, int64_t p, int64_t k0, int64_t kc, int64_t strips) {
    int64_t c0 = p * RT_WPB_NR;
    int64_t nc = g->n - c0 < RT_WPB_NR ? g->n - c0 : RT_WPB_NR;
    __mmask16 m0 = nc >= 16 ? (__mmask16)0xFFFF : (__mmask16)((1u << nc) - 1u);
    __mmask16 m1 = nc >= 32 ? (__mmask16)0xFFFF : nc <= 16 ? (__mmask16)0 : (__mmask16)((1u << (nc - 16)) - 1u);
    const uint16_t *wp = g->wp + ((size_t)p * (size_t)g->kp + (size_t)k0) * RT_WPB_NR * 2u;
    for (int64_t s = 0; s < strips; ++s) {
        int64_t r0 = g->m * s / strips, r1 = g->m * (s + 1) / strips;
        rt_wpb_ukrs[r1 - r0](g->abf + r0 * 2 * g->kp + 2 * k0, 2 * g->kp, wp, g->c + r0 * g->n + c0,
                             g->n, kc, k0 == 0, m0, m1);
    }
    if (g->epi && k0 + kc >= g->kp) g->epi(g->epi_ctx, g->m, c0, c0 + nc);
}

/* Computes two adjacent full 32-column panels [p, p+1] using MR x 64 microkernels. */
static void rt_wpb_pair64(const RtWpbGemm *g, int64_t p, int64_t k0, int64_t kc, int64_t strips64) {
    int64_t c0 = p * RT_WPB_NR;
    const size_t pstride = (size_t)g->kp * RT_WPB_NR * 2u;
    const uint16_t *wa = g->wp + (size_t)p * pstride + (size_t)k0 * RT_WPB_NR * 2u;
    const uint16_t *wb = wa + pstride;
    for (int64_t s = 0; s < strips64; ++s) {
        int64_t r0 = g->m * s / strips64, r1 = g->m * (s + 1) / strips64;
        rt_wpb_ukrs64[r1 - r0](g->abf + r0 * 2 * g->kp + 2 * k0, 2 * g->kp, wa, wb,
                               g->c + r0 * g->n + c0, g->n, kc, k0 == 0);
    }
    if (g->epi && k0 + kc >= g->kp) g->epi(g->epi_ctx, g->m, c0, c0 + 2 * RT_WPB_NR);
}

/* Computes panel range [p0, p1) for K-pair chunk [k0, k0 + kc), pairing 4x96 for M=4 and 6x64 otherwise. */
static void rt_wpb_range_kc(const RtWpbGemm *g, int64_t p0, int64_t p1, int64_t k0, int64_t kc,
                            int64_t strips64, int64_t strips32) {
    const size_t pstride = (size_t)g->kp * RT_WPB_NR * 2u;
    for (int64_t p = p0; p < p1; ) {
        int64_t c0 = p * RT_WPB_NR;
        if (g->m == 4 && p + 2 < p1 && g->n - c0 >= 3 * RT_WPB_NR) {
            const uint16_t *wa = g->wp + (size_t)p * pstride + (size_t)k0 * RT_WPB_NR * 2u;
            const uint16_t *wb = wa + pstride;
            const uint16_t *wc = wb + pstride;
            rt_wpb_ukr96_4(g->abf + 2 * k0, 2 * g->kp, wa, wb, wc, g->c + c0, g->n, kc, k0 == 0);
            if (g->epi && k0 + kc >= g->kp) g->epi(g->epi_ctx, 4, c0, c0 + 3 * RT_WPB_NR);
            p += 3;
        } else if (p + 1 < p1 && g->n - c0 >= 2 * RT_WPB_NR) {
            rt_wpb_pair64(g, p, k0, kc, strips64);
            p += 2;
        } else {
            rt_wpb_panel(g, p, k0, kc, strips32);
            p += 1;
        }
    }
}

/* Decode-sized products (M <= 12, one K chunk, chunk > 0) claim panel chunks from a shared counter.
 * Larger products keep one contiguous panel range per worker, K blocked in kc-pair chunks. */
static void rt_wpb_gemm_task(void *ctx, int tid, int nt) {
    RtWpbGemm *g = (RtWpbGemm *)ctx;
    if (g->fuse_cvt) {
        RtBf16Range rr = {0, 0};
        if (bf16ffi_as_work_range(g->m, tid, nt, (uint8_t *)&rr, (int64_t)sizeof(rr)) == 0)
            rt_wpb_cvt_rows(g, rr.r0, rr.r1);
        rt_bf16_barrier_wait(&g->bar, nt);
    }
    if (g->chunk > 0) {
        for (;;) {
            int64_t p0 = atomic_fetch_add_explicit(&g->next, g->chunk, memory_order_relaxed);
            if (p0 >= g->np) return;
            int64_t p1 = g->np - p0 < g->chunk ? g->np : p0 + g->chunk;
            rt_wpb_range_kc(g, p0, p1, 0, g->kp, g->strips64, g->strips32);
        }
    }
    RtBf16Range pr = {0, 0};
    if (bf16ffi_as_wpb_worker_range(g->np, tid, nt, (uint8_t *)&pr, (int64_t)sizeof(pr)) != 0) return;
    for (int64_t k0 = 0; k0 < g->kp; k0 += g->kc) {
        int64_t kc = g->kp - k0 < g->kc ? g->kp - k0 : g->kc;
        rt_wpb_range_kc(g, pr.r0, pr.r1, k0, kc, g->strips64, g->strips32);
    }
}
#endif

/* C[M, N] = bf16(A)[M, K] @ W^T over a bf16 pack, then epi (when set) on each finished column
 * block; false (C untouched) when the kernels or the activation scratch are unavailable. */
static bool rt_wp_bf16_gemm_epi(RtState *st, const float *a, const uint8_t *wp, float *c,
                                int64_t m, int64_t n, int64_t k, RtWpEpiFn epi, const void *epi_ctx) {
#if RT_CPU_HAS_AVX512_BF16
    if (!rt_wpack_bf16_supported()) return false;
    /* Tiny single-worker decode fast path (m*n*k < 262144, gt == 1, bf_kc == kp) avoids planner FFI overhead. */
    if (m > 0 && n > 0 && k > 0 && n <= 4096 && k <= 4096 &&
        (m <= 12 || (m <= 256 && k <= 256)) && m * n * k < 262144) {
        int64_t kp = (k + 1) >> 1, np = (n + 31) >> 5;
        uint16_t *abf = (uint16_t *)rt_wp_scratch((size_t)m * (size_t)kp * 4u);
        if (!abf) return false;
        RtWpbGemm g = { .a32 = a, .abf = abf, .wp = (const uint16_t *)(const void *)wp, .c = c,
                        .m = m, .n = n, .k = k, .kp = kp, .kc = kp, .epi = epi, .epi_ctx = epi_ctx,
                        .np = np, .strips64 = (m + 5) / 6, .strips32 = (m + 11) / 12 };
        rt_wpb_cvt_rows(&g, 0, m);
        rt_wpb_range_kc(&g, 0, np, 0, kp, g.strips64, g.strips32);
        return true;
    }
    rt_pool_init(&st->pool);
    RtBf16WpbPlan pl = {0};
    if (bf16ffi_as_wpb_gemm_plan(m, n, k, st->pool.nthreads, (uint8_t *)&pl, (int64_t)sizeof(pl)) != 0)
        return false;
    uint16_t *abf = (uint16_t *)rt_wp_scratch((size_t)pl.abytes);
    if (!abf) return false;
    RtWpbGemm g;
    memset(&g, 0, sizeof(g));
    g.a32 = a; g.abf = abf; g.wp = (const uint16_t *)(const void *)wp; g.c = c;
    g.m = m; g.n = n; g.k = k; g.kp = pl.kp; g.kc = pl.bf_kc;
    g.epi = epi; g.epi_ctx = epi_ctx; g.np = pl.np; g.strips64 = pl.strips64;
    g.strips32 = pl.strips32; g.chunk = pl.chunk;
    if (pl.chunk > 0) atomic_store_explicit(&g.next, 0, memory_order_relaxed);
    if (pl.fuse_cvt) {
        g.fuse_cvt = true;
        rt_pool_run(&st->pool, (int)pl.gt, rt_wpb_gemm_task, &g);
    } else {
        rt_wpb_cvt_rows(&g, 0, m);
        if (pl.gt > 1) rt_pool_run(&st->pool, (int)pl.gt, rt_wpb_gemm_task, &g);
        else for (int64_t k0 = 0; k0 < g.kp; k0 += g.kc)
            rt_wpb_range_kc(&g, 0, g.np, k0, g.kp - k0 < g.kc ? g.kp - k0 : g.kc, g.strips64, g.strips32);
    }
    return true;
#else
    (void)st; (void)a; (void)wp; (void)c; (void)m; (void)n; (void)k; (void)epi; (void)epi_ctx;
    return false;
#endif
}

/* C[M, N] = bf16(A)[M, K] @ W^T over a bf16 pack; false when the kernels are unavailable. */
static bool rt_wp_bf16_gemm(RtState *st, const float *a, const uint8_t *wp, float *c,
                            int64_t m, int64_t n, int64_t k) {
    return rt_wp_bf16_gemm_epi(st, a, wp, c, m, n, k, NULL, NULL);
}

#endif /* ALIEN_ML_RT_CPU_BF16_H */
