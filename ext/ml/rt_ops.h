#ifndef ALIEN_ML_RT_OPS_H
#define ALIEN_ML_RT_OPS_H

#include <float.h>

#if defined(__AVX512F__) || defined(__AVX2__) || defined(__SSE2__)
#include <immintrin.h>
#endif

#if defined(__AVX512F__)
/* Fast (<= 3.01 ULP max error) AVX-512F expf for |x| <= 87.0f (caller guards larger/NaN lanes). */
static inline __m512 rt_avx512_exp_ps(__m512 x) {
    const __m512 inv_ln2 = _mm512_set1_ps(1.44269504088896341f);
    const __m512 ln2_hi  = _mm512_set1_ps(0.693359375f);
    const __m512 ln2_lo  = _mm512_set1_ps(-2.12194440e-4f);
    __m512 fx = _mm512_roundscale_ps(_mm512_mul_ps(x, inv_ln2),
                                     _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512 r = _mm512_sub_ps(x, _mm512_mul_ps(fx, ln2_hi));
    r = _mm512_sub_ps(r, _mm512_mul_ps(fx, ln2_lo));
    __m512 p = _mm512_set1_ps(1.3888889e-3f);
    p = _mm512_add_ps(_mm512_mul_ps(p, r), _mm512_set1_ps(8.3333338e-3f));
    p = _mm512_add_ps(_mm512_mul_ps(p, r), _mm512_set1_ps(4.1666668e-2f));
    p = _mm512_add_ps(_mm512_mul_ps(p, r), _mm512_set1_ps(1.6666667e-1f));
    p = _mm512_add_ps(_mm512_mul_ps(p, r), _mm512_set1_ps(5.0000000e-1f));
    p = _mm512_add_ps(_mm512_mul_ps(p, r), _mm512_set1_ps(1.0f));
    p = _mm512_add_ps(_mm512_mul_ps(p, r), _mm512_set1_ps(1.0f));
    __m512i ki = _mm512_cvtps_epi32(fx);
    __m512i pow2i = _mm512_slli_epi32(_mm512_add_epi32(ki, _mm512_set1_epi32(127)), 23);
    return _mm512_mul_ps(p, _mm512_castsi512_ps(pow2i));
}

static inline float rt_avx512_hsum_ps(__m512 v) {
    /* Use 128-bit extracts so this path needs AVX-512F, not AVX-512DQ. */
    __m128 lo4 = _mm_add_ps(_mm512_castps512_ps128(v), _mm512_extractf32x4_ps(v, 2));
    __m128 hi4 = _mm_add_ps(_mm512_extractf32x4_ps(v, 1), _mm512_extractf32x4_ps(v, 3));
    __m128 s4 = _mm_add_ps(lo4, hi4);
    __m128 shuf = _mm_movehdup_ps(s4);
    s4 = _mm_add_ps(s4, shuf);
    shuf = _mm_movehl_ps(shuf, s4);
    s4 = _mm_add_ss(s4, shuf);
    return _mm_cvtss_f32(s4);
}

/* Reduce four dot products with the same addition tree as rt_avx512_hsum_ps.
 * Fold quarters 0+2 and 1+3, then keep one sum per 128-bit lane in dot order. */
static inline __m128 rt_avx512_hsum4_ps(__m512 a, __m512 b, __m512 c, __m512 d) {
    __m512 ab = _mm512_add_ps(_mm512_shuffle_f32x4(a, b, _MM_SHUFFLE(1, 0, 1, 0)),
                               _mm512_shuffle_f32x4(a, b, _MM_SHUFFLE(3, 2, 3, 2)));
    __m512 cd = _mm512_add_ps(_mm512_shuffle_f32x4(c, d, _MM_SHUFFLE(1, 0, 1, 0)),
                               _mm512_shuffle_f32x4(c, d, _MM_SHUFFLE(3, 2, 3, 2)));
    __m512 v = _mm512_add_ps(_mm512_shuffle_f32x4(ab, cd, _MM_SHUFFLE(2, 0, 2, 0)),
                              _mm512_shuffle_f32x4(ab, cd, _MM_SHUFFLE(3, 1, 3, 1)));
    v = _mm512_add_ps(v, _mm512_shuffle_ps(v, v, _MM_SHUFFLE(2, 3, 0, 1)));
    v = _mm512_add_ps(v, _mm512_shuffle_ps(v, v, _MM_SHUFFLE(1, 0, 3, 2)));
    return _mm512_castps512_ps128(_mm512_maskz_compress_ps(0x1111u, v));
}

static inline void rt_avx512_hsum4_store_ps(__m512 a, __m512 b, __m512 c, __m512 d, float out[4]) {
    _mm_storeu_ps(out, rt_avx512_hsum4_ps(a, b, c, d));
}
#endif

static inline bool rt_op_err(char *errcode, char *errbuf, size_t errsz,
                             const char *code, const char *msg) {
    if (errcode) strcpy(errcode, code);
    if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s", msg);
    return false;
}

static inline bool rt_is_std_dtype(RtDtype dt) {
    return dt == DT_F32 || dt == DT_F64 || dt == DT_F16 || dt == DT_BF16 ||
           dt == DT_I32 || dt == DT_U32 || dt == DT_I64 || dt == DT_U64 ||
           dt == DT_BOOL || dt == DT_U8;
}

/* True for the integer-like dtypes (including bool) that cast with modular rules. */
static inline bool rt_is_int_dtype(RtDtype dt) {
    return dt == DT_I32 || dt == DT_U32 || dt == DT_I64 || dt == DT_U64 ||
           dt == DT_BOOL || dt == DT_U8;
}

/* Cold planning, validation and hashing paths live in the freestanding zero-UND Typed Alien-S leaf
 * ext/ml/kernels/rt_ops_plan_leaves.aln (every bulk data loop stays inline C below). Each (ptr, nbytes) pair is a
 * bounds-checked byte slice; each leaf returns 1 = VALID or a negative error code. Builds without the leaf object
 * compile fail-closed abort() stubs instead. */
#ifdef ALIEN_ML_HAVE_RT_OPS_LEAVES
extern int64_t mlops_copy_strided_plan(int64_t rank, const void *shape, int64_t shape_n, const void *ist, int64_t ist_n,
                                       const void *ost, int64_t ost_n, void *pb, int64_t pb_n);
extern int64_t mlops_csr_validate(const void *offs, int64_t offs_n, int64_t nb, int64_t lim, const void *vals, int64_t vals_n,
                                  int64_t vmax, int64_t flags);
extern int64_t mlops_kv_slot_hash(int64_t flat, int64_t mask);
extern int64_t mlops_kv_validate_copies(const void *cops, int64_t cops_n, int64_t nc, int64_t nblk, int64_t bsz,
                                        void *sb, int64_t sb_n, void *db, int64_t db_n, int64_t nw);
extern int64_t mlops_kv_validate_slots_small(const void *smap, int64_t smap_n, int64_t nt, int64_t nblk, int64_t bsz);
extern int64_t mlops_kv_validate_slots_bitset(const void *smap, int64_t smap_n, int64_t nt, int64_t nblk, int64_t bsz,
                                              void *bits, int64_t bits_n);
extern int64_t mlops_kv_validate_slots_hash(const void *smap, int64_t smap_n, int64_t nt, int64_t nblk, int64_t bsz,
                                            void *ht, int64_t ht_n, int64_t cap);
extern int64_t mlops_paged_attn_validate(const void *ql, int64_t ql_n, const void *sl, int64_t sl_n, const void *bt,
                                         int64_t bt_n, void *pb, int64_t pb_n);
#else
static inline int64_t mlops_fail_stub(int64_t tag, ...) { (void)tag; abort(); }
#define mlops_copy_strided_plan(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_csr_validate(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_kv_slot_hash(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_kv_validate_copies(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_kv_validate_slots_small(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_kv_validate_slots_bitset(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_kv_validate_slots_hash(...) (mlops_fail_stub(0, __VA_ARGS__))
#define mlops_paged_attn_validate(...) (mlops_fail_stub(0, __VA_ARGS__))
#endif

/* Fail-closed leaf status normalizer: VALID (1) -> 0, any other non-negative value -> -1, negative codes unchanged. */
static inline int64_t mlops_rc_norm(int64_t rc) { return rc == 1 ? 0 : (rc >= 0 ? -1 : rc); }

/* CSR check of offsets[0..nb] (monotonic, within [0, lim]) and, when vals is non-NULL, of every referenced index of
 * vals against [0, vmax): 0 when valid, -1 bad first offset, -3 bad later offset, -2 bad value index. Leaf flags:
 * bit 0 i32 offsets, bit 1 i32 values, bit 2 check values. */
static inline int64_t rt_csr_check(const RtSlot *offsets, int64_t nb, int64_t lim, const RtSlot *vals, int64_t vmax) {
    int64_t flags = (offsets->dtype == DT_I32) | (vals ? ((vals->dtype == DT_I32) << 1) | 4 : 0);
    return mlops_rc_norm(mlops_csr_validate(offsets->host_ptr, (int64_t)offsets->nbytes, nb, lim, vals ? vals->host_ptr : NULL,
                                            vals ? (int64_t)vals->nbytes : 0, vmax, flags));
}

/* IEEE bit patterns and trap-free integer ordering/classification helpers: for non-negative
 * floats the integer order is the numeric order, and every NaN or infinity sorts above every
 * finite value, so range, sign, max/min, relu and NaN tests on them never touch the FPU (a
 * compiler may turn a quiet FP compare into a signaling one or vmaxps/vmaxpd, raising FE_INVALID). */
static inline uint32_t rt_f32_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static inline uint32_t rt_f32_abs_bits(float x) {
    return rt_f32_bits(x) & 0x7fffffffu;
}

static inline uint64_t rt_f64_bits(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static inline uint64_t rt_f64_abs_bits(double x) {
    return rt_f64_bits(x) & UINT64_C(0x7fffffffffffffff);
}

static inline uint32_t rt_f64_hi32(const double *p) {
    uint32_t h;
#if (defined(__FLOAT_WORD_ORDER__) && __FLOAT_WORD_ORDER__ == __ORDER_BIG_ENDIAN__) || \
    (!defined(__FLOAT_WORD_ORDER__) && defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
    memcpy(&h, (const char *)p, sizeof h);
#else
    memcpy(&h, (const char *)p + 4, sizeof h);
#endif
    return h;
}

/* Trap-free ReLU and <= 0.0f predicate in pure integer bit arithmetic:
 * negative non-NaNs occupy [0x80000000, 0xff800000] (f32) / [0x8000..., 0xfff0...] (f64). */
static inline float rt_relu_f32(float x) {
    uint32_t u = rt_f32_bits(x);
    return (u - 0x80000000u) <= 0x7f800000u ? 0.0f : x;
}

static inline double rt_relu_f64(double x) {
    uint64_t u = rt_f64_bits(x);
    return (u - UINT64_C(0x8000000000000000)) <= UINT64_C(0x7ff0000000000000) ? 0.0 : x;
}

static inline bool rt_f32_le_zero(float x) {
    uint32_t u = rt_f32_bits(x);
    return u == 0u || (u - 0x80000000u) <= 0x7f800000u;
}

#if defined(__AVX512F__)
static inline __m512 rt_avx512_relu_ps(__m512 vx) {
    __m512i vxi = _mm512_castps_si512(vx);
    __mmask16 keep = _mm512_cmpgt_epi32_mask(vxi, _mm512_set1_epi32(-0x00800000));
    return _mm512_castsi512_ps(_mm512_maskz_mov_epi32(keep, vxi));
}

static inline __m512d rt_avx512_relu_pd(__m512d vx) {
    __m512i vxi = _mm512_castpd_si512(vx);
    __mmask8 keep = _mm512_cmpgt_epi64_mask(vxi, _mm512_set1_epi64(-INT64_C(0x0010000000000000)));
    return _mm512_castsi512_pd(_mm512_maskz_mov_epi64(keep, vxi));
}

static inline __mmask16 rt_avx512_le_zero_mask_ps(__m512 vz) {
    __m512i vzi = _mm512_castps_si512(vz);
    return _mm512_cmple_epi32_mask(vzi, _mm512_set1_epi32(-0x00800000)) |
           _mm512_cmpeq_epi32_mask(vzi, _mm512_setzero_si512());
}
#endif

static inline float rt_f32_from_bits(uint32_t u) {
    float x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static inline double rt_f64_from_bits(uint64_t u) {
    double x;
    memcpy(&x, &u, sizeof x);
    return x;
}

/* Pure-integer IEEE-754 total-order keys (strictly monotonic on non-NaNs with +0.0 > -0.0;
 * +NaN maps > +Inf key, -NaN maps < -Inf key; self-inverse via unkey). Used uniformly across
 * all compilers so auto-vectorization cannot speculate signaling FP compares across NaN checks. */
static inline int32_t rt_f32_ord_key(uint32_t u) {
    return (int32_t)(u ^ ((0u - (u >> 31)) & 0x7fffffffu));
}

static inline uint32_t rt_f32_unkey(int32_t k) {
    uint32_t u = (uint32_t)k;
    return u ^ ((0u - (u >> 31)) & 0x7fffffffu);
}

static inline int32_t rt_f32_ord_key_nanmax(uint32_t u) {
    int32_t k = rt_f32_ord_key(u);
    return (u & 0x7fffffffu) > 0x7f800000u ? INT32_MAX : k;
}

static inline int64_t rt_f64_ord_key(uint64_t u) {
    return (int64_t)(u ^ ((UINT64_C(0) - (u >> 63)) & UINT64_C(0x7fffffffffffffff)));
}

static inline uint64_t rt_f64_unkey(int64_t k) {
    uint64_t u = (uint64_t)k;
    return u ^ ((UINT64_C(0) - (u >> 63)) & UINT64_C(0x7fffffffffffffff));
}

static inline int64_t rt_f64_ord_key_nanmax(uint64_t u) {
    int64_t k = rt_f64_ord_key(u);
    return (u & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000) ? INT64_MAX : k;
}

static inline int16_t rt_u16_ord_key(uint16_t u) {
    uint32_t x = u;
    return (int16_t)(x ^ ((0u - (x >> 15)) & 0x7fffu));
}

static inline uint16_t rt_u16_unkey(int16_t k) {
    uint32_t x = (uint16_t)k;
    return (uint16_t)(x ^ ((0u - (x >> 15)) & 0x7fffu));
}

#if defined(__AVX512F__)
static inline __m512i rt_ops_f32_key512(__m512i v, __m512i v7fff) {
    return _mm512_ternarylogic_epi32(v, _mm512_srai_epi32(v, 31), v7fff, 0x78);
}

static inline __m512i rt_ops_f64_key512(__m512i v, __m512i v7fff) {
    return _mm512_ternarylogic_epi64(v, _mm512_srai_epi64(v, 63), v7fff, 0x78);
}
#elif defined(__AVX2__)
static inline __m256i rt_ops_f32_key256(__m256i v, __m256i v7fff) {
    return _mm256_xor_si256(v, _mm256_and_si256(_mm256_srai_epi32(v, 31), v7fff));
}

static inline __m256i rt_ops_f64_key256(__m256i v, __m256i v7fff, __m256i vzero) {
    __m256i neg = _mm256_cmpgt_epi64(vzero, v);
    return _mm256_xor_si256(v, _mm256_and_si256(neg, v7fff));
}

static inline __m256i rt_ops_max_epi64_256(__m256i a, __m256i b) {
    return _mm256_blendv_epi8(b, a, _mm256_cmpgt_epi64(a, b));
}

static inline __m256i rt_ops_min_epi64_256(__m256i a, __m256i b) {
    return _mm256_blendv_epi8(a, b, _mm256_cmpgt_epi64(a, b));
}
#elif defined(__SSE2__)
static inline __m128i rt_ops_f64_nan_128(__m128i v) {
#if defined(__SSE4_2__)
    const __m128i v7fff = _mm_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m128i vinf = _mm_set1_epi64x(INT64_C(0x7ff0000000000000));
    return _mm_cmpgt_epi64(_mm_and_si128(v, v7fff), vinf);
#else
    /* Exact 64-bit NaN detector via PADDQ: bit 63 of (|v| + 0x000fffffffffffff) is 1 iff NaN
     * (0 for all finite values and +-Inf, 1 for all qNaN/sNaN payloads including lo=1). */
    const __m128i v7fff = _mm_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    __m128i s = _mm_add_epi64(_mm_and_si128(v, v7fff), vbias);
    return _mm_shuffle_epi32(_mm_srai_epi32(s, 31), _MM_SHUFFLE(3, 3, 1, 1));
#endif
}
#endif

static inline float rt_max_f32(float a, float b) {
    uint32_t ua = rt_f32_bits(a), ub = rt_f32_bits(b);
    if (__builtin_expect((ua & 0x7fffffffu) > 0x7f800000u || (ub & 0x7fffffffu) > 0x7f800000u, 0))
        return (float)NAN;
    return rt_f32_ord_key(ua) >= rt_f32_ord_key(ub) ? a : b;
}

static inline float rt_min_f32(float a, float b) {
    uint32_t ua = rt_f32_bits(a), ub = rt_f32_bits(b);
    if (__builtin_expect((ua & 0x7fffffffu) > 0x7f800000u || (ub & 0x7fffffffu) > 0x7f800000u, 0))
        return (float)NAN;
    return rt_f32_ord_key(ua) <= rt_f32_ord_key(ub) ? a : b;
}

static inline double rt_max_f64(double a, double b) {
    uint64_t ua = rt_f64_bits(a), ub = rt_f64_bits(b);
    if (__builtin_expect((ua & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000) ||
                         (ub & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000), 0))
        return (double)NAN;
    return rt_f64_ord_key(ua) >= rt_f64_ord_key(ub) ? a : b;
}

static inline double rt_min_f64(double a, double b) {
    uint64_t ua = rt_f64_bits(a), ub = rt_f64_bits(b);
    if (__builtin_expect((ua & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000) ||
                         (ub & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000), 0))
        return (double)NAN;
    return rt_f64_ord_key(ua) <= rt_f64_ord_key(ub) ? a : b;
}

static inline double rt_get_f64(const RtSlot *s, int64_t i) {
    switch (s->dtype) {
        case DT_F32:  return (double)((const float *)s->host_ptr)[i];
        case DT_F64:  return ((const double *)s->host_ptr)[i];
        case DT_F16:  return (double)rt_f16_to_f32(((const uint16_t *)s->host_ptr)[i]);
        case DT_BF16: return (double)rt_bf16_to_f32(((const uint16_t *)s->host_ptr)[i]);
        case DT_I32:  return (double)((const int32_t *)s->host_ptr)[i];
        case DT_U32:  return (double)((const uint32_t *)s->host_ptr)[i];
        case DT_I64:  return (double)((const int64_t *)s->host_ptr)[i];
        case DT_U64:  return (double)((const uint64_t *)s->host_ptr)[i];
        case DT_BOOL: return (double)((const uint8_t *)s->host_ptr)[i];
        case DT_U8:   return (double)((const uint8_t *)s->host_ptr)[i];
        default:      return 0.0;
    }
}

static inline uint8_t rt_f64_to_u8(double v) {
    if (isnan(v) || v <= 0.0) return 0;
    if (v >= 255.0) return 255;
    return (uint8_t)v;
}

static inline int32_t rt_f64_to_i32(double v) {
    if (isnan(v)) return 0;
    if (v >= (double)INT32_MAX) return INT32_MAX;
    if (v <= (double)INT32_MIN) return INT32_MIN;
    return (int32_t)v;
}

static inline uint32_t rt_f64_to_u32(double v) {
    if (isnan(v) || v <= 0.0) return 0;
    if (v >= (double)UINT32_MAX) return UINT32_MAX;
    return (uint32_t)v;
}

static inline int64_t rt_f64_to_i64(double v) {
    if (isnan(v)) return 0;
    if (v >= 9223372036854775808.0) return INT64_MAX;
    if (v <= -9223372036854775808.0) return INT64_MIN;
    return (int64_t)v;
}

static inline uint64_t rt_f64_to_u64(double v) {
    if (isnan(v) || v <= 0.0) return 0;
    if (v >= 18446744073709551616.0) return UINT64_MAX;
    return (uint64_t)v;
}

static inline int64_t rt_get_i64(const RtSlot *s, int64_t i) {
    switch (s->dtype) {
        case DT_F32:  return rt_f64_to_i64((double)((const float *)s->host_ptr)[i]);
        case DT_F64:  return rt_f64_to_i64(((const double *)s->host_ptr)[i]);
        case DT_F16:  return rt_f64_to_i64((double)rt_f16_to_f32(((const uint16_t *)s->host_ptr)[i]));
        case DT_BF16: return rt_f64_to_i64((double)rt_bf16_to_f32(((const uint16_t *)s->host_ptr)[i]));
        case DT_I32:  return (int64_t)((const int32_t *)s->host_ptr)[i];
        case DT_U32:  return (int64_t)((const uint32_t *)s->host_ptr)[i];
        case DT_I64:  return ((const int64_t *)s->host_ptr)[i];
        case DT_U64:  return (int64_t)((const uint64_t *)s->host_ptr)[i];
        case DT_BOOL: return (int64_t)((const uint8_t *)s->host_ptr)[i];
        case DT_U8:   return (int64_t)((const uint8_t *)s->host_ptr)[i];
        default:      return 0;
    }
}

static inline uint64_t rt_get_u64(const RtSlot *s, int64_t i) {
    switch (s->dtype) {
        case DT_F32:  return rt_f64_to_u64((double)((const float *)s->host_ptr)[i]);
        case DT_F64:  return rt_f64_to_u64(((const double *)s->host_ptr)[i]);
        case DT_F16:  return rt_f64_to_u64((double)rt_f16_to_f32(((const uint16_t *)s->host_ptr)[i]));
        case DT_BF16: return rt_f64_to_u64((double)rt_bf16_to_f32(((const uint16_t *)s->host_ptr)[i]));
        case DT_I32:  return (uint64_t)((const int32_t *)s->host_ptr)[i];
        case DT_U32:  return (uint64_t)((const uint32_t *)s->host_ptr)[i];
        case DT_I64:  return (uint64_t)((const int64_t *)s->host_ptr)[i];
        case DT_U64:  return ((const uint64_t *)s->host_ptr)[i];
        case DT_BOOL: return (uint64_t)((const uint8_t *)s->host_ptr)[i];
        case DT_U8:   return (uint64_t)((const uint8_t *)s->host_ptr)[i];
        default:      return 0;
    }
}

static inline void rt_set_f64(RtSlot *s, int64_t i, double v) {
    switch (s->dtype) {
        case DT_F32:  ((float *)s->host_ptr)[i] = (float)v; break;
        case DT_F64:  ((double *)s->host_ptr)[i] = v; break;
        case DT_F16:  ((uint16_t *)s->host_ptr)[i] = rt_f64_to_f16(v); break;
        case DT_BF16: ((uint16_t *)s->host_ptr)[i] = rt_f64_to_bf16(v); break;
        case DT_I32:  ((int32_t *)s->host_ptr)[i] = rt_f64_to_i32(v); break;
        case DT_U32:  ((uint32_t *)s->host_ptr)[i] = rt_f64_to_u32(v); break;
        case DT_I64:  ((int64_t *)s->host_ptr)[i] = rt_f64_to_i64(v); break;
        case DT_U64:  ((uint64_t *)s->host_ptr)[i] = rt_f64_to_u64(v); break;
        case DT_BOOL: ((uint8_t *)s->host_ptr)[i] = (uint8_t)(v != 0.0 ? 1 : 0); break;
        case DT_U8:   ((uint8_t *)s->host_ptr)[i] = rt_f64_to_u8(v); break;
        default:      break;
    }
}

static inline void rt_set_i64(RtSlot *s, int64_t i, int64_t v) {
    switch (s->dtype) {
        case DT_F32:  ((float *)s->host_ptr)[i] = (float)v; break;
        case DT_F64:  ((double *)s->host_ptr)[i] = (double)v; break;
        case DT_F16:  ((uint16_t *)s->host_ptr)[i] = rt_f64_to_f16((double)v); break;
        case DT_BF16: ((uint16_t *)s->host_ptr)[i] = rt_f64_to_bf16((double)v); break;
        case DT_I32:  ((int32_t *)s->host_ptr)[i] = (int32_t)v; break;
        case DT_U32:  ((uint32_t *)s->host_ptr)[i] = (uint32_t)v; break;
        case DT_I64:  ((int64_t *)s->host_ptr)[i] = v; break;
        case DT_U64:  ((uint64_t *)s->host_ptr)[i] = (uint64_t)v; break;
        case DT_BOOL: ((uint8_t *)s->host_ptr)[i] = (uint8_t)(v != 0 ? 1 : 0); break;
        case DT_U8:   ((uint8_t *)s->host_ptr)[i] = (uint8_t)((uint64_t)v & 0xFFu); break;
        default:      break;
    }
}

static inline void rt_set_u64(RtSlot *s, int64_t i, uint64_t v) {
    switch (s->dtype) {
        case DT_F32:  ((float *)s->host_ptr)[i] = (float)v; break;
        case DT_F64:  ((double *)s->host_ptr)[i] = (double)v; break;
        case DT_F16:  ((uint16_t *)s->host_ptr)[i] = rt_f64_to_f16((double)v); break;
        case DT_BF16: ((uint16_t *)s->host_ptr)[i] = rt_f64_to_bf16((double)v); break;
        case DT_I32:  ((int32_t *)s->host_ptr)[i] = (int32_t)v; break;
        case DT_U32:  ((uint32_t *)s->host_ptr)[i] = (uint32_t)v; break;
        case DT_I64:  ((int64_t *)s->host_ptr)[i] = (int64_t)v; break;
        case DT_U64:  ((uint64_t *)s->host_ptr)[i] = v; break;
        case DT_BOOL: ((uint8_t *)s->host_ptr)[i] = (uint8_t)(v != 0 ? 1 : 0); break;
        case DT_U8:   ((uint8_t *)s->host_ptr)[i] = (uint8_t)(v & 0xFFu); break;
        default:      break;
    }
}

/* 1. Fill */
static bool rt_op_fill(RtState *st, RtDtype dt, int64_t numel, const AlienArg *val,
                       uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda)
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!val || numel < 0 || (!rt_is_std_dtype(dt) && dt != DT_U8))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid fill args");
    int slot = rt_alloc_slot_ex(st, dt, numel, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    switch (dt) {
        case DT_F32: {
            float *p = (float *)out->host_ptr;
            float v = val->val.f32;
            int64_t i = 0;
#if defined(__AVX512F__)
            __m512 vv = _mm512_set1_ps(v);
            for (; i + 16 <= numel; i += 16) _mm512_storeu_ps(p + i, vv);
#endif
            for (; i < numel; ++i) p[i] = v;
            break;
        }
        case DT_F64: {
            double *p = (double *)out->host_ptr;
            double v = val->val.f64;
            int64_t i = 0;
#if defined(__AVX512F__)
            __m512d vv = _mm512_set1_pd(v);
            for (; i + 8 <= numel; i += 8) _mm512_storeu_pd(p + i, vv);
#endif
            for (; i < numel; ++i) p[i] = v;
            break;
        }
        case DT_F16:
        case DT_BF16: { uint16_t *p = (uint16_t *)out->host_ptr; uint16_t v = val->val.u16; for (int64_t i = 0; i < numel; ++i) p[i] = v; break; }
        case DT_I32:  { int32_t *p = (int32_t *)out->host_ptr; int32_t v = val->val.i32; for (int64_t i = 0; i < numel; ++i) p[i] = v; break; }
        case DT_U32:  { uint32_t *p = (uint32_t *)out->host_ptr; uint32_t v = val->val.u32; for (int64_t i = 0; i < numel; ++i) p[i] = v; break; }
        case DT_I64:  { int64_t *p = (int64_t *)out->host_ptr; int64_t v = val->val.i64; for (int64_t i = 0; i < numel; ++i) p[i] = v; break; }
        case DT_U64:  { uint64_t *p = (uint64_t *)out->host_ptr; uint64_t v = val->val.u64; for (int64_t i = 0; i < numel; ++i) p[i] = v; break; }
        case DT_BOOL: { uint8_t *p = (uint8_t *)out->host_ptr; uint8_t v = val->val.b ? 1 : 0; if (numel > 0) memset(p, v, (size_t)numel); break; }
        case DT_U8:   { uint8_t *p = (uint8_t *)out->host_ptr; if (numel > 0) memset(p, val->val.b, (size_t)numel); break; }
        default: break;
    }
    return true;
}

/* 2. Arange */
static bool rt_op_arange(RtState *st, RtDtype dt, int64_t n, uint64_t *out_h,
                         char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda)
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (n < 0 || !rt_is_std_dtype(dt))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid arange args");
    int slot = rt_alloc_slot_ex(st, dt, n, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    switch (dt) {
        case DT_F32:  { float *p = (float *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (float)i; break; }
        case DT_F64:  { double *p = (double *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (double)i; break; }
        case DT_F16:  { uint16_t *p = (uint16_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = rt_f64_to_f16((double)i); break; }
        case DT_BF16: { uint16_t *p = (uint16_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = rt_f64_to_bf16((double)i); break; }
        case DT_I32:  { int32_t *p = (int32_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (int32_t)i; break; }
        case DT_U32:  { uint32_t *p = (uint32_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (uint32_t)i; break; }
        case DT_I64:  { int64_t *p = (int64_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = i; break; }
        case DT_U64:  { uint64_t *p = (uint64_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (uint64_t)i; break; }
        case DT_BOOL: { uint8_t *p = (uint8_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (uint8_t)(i != 0 ? 1 : 0); break; }
        case DT_U8:   { uint8_t *p = (uint8_t *)out->host_ptr; for (int64_t i = 0; i < n; ++i) p[i] = (uint8_t)((uint64_t)i & 0xFFu); break; }
        default: break;
    }
    return true;
}

/* 3. Elementwise unary */
typedef enum {
    UOP_NEG, UOP_ABS, UOP_EXP, UOP_LOG, UOP_SQRT, UOP_RSQRT, UOP_TANH,
    UOP_SIGMOID, UOP_RELU, UOP_SILU, UOP_GELU, UOP_SIN, UOP_COS
} RtUnaryOp;

/* Trap-safe f64 exp/tanh/sigmoid/SiLU/GELU (mirrors the f32 libm helpers: integer bit tests only,
 * NaN returned unchanged, no intermediate overflow, so +-Inf, +-DBL_MAX and NaN raise no traps). */
static inline double rt_exp_f64(double x) {
    uint64_t u = rt_f64_bits(x);
    if ((u & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000)) return x;
    /* exp overflows above 0x1.62e42fefa39efp+9 (709.7827): return +Inf without FE_OVERFLOW. */
    if (u > UINT64_C(0x40862e42fefa39ef) && u <= UINT64_C(0x7ff0000000000000)) return INFINITY;
    return exp(x);
}

static inline double rt_tanh_f64(double x) {
    if (rt_f64_abs_bits(x) > UINT64_C(0x7ff0000000000000)) return x;
    return tanh(x);
}

static inline double rt_sigmoid_f64(double x) {
    uint64_t u = rt_f64_bits(x);
    if ((u & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000)) return x;
    if (u >> 63) {
        double e = exp(x);
        return e / (1.0 + e);
    }
    return 1.0 / (1.0 + exp(-x));
}

static inline double rt_silu_f64(double x) {
    uint64_t u = rt_f64_bits(x), ax = u & UINT64_C(0x7fffffffffffffff);
    if (ax > UINT64_C(0x7ff0000000000000)) return x;
    if (ax == UINT64_C(0x7ff0000000000000)) return (u >> 63) ? 0.0 : x;
    return x * rt_sigmoid_f64(x);
}

static inline double rt_gelu_f64(double x) {
    static const double INV_SQRT2 = 0.70710678118654752440;
    uint64_t u = rt_f64_bits(x), ax = u & UINT64_C(0x7fffffffffffffff);
    if (ax > UINT64_C(0x7ff0000000000000)) return x;
    if (ax == UINT64_C(0x7ff0000000000000)) return (u >> 63) ? 0.0 : x;
    return ((u >> 63) && ax > UINT64_C(0x4000000000000000)) ? (0.5 * x * erfc(-x * INV_SQRT2))
                                                            : (0.5 * x * (1.0 + erf(x * INV_SQRT2)));
}

static inline double rt_eval_unary_f64(RtUnaryOp uop, double x) {
    switch (uop) {
        case UOP_NEG:     return -x;
        case UOP_ABS:     return fabs(x);
        case UOP_EXP:     return rt_exp_f64(x);
        case UOP_LOG:     return log(x);
        case UOP_SQRT:    return sqrt(x);
        case UOP_RSQRT:   return 1.0 / sqrt(x);
        case UOP_TANH:    return rt_tanh_f64(x);
        case UOP_SIGMOID: return rt_sigmoid_f64(x);
        case UOP_RELU:    return rt_relu_f64(x);
        /* silu(-inf) and gelu(-inf) are the limit 0.0 (-inf * 0 would be NaN). */
        case UOP_SILU:    return rt_silu_f64(x);
        case UOP_GELU:    return rt_gelu_f64(x);
        case UOP_SIN:     return sin(x);
        case UOP_COS:     return cos(x);
    }
    return 0.0;
}

/* Integer neg/abs/relu in native integer arithmetic: no f64 round trip drops
 * i64/u64 bits above 2^53, and results wrap modulo 2^w (bool results test != 0)
 * exactly like ml-eval-pure, so u8 neg(5) == 251 rather than a saturated 0. */
static void rt_int_unary(RtUnaryOp uop, const RtSlot *in, RtSlot *out, int64_t n) {
    switch (in->dtype) {
        case DT_I32: {
            const int32_t *ip = (const int32_t *)in->host_ptr;
            int32_t *op_p = (int32_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) {
                int32_t x = ip[i];
                int32_t nx = (int32_t)(0u - (uint32_t)x);
                op_p[i] = uop == UOP_NEG ? nx : (uop == UOP_ABS ? (x < 0 ? nx : x) : (x > 0 ? x : 0));
            }
            break;
        }
        case DT_I64: {
            const int64_t *ip = (const int64_t *)in->host_ptr;
            int64_t *op_p = (int64_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) {
                int64_t x = ip[i];
                int64_t nx = (int64_t)(UINT64_C(0) - (uint64_t)x);
                op_p[i] = uop == UOP_NEG ? nx : (uop == UOP_ABS ? (x < 0 ? nx : x) : (x > 0 ? x : 0));
            }
            break;
        }
        case DT_U32: {
            const uint32_t *ip = (const uint32_t *)in->host_ptr;
            uint32_t *op_p = (uint32_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) op_p[i] = uop == UOP_NEG ? 0u - ip[i] : ip[i];
            break;
        }
        case DT_U64: {
            const uint64_t *ip = (const uint64_t *)in->host_ptr;
            uint64_t *op_p = (uint64_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) op_p[i] = uop == UOP_NEG ? UINT64_C(0) - ip[i] : ip[i];
            break;
        }
        case DT_U8: {
            const uint8_t *ip = (const uint8_t *)in->host_ptr;
            uint8_t *op_p = (uint8_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) op_p[i] = uop == UOP_NEG ? (uint8_t)(0u - ip[i]) : ip[i];
            break;
        }
        default: {
            const uint8_t *ip = (const uint8_t *)in->host_ptr;
            uint8_t *op_p = (uint8_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) op_p[i] = (uint8_t)(ip[i] != 0 ? 1 : 0);
            break;
        }
    }
}

/* libm f32 exp/tanh/sigmoid/SiLU/GELU: the whole function on builds without AVX-512 and, with
 * AVX-512, only the lanes outside the polynomial range (|x| > 87 for exp, sigmoid and SiLU, |x| > 10
 * for tanh, |x| > 12 for GELU, or NaN). Every decision is an integer test on the bits, a NaN returns
 * unchanged, and no intermediate can overflow, so +-Inf, +-FLT_MAX and NaN raise no FE_INVALID,
 * FE_OVERFLOW or FE_DIVBYZERO (a daemon trapping them survives). Infinite inputs take the limits
 * (silu(-inf) == gelu(-inf) == 0, +inf -> +inf) instead of -inf * 0 == NaN. */
static inline float rt_exp_libm_f32(float x) {
    uint32_t u = rt_f32_bits(x);
    if ((u & 0x7fffffffu) > 0x7f800000u) return x;
    /* expf overflows above 0x1.62e42ep6f (88.7228, bits 0x42b17217): return its +Inf without FE_OVERFLOW. */
    if (u > 0x42b17217u && u <= 0x7f800000u) return INFINITY;
    return expf(x);
}

static inline float rt_tanh_libm_f32(float x) {
    if (rt_f32_abs_bits(x) > 0x7f800000u) return x;
    return tanhf(x);
}

/* 1 / (1 + e^-x) for x >= +0, e^x / (1 + e^x) for x <= -0 (both give 0.5 at zero). */
static inline float rt_sigmoid_libm_f32(float x) {
    uint32_t u = rt_f32_bits(x);
    if ((u & 0x7fffffffu) > 0x7f800000u) return x;
    if (u >> 31) {
        float e = expf(x);
        return e / (1.0f + e);
    }
    return 1.0f / (1.0f + expf(-x));
}

static inline float rt_silu_libm_f32(float x) {
    uint32_t u = rt_f32_bits(x), ax = u & 0x7fffffffu;
    if (ax > 0x7f800000u) return x;
    if (ax == 0x7f800000u) return (u >> 31) ? 0.0f : x;
    return x * rt_sigmoid_libm_f32(x);
}

static inline float rt_gelu_libm_f32(float x) {
    static const float INV_SQRT2_F = 0.7071067811865475f;
    uint32_t u = rt_f32_bits(x), ax = u & 0x7fffffffu;
    if (ax > 0x7f800000u) return x;
    if (ax == 0x7f800000u) return (u >> 31) ? 0.0f : x;
    return ((u >> 31) && ax > 0x40000000u) ? (0.5f * x * erfcf(-x * INV_SQRT2_F))     /* x < -2 */
                                           : (0.5f * x * (1.0f + erff(x * INV_SQRT2_F)));
}

#if defined(__AVX512F__)
/* Sigmoid of 16 lanes through the polynomial exp; a lane's result is meaningful only for |x| <= 87. */
static inline __m512 rt_avx512_sigmoid_poly_ps(__m512 vx) {
    const __m512 vone = _mm512_set1_ps(1.0f);
    __m512 ax = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vx), _mm512_set1_epi32(0x7fffffff)));
    __m512 e = rt_avx512_exp_ps(_mm512_mul_ps(_mm512_set1_ps(-1.0f), ax));
    __m512 inv = _mm512_div_ps(vone, _mm512_add_ps(vone, e));
    __mmask16 neg = _mm512_cmp_ps_mask(vx, _mm512_setzero_ps(), _CMP_LT_OQ);
    return _mm512_mask_mov_ps(inv, neg, _mm512_mul_ps(e, inv));
}

/* SiLU (x * sigmoid(x)) of 16 lanes; a lane's result is meaningful only for |x| <= 87. */
static inline __m512 rt_avx512_silu_poly_ps(__m512 vx) {
    return _mm512_mul_ps(vx, rt_avx512_sigmoid_poly_ps(vx));
}

/* tanh of 16 lanes as sign(x) * (1 - e) / (1 + e) with e = exp(-2|x|); a lane's result is meaningful
 * only for |x| <= 10. Below 1/16, (1 - e) / (1 + e) cancels badly; the odd Taylor polynomial
 * x * (1 + x^2 * (-1/3 + x^2 * (2/15 - x^2 * 17/315))) is accurate to well under 1 ULP there and keeps
 * tanh(-0.0f) == -0.0f. */
static inline __m512 rt_avx512_tanh_poly_ps(__m512 vx) {
    const __m512 vone = _mm512_set1_ps(1.0f);
    __m512i vxi = _mm512_castps_si512(vx);
    __m512 ax = _mm512_castsi512_ps(_mm512_and_si512(vxi, _mm512_set1_epi32(0x7fffffff)));
    __m512 e = rt_avx512_exp_ps(_mm512_mul_ps(_mm512_set1_ps(-2.0f), ax));
    __m512 t = _mm512_div_ps(_mm512_sub_ps(vone, e), _mm512_add_ps(vone, e));
    __m512 res = _mm512_castsi512_ps(_mm512_or_si512(_mm512_castps_si512(t),
                                                     _mm512_and_si512(vxi, _mm512_set1_epi32(INT32_MIN))));
    __mmask16 sm = _mm512_cmp_ps_mask(ax, _mm512_set1_ps(0.0625f), _CMP_LT_OQ);
    if (__builtin_expect(sm != 0, 0)) {
        __m512 x2 = _mm512_mul_ps(vx, vx);
        __m512 q = _mm512_sub_ps(_mm512_set1_ps(2.0f / 15.0f), _mm512_mul_ps(x2, _mm512_set1_ps(17.0f / 315.0f)));
        q = _mm512_add_ps(_mm512_set1_ps(-1.0f / 3.0f), _mm512_mul_ps(x2, q));
        q = _mm512_add_ps(vone, _mm512_mul_ps(x2, q));
        res = _mm512_mask_mov_ps(res, sm, _mm512_mul_ps(vx, q));
    }
    return res;
}

/* Erf-form GELU of 16 lanes (A&S 7.1.26 erfc approximation times the polynomial exp); a lane's result
 * is meaningful only for |x| <= 12. */
static inline __m512 rt_avx512_gelu_poly_ps(__m512 vx) {
    const __m512 vone = _mm512_set1_ps(1.0f);
    __m512 ax = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(vx), _mm512_set1_epi32(0x7fffffff)));
    __m512 y = _mm512_mul_ps(ax, _mm512_set1_ps(0.7071067811865475f));
    __m512 t = _mm512_div_ps(vone, _mm512_add_ps(vone, _mm512_mul_ps(_mm512_set1_ps(0.3275911f), y)));
    __m512 poly = _mm512_add_ps(_mm512_mul_ps(_mm512_set1_ps(1.061405429f), t), _mm512_set1_ps(-1.453152027f));
    poly = _mm512_add_ps(_mm512_mul_ps(poly, t), _mm512_set1_ps(1.421413741f));
    poly = _mm512_add_ps(_mm512_mul_ps(poly, t), _mm512_set1_ps(-0.284496736f));
    poly = _mm512_add_ps(_mm512_mul_ps(poly, t), _mm512_set1_ps(0.254829592f));
    poly = _mm512_mul_ps(poly, t);
    __m512 erfc_y = _mm512_mul_ps(poly, rt_avx512_exp_ps(_mm512_mul_ps(_mm512_set1_ps(-1.0f), _mm512_mul_ps(y, y))));
    __mmask16 neg = _mm512_cmp_ps_mask(vx, _mm512_setzero_ps(), _CMP_LT_OQ);
    __m512 factor = _mm512_mask_mov_ps(_mm512_sub_ps(_mm512_set1_ps(2.0f), erfc_y), neg, erfc_y);
    return _mm512_mul_ps(_mm512_mul_ps(_mm512_set1_ps(0.5f), vx), factor);
}

/* Lanes of vx whose |x| exceeds lim, or that are NaN (outside the polynomial's range), compared on
 * the bit patterns (see rt_f32_abs_bits) so no NaN lane can raise FE_INVALID. */
static inline __mmask16 rt_avx512_out_of_range(__m512 vx, float lim) {
    __m512i abits = _mm512_and_si512(_mm512_castps_si512(vx), _mm512_set1_epi32(0x7fffffff));
    return _mm512_cmpgt_epi32_mask(abits, _mm512_set1_epi32((int)rt_f32_abs_bits(lim)));
}

/* Replaces the bad lanes of r with f of the matching lanes of vx, keeping every other lane of r. */
static inline __m512 rt_avx512_fix_lanes_ps(__m512 r, __m512 vx, __mmask16 bad, float (*f)(float)) {
    float lanes[16];
    _mm512_storeu_ps(lanes, vx);
    for (int j = 0; j < 16; ++j)
        if ((bad >> j) & 1u) lanes[j] = f(lanes[j]);
    return _mm512_mask_loadu_ps(r, bad, lanes);
}

/* A lane-wise kernel's path for a vector with out-of-range lanes: the polynomial with those lanes
 * zeroed first (so +-Inf, +-FLT_MAX or NaN never reach it), then the trap-safe libm helper on them.
 * Out of line and cold so the hot loops keep their polynomial constants in registers. */
static __attribute__((noinline, cold)) __m512 rt_avx512_bad_lanes_ps(__m512 vx, __mmask16 bad,
                                                                      __m512 (*poly)(__m512), float (*libm)(float)) {
    return rt_avx512_fix_lanes_ps(poly(_mm512_mask_mov_ps(vx, bad, _mm512_setzero_ps())), vx, bad, libm);
}

/* Lane-wise exp / tanh / sigmoid / SiLU / GELU: every lane is a function of its own input alone (the
 * polynomial in range, libm outside it), so an element's value never depends on its flat offset or
 * its neighbours. The polynomial runs on the raw vector only when the integer range test passes on
 * every lane; otherwise rt_avx512_bad_lanes_ps keeps rejected lanes away from it (no spurious
 * FE_INVALID / FE_OVERFLOW, hence no SIGFPE under FP traps). rt_avx512_exp_ps itself stays the raw
 * |x| <= 87 polynomial for callers that clamp their own inputs. */
static inline __m512 rt_avx512_exp_full_ps(__m512 vx) {
    __mmask16 bad = rt_avx512_out_of_range(vx, 87.0f);
    if (__builtin_expect(bad == 0, 1)) return rt_avx512_exp_ps(vx);
    return rt_avx512_bad_lanes_ps(vx, bad, rt_avx512_exp_ps, rt_exp_libm_f32);
}

static inline __m512 rt_avx512_tanh_ps(__m512 vx) {
    __mmask16 bad = rt_avx512_out_of_range(vx, 10.0f);
    if (__builtin_expect(bad == 0, 1)) return rt_avx512_tanh_poly_ps(vx);
    return rt_avx512_bad_lanes_ps(vx, bad, rt_avx512_tanh_poly_ps, rt_tanh_libm_f32);
}

static inline __m512 rt_avx512_sigmoid_ps(__m512 vx) {
    __mmask16 bad = rt_avx512_out_of_range(vx, 87.0f);
    if (__builtin_expect(bad == 0, 1)) return rt_avx512_sigmoid_poly_ps(vx);
    return rt_avx512_bad_lanes_ps(vx, bad, rt_avx512_sigmoid_poly_ps, rt_sigmoid_libm_f32);
}

static inline __m512 rt_avx512_silu_ps(__m512 vx) {
    __mmask16 bad = rt_avx512_out_of_range(vx, 87.0f);
    if (__builtin_expect(bad == 0, 1)) return rt_avx512_silu_poly_ps(vx);
    return rt_avx512_bad_lanes_ps(vx, bad, rt_avx512_silu_poly_ps, rt_silu_libm_f32);
}

static inline __m512 rt_avx512_gelu_ps(__m512 vx) {
    __mmask16 bad = rt_avx512_out_of_range(vx, 12.0f);
    if (__builtin_expect(bad == 0, 1)) return rt_avx512_gelu_poly_ps(vx);
    return rt_avx512_bad_lanes_ps(vx, bad, rt_avx512_gelu_poly_ps, rt_gelu_libm_f32);
}

/* Mask of the low n lanes, 0 < n < 16. */
static inline __mmask16 rt_avx512_tail_mask(int64_t n) {
    return (__mmask16)((1u << (unsigned)n) - 1u);
}

/* dst[0, n) = kern(src[0, n)) for a lane-wise kernel: the < 16 tail runs the same kernel under a mask
 * (masked-off lanes load as 0.0f, which is in every range, and are never stored), so each element
 * takes one per-lane path wherever it sits in the buffer. dst may equal src. */
static inline void rt_avx512_map_ps(float *dst, const float *src, int64_t n, __m512 (*kern)(__m512)) {
    int64_t i = 0;
    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(dst + i, kern(_mm512_loadu_ps(src + i)));
    if (i < n) {
        __mmask16 m = rt_avx512_tail_mask(n - i);
        _mm512_mask_storeu_ps(dst + i, m, kern(_mm512_maskz_loadu_ps(m, src + i)));
    }
}
#endif

/* Scalar f32 exp/tanh/sigmoid/SiLU/GELU equal to one lane of the AVX-512 kernels above, so the scalar
 * tails and per-element fallbacks of EW_UNARY, GEMM_EPI, EW_CHAIN and CPU_FUSED plans all match their
 * vector bodies bit for bit (a [1, d] row equals that row inside [m, d] for any d). The trap-safe libm
 * helpers without AVX-512. */
static inline float rt_exp_f32(float x) {
#if defined(__AVX512F__)
    if (rt_f32_abs_bits(x) <= rt_f32_abs_bits(87.0f)) return _mm_cvtss_f32(_mm512_castps512_ps128(rt_avx512_exp_ps(_mm512_set1_ps(x))));
#endif
    return rt_exp_libm_f32(x);
}

static inline float rt_tanh_f32(float x) {
#if defined(__AVX512F__)
    if (rt_f32_abs_bits(x) <= rt_f32_abs_bits(10.0f)) return _mm_cvtss_f32(_mm512_castps512_ps128(rt_avx512_tanh_poly_ps(_mm512_set1_ps(x))));
#endif
    return rt_tanh_libm_f32(x);
}

static inline float rt_sigmoid_f32(float x) {
#if defined(__AVX512F__)
    if (rt_f32_abs_bits(x) <= rt_f32_abs_bits(87.0f)) return _mm_cvtss_f32(_mm512_castps512_ps128(rt_avx512_sigmoid_poly_ps(_mm512_set1_ps(x))));
#endif
    return rt_sigmoid_libm_f32(x);
}

static inline float rt_silu_f32(float x) {
#if defined(__AVX512F__)
    if (rt_f32_abs_bits(x) <= rt_f32_abs_bits(87.0f)) return _mm_cvtss_f32(_mm512_castps512_ps128(rt_avx512_silu_poly_ps(_mm512_set1_ps(x))));
#endif
    return rt_silu_libm_f32(x);
}

static inline float rt_gelu_f32(float x) {
#if defined(__AVX512F__)
    if (rt_f32_abs_bits(x) <= rt_f32_abs_bits(12.0f)) return _mm_cvtss_f32(_mm512_castps512_ps128(rt_avx512_gelu_poly_ps(_mm512_set1_ps(x))));
#endif
    return rt_gelu_libm_f32(x);
}

static bool rt_op_ew_unary(RtState *st, const char *op, const RtSlot *in, uint64_t *out_h,
                           char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (in && in->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!op || !in || !rt_is_std_dtype(in->dtype))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid unary args");
    RtUnaryOp uop;
    if (strcmp(op, "neg") == 0) uop = UOP_NEG;
    else if (strcmp(op, "abs") == 0) uop = UOP_ABS;
    else if (strcmp(op, "exp") == 0) uop = UOP_EXP;
    else if (strcmp(op, "log") == 0) uop = UOP_LOG;
    else if (strcmp(op, "sqrt") == 0) uop = UOP_SQRT;
    else if (strcmp(op, "rsqrt") == 0) uop = UOP_RSQRT;
    else if (strcmp(op, "tanh") == 0) uop = UOP_TANH;
    else if (strcmp(op, "sigmoid") == 0) uop = UOP_SIGMOID;
    else if (strcmp(op, "relu") == 0) uop = UOP_RELU;
    else if (strcmp(op, "silu") == 0) uop = UOP_SILU;
    else if (strcmp(op, "gelu") == 0) uop = UOP_GELU;
    else if (strcmp(op, "sin") == 0) uop = UOP_SIN;
    else if (strcmp(op, "cos") == 0) uop = UOP_COS;
    else return rt_op_err(errcode, errbuf, errsz, "BAD_OP", "unknown unary op");

    int slot = rt_alloc_slot_ex(st, in->dtype, in->numel, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    int64_t n = in->numel;
    if (in->dtype == DT_F32) {
        const float * __restrict__ ip = (const float *)in->host_ptr;
        float * __restrict__ op_p = (float *)out->host_ptr;
        int64_t i = 0;
        switch (uop) {
            case UOP_RELU:
#if defined(__AVX512F__)
                rt_avx512_map_ps(op_p, ip, n, rt_avx512_relu_ps);
#else
                for (i = 0; i < n; ++i) op_p[i] = rt_relu_f32(ip[i]);
#endif
                break;
            case UOP_NEG: {
#if defined(__AVX512F__)
                __m512i vsign = _mm512_set1_epi32((int)0x80000000u);
                for (; i + 16 <= n; i += 16) {
                    __m512i vx = _mm512_loadu_si512((const void *)(ip + i));
                    _mm512_storeu_si512((void *)(op_p + i), _mm512_xor_si512(vx, vsign));
                }
#endif
                for (; i < n; ++i) op_p[i] = -ip[i];
                break;
            }
            case UOP_ABS: {
#if defined(__AVX512F__)
                __m512i vmask = _mm512_set1_epi32(0x7fffffff);
                for (; i + 16 <= n; i += 16) {
                    __m512i vx = _mm512_loadu_si512((const void *)(ip + i));
                    _mm512_storeu_si512((void *)(op_p + i), _mm512_and_si512(vx, vmask));
                }
#endif
                for (; i < n; ++i) op_p[i] = fabsf(ip[i]);
                break;
            }
            case UOP_SQRT: {
#if defined(__AVX512F__)
                for (; i + 16 <= n; i += 16) {
                    _mm512_storeu_ps(op_p + i, _mm512_sqrt_ps(_mm512_loadu_ps(ip + i)));
                }
#endif
                for (; i < n; ++i) op_p[i] = sqrtf(ip[i]);
                break;
            }
            case UOP_RSQRT: {
#if defined(__AVX512F__)
                __m512 vone = _mm512_set1_ps(1.0f);
                for (; i + 16 <= n; i += 16) {
                    _mm512_storeu_ps(op_p + i, _mm512_div_ps(vone, _mm512_sqrt_ps(_mm512_loadu_ps(ip + i))));
                }
#endif
                for (; i < n; ++i) op_p[i] = 1.0f / sqrtf(ip[i]);
                break;
            }
            /* exp, tanh, sigmoid, SiLU and GELU run lane-wise (see rt_avx512_map_ps), so CPU_FUSED plans,
             * GEMM_EPI and EW_CHAIN match them bit for bit through the same kernels and scalar helpers. */
            case UOP_EXP:
#if defined(__AVX512F__)
                rt_avx512_map_ps(op_p, ip, n, rt_avx512_exp_full_ps);
#else
                for (i = 0; i < n; ++i) op_p[i] = rt_exp_f32(ip[i]);
#endif
                break;
            case UOP_LOG:
                for (i = 0; i < n; ++i) op_p[i] = logf(ip[i]);
                break;
            case UOP_TANH:
#if defined(__AVX512F__)
                rt_avx512_map_ps(op_p, ip, n, rt_avx512_tanh_ps);
#else
                for (i = 0; i < n; ++i) op_p[i] = rt_tanh_f32(ip[i]);
#endif
                break;
            case UOP_SIGMOID:
#if defined(__AVX512F__)
                rt_avx512_map_ps(op_p, ip, n, rt_avx512_sigmoid_ps);
#else
                for (i = 0; i < n; ++i) op_p[i] = rt_sigmoid_f32(ip[i]);
#endif
                break;
            case UOP_SILU:
#if defined(__AVX512F__)
                rt_avx512_map_ps(op_p, ip, n, rt_avx512_silu_ps);
#else
                for (i = 0; i < n; ++i) op_p[i] = rt_silu_f32(ip[i]);
#endif
                break;
            case UOP_GELU:
#if defined(__AVX512F__)
                rt_avx512_map_ps(op_p, ip, n, rt_avx512_gelu_ps);
#else
                for (i = 0; i < n; ++i) op_p[i] = rt_gelu_f32(ip[i]);
#endif
                break;
            case UOP_SIN:
                for (i = 0; i < n; ++i) op_p[i] = sinf(ip[i]);
                break;
            case UOP_COS:
                for (i = 0; i < n; ++i) op_p[i] = cosf(ip[i]);
                break;
        }
    } else if (in->dtype == DT_F64) {
        const double * __restrict__ ip = (const double *)in->host_ptr;
        double * __restrict__ op_p = (double *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__)
        if (uop == UOP_RELU) {
            for (; i + 8 <= n; i += 8) {
                _mm512_storeu_pd(op_p + i, rt_avx512_relu_pd(_mm512_loadu_pd(ip + i)));
            }
        } else if (uop == UOP_SQRT) {
            for (; i + 8 <= n; i += 8) {
                _mm512_storeu_pd(op_p + i, _mm512_sqrt_pd(_mm512_loadu_pd(ip + i)));
            }
        } else if (uop == UOP_RSQRT) {
            __m512d vone = _mm512_set1_pd(1.0);
            for (; i + 8 <= n; i += 8) {
                _mm512_storeu_pd(op_p + i, _mm512_div_pd(vone, _mm512_sqrt_pd(_mm512_loadu_pd(ip + i))));
            }
        }
#endif
        for (; i < n; ++i) op_p[i] = rt_eval_unary_f64(uop, ip[i]);
    } else if (in->dtype == DT_F16) {
        const uint16_t *ip = (const uint16_t *)in->host_ptr;
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        for (int64_t i = 0; i < n; ++i)
            op_p[i] = rt_f64_to_f16(rt_eval_unary_f64(uop, (double)rt_f16_to_f32(ip[i])));
    } else if (in->dtype == DT_BF16) {
        const uint16_t *ip = (const uint16_t *)in->host_ptr;
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        for (int64_t i = 0; i < n; ++i) {
            uint16_t b = ip[i];
            if ((b & 0x7fffu) > 0x7f80u) b |= 0x0040u;
            op_p[i] = rt_f64_to_bf16(rt_eval_unary_f64(uop, (double)rt_bf16_to_f32(b)));
        }
    } else if (uop == UOP_NEG || uop == UOP_ABS || uop == UOP_RELU) {
        rt_int_unary(uop, in, out, n);
    } else {
        for (int64_t i = 0; i < n; ++i) rt_set_f64(out, i, rt_eval_unary_f64(uop, rt_get_f64(in, i)));
    }
    return true;
}

/* 4. Elementwise binary */
typedef enum {
    BOP_ADD, BOP_SUB, BOP_MUL, BOP_DIV, BOP_POW, BOP_MAX, BOP_MIN,
    BOP_EQ, BOP_NE, BOP_LT, BOP_LE, BOP_GT, BOP_GE
} RtBinaryOp;

/* Quiet IEEE-754 float comparisons via integer bits (-0.0 == +0.0, NaN != anything,
 * all ordered compares false on NaN) so GCC and Clang never emit trapping comiss/comisd. */
static inline bool rt_cmp_f32(RtBinaryOp bop, float x, float y) {
    uint32_t ux = rt_f32_bits(x), uy = rt_f32_bits(y);
    uint32_t ax = ux & 0x7fffffffu, ay = uy & 0x7fffffffu;
    bool nan = (ax > 0x7f800000u) | (ay > 0x7f800000u);
    uint32_t mx = 0u - (ux >> 31), my = 0u - (uy >> 31);
    int32_t kx = (int32_t)((ax ^ mx) - mx), ky = (int32_t)((ay ^ my) - my);
    bool r = (bop == BOP_EQ) ? (kx == ky) : (bop == BOP_NE) ? (kx != ky) :
             (bop == BOP_LT) ? (kx < ky)  : (bop == BOP_LE) ? (kx <= ky) :
             (bop == BOP_GT) ? (kx > ky)  : (kx >= ky);
    return (bop == BOP_NE) ? (r | nan) : (r & !nan);
}

static inline bool rt_cmp_f64(RtBinaryOp bop, double x, double y) {
    uint64_t ux = rt_f64_bits(x), uy = rt_f64_bits(y);
    uint64_t ax = ux & UINT64_C(0x7fffffffffffffff), ay = uy & UINT64_C(0x7fffffffffffffff);
    bool nan = (ax > UINT64_C(0x7ff0000000000000)) | (ay > UINT64_C(0x7ff0000000000000));
    uint64_t mx = UINT64_C(0) - (ux >> 63), my = UINT64_C(0) - (uy >> 63);
    int64_t kx = (int64_t)((ax ^ mx) - mx), ky = (int64_t)((ay ^ my) - my);
    bool r = (bop == BOP_EQ) ? (kx == ky) : (bop == BOP_NE) ? (kx != ky) :
             (bop == BOP_LT) ? (kx < ky)  : (bop == BOP_LE) ? (kx <= ky) :
             (bop == BOP_GT) ? (kx > ky)  : (kx >= ky);
    return (bop == BOP_NE) ? (r | nan) : (r & !nan);
}

/* Vectorized quiet float comparison loops with hoisted opcode and broadcast stride. */
static void rt_ew_cmp_f32(RtBinaryOp bop, const float * __restrict__ ap,
                          const float * __restrict__ bp, int64_t sa, int64_t sb,
                          uint8_t * __restrict__ op_p, int64_t n) {
    int64_t i = 0;
#if defined(__AVX512F__)
    const __m512i vabs = _mm512_set1_epi32(0x7fffffff);
    const __m512i vinf = _mm512_set1_epi32(0x7f800000);
#if defined(__AVX512BW__) && defined(__AVX512VL__)
#define RT_CMP32_STORE(DST, MASK) _mm_storeu_si128((__m128i *)(void *)(DST), _mm_maskz_set1_epi8((MASK), 1))
#else
#define RT_CMP32_STORE(DST, MASK) \
    _mm_storeu_si128((__m128i *)(void *)(DST), _mm512_cvtepi32_epi8(_mm512_maskz_set1_epi32((MASK), 1)))
#endif
#define RT_CMP32_VV_LOOP(CMP_EXPR)                                                              \
    for (; i + 16 <= n; i += 16) {                                                              \
        __m512i ux = _mm512_loadu_si512((const void *)(ap + i));                                \
        __m512i uy = _mm512_loadu_si512((const void *)(bp + i));                                \
        __m512i ax = _mm512_and_si512(ux, vabs);                                                \
        __m512i ay = _mm512_and_si512(uy, vabs);                                                \
        __mmask16 ord = _mm512_cmple_epi32_mask(ax, vinf) & _mm512_cmple_epi32_mask(ay, vinf);  \
        __m512i sx = _mm512_srai_epi32(ux, 31);                                                 \
        __m512i sy = _mm512_srai_epi32(uy, 31);                                                 \
        __m512i kx = _mm512_sub_epi32(_mm512_xor_si512(ax, sx), sx);                            \
        __m512i ky = _mm512_sub_epi32(_mm512_xor_si512(ay, sy), sy);                            \
        __mmask16 m = (CMP_EXPR);                                                               \
        RT_CMP32_STORE(op_p + i, m);                                                            \
    }
#define RT_CMP32_VS_LOOP(SRC, VKY, CMP_EXPR)                                                    \
    for (; i + 16 <= n; i += 16) {                                                              \
        __m512i ux = _mm512_loadu_si512((const void *)((SRC) + i));                             \
        __m512i ax = _mm512_and_si512(ux, vabs);                                                \
        __mmask16 ord = _mm512_cmple_epi32_mask(ax, vinf);                                      \
        __m512i sx = _mm512_srai_epi32(ux, 31);                                                 \
        __m512i kx = _mm512_sub_epi32(_mm512_xor_si512(ax, sx), sx);                            \
        __m512i ky = (VKY);                                                                     \
        __mmask16 m = (CMP_EXPR);                                                               \
        RT_CMP32_STORE(op_p + i, m);                                                            \
    }
    if (sa == 1 && sb == 1) {
        switch (bop) {
            case BOP_EQ: RT_CMP32_VV_LOOP(_mm512_mask_cmpeq_epi32_mask(ord, kx, ky)); break;
            case BOP_NE: RT_CMP32_VV_LOOP((__mmask16)((~ord) | _mm512_cmpneq_epi32_mask(kx, ky))); break;
            case BOP_LT: RT_CMP32_VV_LOOP(_mm512_mask_cmplt_epi32_mask(ord, kx, ky)); break;
            case BOP_LE: RT_CMP32_VV_LOOP(_mm512_mask_cmple_epi32_mask(ord, kx, ky)); break;
            case BOP_GT: RT_CMP32_VV_LOOP(_mm512_mask_cmpgt_epi32_mask(ord, kx, ky)); break;
            case BOP_GE: RT_CMP32_VV_LOOP(_mm512_mask_cmpge_epi32_mask(ord, kx, ky)); break;
            default: break;
        }
    } else if (sa == 1 && sb == 0 && n > 0) {
        uint32_t uy0 = rt_f32_bits(bp[0]), ay0 = uy0 & 0x7fffffffu;
        if (ay0 > 0x7f800000u) {
            memset(op_p, (bop == BOP_NE) ? 1 : 0, (size_t)n);
            return;
        }
        int32_t ky0 = (uy0 & 0x80000000u) ? -(int32_t)ay0 : (int32_t)ay0;
        const __m512i vky = _mm512_set1_epi32(ky0);
        switch (bop) {
            case BOP_EQ: RT_CMP32_VS_LOOP(ap, vky, _mm512_mask_cmpeq_epi32_mask(ord, kx, ky)); break;
            case BOP_NE: RT_CMP32_VS_LOOP(ap, vky, (__mmask16)((~ord) | _mm512_cmpneq_epi32_mask(kx, ky))); break;
            case BOP_LT: RT_CMP32_VS_LOOP(ap, vky, _mm512_mask_cmplt_epi32_mask(ord, kx, ky)); break;
            case BOP_LE: RT_CMP32_VS_LOOP(ap, vky, _mm512_mask_cmple_epi32_mask(ord, kx, ky)); break;
            case BOP_GT: RT_CMP32_VS_LOOP(ap, vky, _mm512_mask_cmpgt_epi32_mask(ord, kx, ky)); break;
            case BOP_GE: RT_CMP32_VS_LOOP(ap, vky, _mm512_mask_cmpge_epi32_mask(ord, kx, ky)); break;
            default: break;
        }
    } else if (sa == 0 && sb == 1 && n > 0) {
        uint32_t ux0 = rt_f32_bits(ap[0]), ax0 = ux0 & 0x7fffffffu;
        if (ax0 > 0x7f800000u) {
            memset(op_p, (bop == BOP_NE) ? 1 : 0, (size_t)n);
            return;
        }
        int32_t kx0 = (ux0 & 0x80000000u) ? -(int32_t)ax0 : (int32_t)ax0;
        const __m512i vkx = _mm512_set1_epi32(kx0);
        switch (bop) {
            case BOP_EQ: RT_CMP32_VS_LOOP(bp, vkx, _mm512_mask_cmpeq_epi32_mask(ord, ky, kx)); break;
            case BOP_NE: RT_CMP32_VS_LOOP(bp, vkx, (__mmask16)((~ord) | _mm512_cmpneq_epi32_mask(ky, kx))); break;
            case BOP_LT: RT_CMP32_VS_LOOP(bp, vkx, _mm512_mask_cmplt_epi32_mask(ord, ky, kx)); break;
            case BOP_LE: RT_CMP32_VS_LOOP(bp, vkx, _mm512_mask_cmple_epi32_mask(ord, ky, kx)); break;
            case BOP_GT: RT_CMP32_VS_LOOP(bp, vkx, _mm512_mask_cmpgt_epi32_mask(ord, ky, kx)); break;
            case BOP_GE: RT_CMP32_VS_LOOP(bp, vkx, _mm512_mask_cmpge_epi32_mask(ord, ky, kx)); break;
            default: break;
        }
    }
#undef RT_CMP32_VS_LOOP
#undef RT_CMP32_VV_LOOP
#undef RT_CMP32_STORE
#endif
    switch (bop) {
        case BOP_EQ: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f32(BOP_EQ, ap[i * sa], bp[i * sb]); break;
        case BOP_NE: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f32(BOP_NE, ap[i * sa], bp[i * sb]); break;
        case BOP_LT: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f32(BOP_LT, ap[i * sa], bp[i * sb]); break;
        case BOP_LE: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f32(BOP_LE, ap[i * sa], bp[i * sb]); break;
        case BOP_GT: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f32(BOP_GT, ap[i * sa], bp[i * sb]); break;
        case BOP_GE: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f32(BOP_GE, ap[i * sa], bp[i * sb]); break;
        default: break;
    }
}

static void rt_ew_cmp_f64(RtBinaryOp bop, const double * __restrict__ ap,
                          const double * __restrict__ bp, int64_t sa, int64_t sb,
                          uint8_t * __restrict__ op_p, int64_t n) {
    int64_t i = 0;
#if defined(__AVX512F__)
    const __m512i vabs = _mm512_set1_epi64(INT64_C(0x7fffffffffffffff));
    const __m512i vinf = _mm512_set1_epi64(INT64_C(0x7ff0000000000000));
#if defined(__AVX512BW__) && defined(__AVX512VL__)
#define RT_CMP64_STORE(DST, MASK) _mm_storel_epi64((__m128i *)(void *)(DST), _mm_maskz_set1_epi8((__mmask16)(MASK), 1))
#else
#define RT_CMP64_STORE(DST, MASK) \
    _mm_storel_epi64((__m128i *)(void *)(DST), _mm512_cvtepi64_epi8(_mm512_maskz_set1_epi64((MASK), 1)))
#endif
#define RT_CMP64_VV_LOOP(CMP_EXPR)                                                              \
    for (; i + 8 <= n; i += 8) {                                                                \
        __m512i ux = _mm512_loadu_si512((const void *)(ap + i));                                \
        __m512i uy = _mm512_loadu_si512((const void *)(bp + i));                                \
        __m512i ax = _mm512_and_si512(ux, vabs);                                                \
        __m512i ay = _mm512_and_si512(uy, vabs);                                                \
        __mmask8 ord = _mm512_cmple_epi64_mask(ax, vinf) & _mm512_cmple_epi64_mask(ay, vinf);   \
        __m512i sx = _mm512_srai_epi64(ux, 63);                                                 \
        __m512i sy = _mm512_srai_epi64(uy, 63);                                                 \
        __m512i kx = _mm512_sub_epi64(_mm512_xor_si512(ax, sx), sx);                            \
        __m512i ky = _mm512_sub_epi64(_mm512_xor_si512(ay, sy), sy);                            \
        __mmask8 m = (CMP_EXPR);                                                                \
        RT_CMP64_STORE(op_p + i, m);                                                            \
    }
#define RT_CMP64_VS_LOOP(SRC, VKY, CMP_EXPR)                                                    \
    for (; i + 8 <= n; i += 8) {                                                                \
        __m512i ux = _mm512_loadu_si512((const void *)((SRC) + i));                             \
        __m512i ax = _mm512_and_si512(ux, vabs);                                                \
        __mmask8 ord = _mm512_cmple_epi64_mask(ax, vinf);                                       \
        __m512i sx = _mm512_srai_epi64(ux, 63);                                                 \
        __m512i kx = _mm512_sub_epi64(_mm512_xor_si512(ax, sx), sx);                            \
        __m512i ky = (VKY);                                                                     \
        __mmask8 m = (CMP_EXPR);                                                                \
        RT_CMP64_STORE(op_p + i, m);                                                            \
    }
    if (sa == 1 && sb == 1) {
        switch (bop) {
            case BOP_EQ: RT_CMP64_VV_LOOP(_mm512_mask_cmpeq_epi64_mask(ord, kx, ky)); break;
            case BOP_NE: RT_CMP64_VV_LOOP((__mmask8)((~ord) | _mm512_cmpneq_epi64_mask(kx, ky))); break;
            case BOP_LT: RT_CMP64_VV_LOOP(_mm512_mask_cmplt_epi64_mask(ord, kx, ky)); break;
            case BOP_LE: RT_CMP64_VV_LOOP(_mm512_mask_cmple_epi64_mask(ord, kx, ky)); break;
            case BOP_GT: RT_CMP64_VV_LOOP(_mm512_mask_cmpgt_epi64_mask(ord, kx, ky)); break;
            case BOP_GE: RT_CMP64_VV_LOOP(_mm512_mask_cmpge_epi64_mask(ord, kx, ky)); break;
            default: break;
        }
    } else if (sa == 1 && sb == 0 && n > 0) {
        uint64_t uy0 = rt_f64_bits(bp[0]), ay0 = uy0 & UINT64_C(0x7fffffffffffffff);
        if (ay0 > UINT64_C(0x7ff0000000000000)) {
            memset(op_p, (bop == BOP_NE) ? 1 : 0, (size_t)n);
            return;
        }
        int64_t ky0 = (uy0 >> 63) ? -(int64_t)ay0 : (int64_t)ay0;
        const __m512i vky = _mm512_set1_epi64((long long)ky0);
        switch (bop) {
            case BOP_EQ: RT_CMP64_VS_LOOP(ap, vky, _mm512_mask_cmpeq_epi64_mask(ord, kx, ky)); break;
            case BOP_NE: RT_CMP64_VS_LOOP(ap, vky, (__mmask8)((~ord) | _mm512_cmpneq_epi64_mask(kx, ky))); break;
            case BOP_LT: RT_CMP64_VS_LOOP(ap, vky, _mm512_mask_cmplt_epi64_mask(ord, kx, ky)); break;
            case BOP_LE: RT_CMP64_VS_LOOP(ap, vky, _mm512_mask_cmple_epi64_mask(ord, kx, ky)); break;
            case BOP_GT: RT_CMP64_VS_LOOP(ap, vky, _mm512_mask_cmpgt_epi64_mask(ord, kx, ky)); break;
            case BOP_GE: RT_CMP64_VS_LOOP(ap, vky, _mm512_mask_cmpge_epi64_mask(ord, kx, ky)); break;
            default: break;
        }
    } else if (sa == 0 && sb == 1 && n > 0) {
        uint64_t ux0 = rt_f64_bits(ap[0]), ax0 = ux0 & UINT64_C(0x7fffffffffffffff);
        if (ax0 > UINT64_C(0x7ff0000000000000)) {
            memset(op_p, (bop == BOP_NE) ? 1 : 0, (size_t)n);
            return;
        }
        int64_t kx0 = (ux0 >> 63) ? -(int64_t)ax0 : (int64_t)ax0;
        const __m512i vkx = _mm512_set1_epi64((long long)kx0);
        switch (bop) {
            case BOP_EQ: RT_CMP64_VS_LOOP(bp, vkx, _mm512_mask_cmpeq_epi64_mask(ord, ky, kx)); break;
            case BOP_NE: RT_CMP64_VS_LOOP(bp, vkx, (__mmask8)((~ord) | _mm512_cmpneq_epi64_mask(ky, kx))); break;
            case BOP_LT: RT_CMP64_VS_LOOP(bp, vkx, _mm512_mask_cmplt_epi64_mask(ord, ky, kx)); break;
            case BOP_LE: RT_CMP64_VS_LOOP(bp, vkx, _mm512_mask_cmple_epi64_mask(ord, ky, kx)); break;
            case BOP_GT: RT_CMP64_VS_LOOP(bp, vkx, _mm512_mask_cmpgt_epi64_mask(ord, ky, kx)); break;
            case BOP_GE: RT_CMP64_VS_LOOP(bp, vkx, _mm512_mask_cmpge_epi64_mask(ord, ky, kx)); break;
            default: break;
        }
    }
#undef RT_CMP64_VS_LOOP
#undef RT_CMP64_VV_LOOP
#undef RT_CMP64_STORE
#endif
    switch (bop) {
        case BOP_EQ: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f64(BOP_EQ, ap[i * sa], bp[i * sb]); break;
        case BOP_NE: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f64(BOP_NE, ap[i * sa], bp[i * sb]); break;
        case BOP_LT: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f64(BOP_LT, ap[i * sa], bp[i * sb]); break;
        case BOP_LE: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f64(BOP_LE, ap[i * sa], bp[i * sb]); break;
        case BOP_GT: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f64(BOP_GT, ap[i * sa], bp[i * sb]); break;
        case BOP_GE: for (; i < n; ++i) op_p[i] = (uint8_t)rt_cmp_f64(BOP_GE, ap[i * sa], bp[i * sb]); break;
        default: break;
    }
}

/* Explicit trap-free SIMD elementwise max/min for f32 (0 traps on qNaN/sNaN, exact +0 > -0, canonical qNaN).
 * Every SIMD loop hoists is_max outside the loop; AVX2/AVX/SSE2 sanitize NaN lanes to +0.0 via
 * data-dependent integer bit-masks before vmaxps/vminps so no NaN operand can ever reach FP hardware. */
static void rt_ew_maxmin_f32(bool is_max, const float *ap, const float *bp,
                             int64_t sa, int64_t sb, float * __restrict__ op_p, int64_t n) {
    if (sa == 0 && sb == 0) {
        float v = is_max ? rt_max_f32(ap[0], bp[0]) : rt_min_f32(ap[0], bp[0]);
        for (int64_t i = 0; i < n; ++i) op_p[i] = v;
        return;
    }
    if (sa == 0 || sb == 0) {
        const float * __restrict__ vp = (sa == 0) ? bp : ap;
        float sv = (sa == 0) ? ap[0] : bp[0];
        uint32_t su = rt_f32_bits(sv);
        if ((su & 0x7fffffffu) > 0x7f800000u) {
            float qn = (float)NAN;
            for (int64_t i = 0; i < n; ++i) op_p[i] = qn;
            return;
        }
        int64_t i = 0;
#if defined(__AVX512F__)
        const __m512i v7fff = _mm512_set1_epi32(0x7fffffff);
        const __m512i vinf = _mm512_set1_epi32(0x7f800000);
        const __m512i vqnan = _mm512_set1_epi32(0x7fc00000);
        const __m512i vs = _mm512_set1_epi32((int)su);
        const __m512i ks = _mm512_set1_epi32(rt_f32_ord_key(su));
#define RT_EW32_512_VS(PB)                                                             \
        for (; i + 16 <= n; i += 16) {                                                 \
            __m512i va = _mm512_loadu_si512((const void *)(vp + i));                   \
            __m512i ka = rt_ops_f32_key512(va, v7fff);                                 \
            __mmask16 nm = _mm512_cmpgt_epi32_mask(_mm512_and_si512(va, v7fff), vinf); \
            __mmask16 pb = (PB);                                                       \
            __m512i res = _mm512_mask_mov_epi32(_mm512_mask_mov_epi32(va, pb, vs), nm, vqnan); \
            _mm512_storeu_si512((void *)(op_p + i), res);                              \
        }
        if (is_max) { RT_EW32_512_VS(_mm512_cmpgt_epi32_mask(ks, ka)) }
        else { RT_EW32_512_VS(_mm512_cmpgt_epi32_mask(ka, ks)) }
#undef RT_EW32_512_VS
#elif defined(__AVX2__)
        const __m256i v7fff = _mm256_set1_epi32(0x7fffffff);
        const __m256i vinf = _mm256_set1_epi32(0x7f800000);
        const __m256 vqnan = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000));
        const __m256 vs = _mm256_set1_ps(sv);
#define RT_EW32_256_VS(COMB)                                                                        \
        for (; i + 8 <= n; i += 8) {                                                                \
            __m256i va = _mm256_loadu_si256((const __m256i *)(const void *)(vp + i));               \
            __m256 nmp = _mm256_castsi256_ps(_mm256_cmpgt_epi32(_mm256_and_si256(va, v7fff), vinf)); \
            __m256 ca = _mm256_andnot_ps(nmp, _mm256_castsi256_ps(va));                             \
            __m256 r = (COMB);                                                                      \
            r = _mm256_or_ps(_mm256_andnot_ps(nmp, r), _mm256_and_ps(nmp, vqnan));                  \
            _mm256_storeu_ps(op_p + i, r);                                                          \
        }
        if (is_max) { RT_EW32_256_VS(_mm256_and_ps(_mm256_max_ps(ca, vs), _mm256_max_ps(vs, ca))) }
        else { RT_EW32_256_VS(_mm256_or_ps(_mm256_min_ps(ca, vs), _mm256_min_ps(vs, ca))) }
#undef RT_EW32_256_VS
#elif defined(__AVX__)
        const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
        const __m128i vinf = _mm_set1_epi32(0x7f800000);
        const __m256 vqnan = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000));
        const __m256 vs = _mm256_set1_ps(sv);
#define RT_EW32_AVX1_VS(COMB)                                                                       \
        for (; i + 8 <= n; i += 8) {                                                                \
            __m256 v = _mm256_loadu_ps(vp + i);                                                     \
            __m128i lo = _mm_castps_si128(_mm256_castps256_ps128(v));                               \
            __m128i hi = _mm_castps_si128(_mm256_extractf128_ps(v, 1));                             \
            __m128i nlo = _mm_cmpgt_epi32(_mm_and_si128(lo, v7fff), vinf);                          \
            __m128i nhi = _mm_cmpgt_epi32(_mm_and_si128(hi, v7fff), vinf);                          \
            __m256 nmp = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(nlo), nhi, 1)); \
            __m256 ca = _mm256_andnot_ps(nmp, v);                                                   \
            __m256 r = (COMB);                                                                      \
            r = _mm256_or_ps(_mm256_andnot_ps(nmp, r), _mm256_and_ps(nmp, vqnan));                  \
            _mm256_storeu_ps(op_p + i, r);                                                          \
        }
        if (is_max) { RT_EW32_AVX1_VS(_mm256_and_ps(_mm256_max_ps(ca, vs), _mm256_max_ps(vs, ca))) }
        else { RT_EW32_AVX1_VS(_mm256_or_ps(_mm256_min_ps(ca, vs), _mm256_min_ps(vs, ca))) }
#undef RT_EW32_AVX1_VS
#elif defined(__SSE2__)
        const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
        const __m128i vinf = _mm_set1_epi32(0x7f800000);
        const __m128 vqnan = _mm_castsi128_ps(_mm_set1_epi32(0x7fc00000));
        const __m128 vs = _mm_set1_ps(sv);
#define RT_EW32_SSE2_VS(COMB)                                                               \
        for (; i + 4 <= n; i += 4) {                                                        \
            __m128i va = _mm_loadu_si128((const __m128i *)(const void *)(vp + i));          \
            __m128 nmp = _mm_castsi128_ps(_mm_cmpgt_epi32(_mm_and_si128(va, v7fff), vinf)); \
            __m128 ca = _mm_andnot_ps(nmp, _mm_castsi128_ps(va));                           \
            __m128 r = (COMB);                                                              \
            r = _mm_or_ps(_mm_andnot_ps(nmp, r), _mm_and_ps(nmp, vqnan));                   \
            _mm_storeu_ps(op_p + i, r);                                                     \
        }
        if (is_max) { RT_EW32_SSE2_VS(_mm_and_ps(_mm_max_ps(ca, vs), _mm_max_ps(vs, ca))) }
        else { RT_EW32_SSE2_VS(_mm_or_ps(_mm_min_ps(ca, vs), _mm_min_ps(vs, ca))) }
#undef RT_EW32_SSE2_VS
#else
        const int32_t ks = rt_f32_ord_key(su);
        if (is_max) {
            for (; i < n; ++i) {
                uint32_t ua = rt_f32_bits(vp[i]);
                uint32_t sel = ks > rt_f32_ord_key(ua) ? su : ua;
                op_p[i] = rt_f32_from_bits((ua & 0x7fffffffu) > 0x7f800000u ? 0x7fc00000u : sel);
            }
        } else {
            for (; i < n; ++i) {
                uint32_t ua = rt_f32_bits(vp[i]);
                uint32_t sel = rt_f32_ord_key(ua) > ks ? su : ua;
                op_p[i] = rt_f32_from_bits((ua & 0x7fffffffu) > 0x7f800000u ? 0x7fc00000u : sel);
            }
        }
        return;
#endif
        if (is_max) { for (; i < n; ++i) op_p[i] = rt_max_f32(vp[i], sv); }
        else { for (; i < n; ++i) op_p[i] = rt_min_f32(vp[i], sv); }
        return;
    }
    const float * __restrict__ rap = ap;
    const float * __restrict__ rbp = bp;
    int64_t i = 0;
#if defined(__AVX512F__)
    const __m512i v7fff = _mm512_set1_epi32(0x7fffffff);
    const __m512i vinf = _mm512_set1_epi32(0x7f800000);
    const __m512i vqnan = _mm512_set1_epi32(0x7fc00000);
#define RT_EW32_512_VV_SAFE(VA, VB, OUT, PB)                                                   \
    do {                                                                                       \
        __m512i ka = rt_ops_f32_key512((VA), v7fff);                                           \
        __m512i kb = rt_ops_f32_key512((VB), v7fff);                                           \
        __mmask16 nm_ = _mm512_cmpgt_epi32_mask(                                               \
            _mm512_max_epi32(_mm512_and_si512((VA), v7fff), _mm512_and_si512((VB), v7fff)), vinf); \
        __mmask16 pb_ = (PB);                                                                  \
        _mm512_storeu_si512((void *)(OUT),                                                     \
                            _mm512_mask_mov_epi32(_mm512_mask_mov_epi32((VA), pb_, (VB)), nm_, vqnan)); \
    } while (0)
#if defined(__AVX512DQ__)
#define RT_EW32_512_NAN4()                                                                     \
    ((__mmask16)(_mm512_fpclass_ps_mask(_mm512_castsi512_ps(va0), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(vb0), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(va1), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(vb1), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(va2), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(vb2), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(va3), 0x81) |                      \
                 _mm512_fpclass_ps_mask(_mm512_castsi512_ps(vb3), 0x81)))
#else
#define RT_EW32_512_NAN4()                                                                     \
    _mm512_cmpgt_epi32_mask(                                                                   \
        _mm512_max_epi32(                                                                      \
            _mm512_max_epi32(_mm512_max_epi32(_mm512_and_si512(va0, v7fff), _mm512_and_si512(vb0, v7fff)), \
                             _mm512_max_epi32(_mm512_and_si512(va1, v7fff), _mm512_and_si512(vb1, v7fff))), \
            _mm512_max_epi32(_mm512_max_epi32(_mm512_and_si512(va2, v7fff), _mm512_and_si512(vb2, v7fff)), \
                             _mm512_max_epi32(_mm512_and_si512(va3, v7fff), _mm512_and_si512(vb3, v7fff)))), \
        vinf)
#endif
#define RT_EW32_512_VV(COMB, PB)                                                               \
    for (; i + 64 <= n; i += 64) {                                                             \
        __m512i va0 = _mm512_loadu_si512((const void *)(rap + i));                             \
        __m512i vb0 = _mm512_loadu_si512((const void *)(rbp + i));                             \
        __m512i va1 = _mm512_loadu_si512((const void *)(rap + i + 16));                        \
        __m512i vb1 = _mm512_loadu_si512((const void *)(rbp + i + 16));                        \
        __m512i va2 = _mm512_loadu_si512((const void *)(rap + i + 32));                        \
        __m512i vb2 = _mm512_loadu_si512((const void *)(rbp + i + 32));                        \
        __m512i va3 = _mm512_loadu_si512((const void *)(rap + i + 48));                        \
        __m512i vb3 = _mm512_loadu_si512((const void *)(rbp + i + 48));                        \
        if (__builtin_expect(RT_EW32_512_NAN4() == 0, 1)) {                                    \
            __m512 ca = _mm512_castsi512_ps(va0), cb = _mm512_castsi512_ps(vb0);               \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_ps(op_p + i, (COMB));              \
            ca = _mm512_castsi512_ps(va1); cb = _mm512_castsi512_ps(vb1);                      \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_ps(op_p + i + 16, (COMB));         \
            ca = _mm512_castsi512_ps(va2); cb = _mm512_castsi512_ps(vb2);                      \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_ps(op_p + i + 32, (COMB));         \
            ca = _mm512_castsi512_ps(va3); cb = _mm512_castsi512_ps(vb3);                      \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_ps(op_p + i + 48, (COMB));         \
        } else {                                                                               \
            RT_EW32_512_VV_SAFE(va0, vb0, op_p + i, PB);                                       \
            RT_EW32_512_VV_SAFE(va1, vb1, op_p + i + 16, PB);                                  \
            RT_EW32_512_VV_SAFE(va2, vb2, op_p + i + 32, PB);                                  \
            RT_EW32_512_VV_SAFE(va3, vb3, op_p + i + 48, PB);                                  \
        }                                                                                      \
    }                                                                                          \
    for (; i + 16 <= n; i += 16) {                                                             \
        __m512i va = _mm512_loadu_si512((const void *)(rap + i));                              \
        __m512i vb = _mm512_loadu_si512((const void *)(rbp + i));                              \
        RT_EW32_512_VV_SAFE(va, vb, op_p + i, PB);                                             \
    }
    if (is_max) {
        RT_EW32_512_VV(_mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(ca, cb)),
                                                            _mm512_castps_si512(_mm512_max_ps(cb, ca)))),
                       _mm512_cmpgt_epi32_mask(kb, ka))
    } else {
        RT_EW32_512_VV(_mm512_castsi512_ps(_mm512_or_si512(_mm512_castps_si512(_mm512_min_ps(ca, cb)),
                                                           _mm512_castps_si512(_mm512_min_ps(cb, ca)))),
                       _mm512_cmpgt_epi32_mask(ka, kb))
    }
#undef RT_EW32_512_VV
#undef RT_EW32_512_NAN4
#undef RT_EW32_512_VV_SAFE
#elif defined(__AVX2__)
    const __m256i v7fff = _mm256_set1_epi32(0x7fffffff);
    const __m256i vinf = _mm256_set1_epi32(0x7f800000);
    const __m256 vqnan = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000));
#define RT_EW32_256_VV_SAFE(VA, VB, OUT, COMB)                                                  \
    do {                                                                                        \
        __m256i nm_ = _mm256_cmpgt_epi32(                                                       \
            _mm256_max_epi32(_mm256_and_si256((VA), v7fff), _mm256_and_si256((VB), v7fff)), vinf); \
        __m256 nmp_ = _mm256_castsi256_ps(nm_);                                                 \
        __m256 ca = _mm256_andnot_ps(nmp_, _mm256_castsi256_ps(VA));                            \
        __m256 cb = _mm256_andnot_ps(nmp_, _mm256_castsi256_ps(VB));                            \
        _mm256_storeu_ps((OUT), _mm256_or_ps((COMB), _mm256_and_ps(nmp_, vqnan)));              \
    } while (0)
#define RT_EW32_256_VV(COMB)                                                                    \
    for (; i + 32 <= n; i += 32) {                                                              \
        __m256i va0 = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i));             \
        __m256i vb0 = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i));             \
        __m256i va1 = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i + 8));         \
        __m256i vb1 = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i + 8));         \
        __m256i va2 = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i + 16));        \
        __m256i vb2 = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i + 16));        \
        __m256i va3 = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i + 24));        \
        __m256i vb3 = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i + 24));        \
        __m256i m0 = _mm256_max_epi32(_mm256_and_si256(va0, v7fff), _mm256_and_si256(vb0, v7fff)); \
        __m256i m1 = _mm256_max_epi32(_mm256_and_si256(va1, v7fff), _mm256_and_si256(vb1, v7fff)); \
        __m256i m2 = _mm256_max_epi32(_mm256_and_si256(va2, v7fff), _mm256_and_si256(vb2, v7fff)); \
        __m256i m3 = _mm256_max_epi32(_mm256_and_si256(va3, v7fff), _mm256_and_si256(vb3, v7fff)); \
        __m256i mx = _mm256_max_epi32(_mm256_max_epi32(m0, m1), _mm256_max_epi32(m2, m3));      \
        if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx, vinf)) == 0, 1)) {     \
            __m256 ca = _mm256_castsi256_ps(va0), cb = _mm256_castsi256_ps(vb0);                \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_ps(op_p + i, (COMB));               \
            ca = _mm256_castsi256_ps(va1); cb = _mm256_castsi256_ps(vb1);                       \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_ps(op_p + i + 8, (COMB));           \
            ca = _mm256_castsi256_ps(va2); cb = _mm256_castsi256_ps(vb2);                       \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_ps(op_p + i + 16, (COMB));          \
            ca = _mm256_castsi256_ps(va3); cb = _mm256_castsi256_ps(vb3);                       \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_ps(op_p + i + 24, (COMB));          \
        } else {                                                                                \
            RT_EW32_256_VV_SAFE(va0, vb0, op_p + i, COMB);                                      \
            RT_EW32_256_VV_SAFE(va1, vb1, op_p + i + 8, COMB);                                  \
            RT_EW32_256_VV_SAFE(va2, vb2, op_p + i + 16, COMB);                                 \
            RT_EW32_256_VV_SAFE(va3, vb3, op_p + i + 24, COMB);                                 \
        }                                                                                       \
    }                                                                                           \
    for (; i + 8 <= n; i += 8) {                                                                \
        __m256i va = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i));              \
        __m256i vb = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i));              \
        RT_EW32_256_VV_SAFE(va, vb, op_p + i, COMB);                                            \
    }
    if (is_max) { RT_EW32_256_VV(_mm256_and_ps(_mm256_max_ps(ca, cb), _mm256_max_ps(cb, ca))) }
    else { RT_EW32_256_VV(_mm256_or_ps(_mm256_min_ps(ca, cb), _mm256_min_ps(cb, ca))) }
#undef RT_EW32_256_VV
#undef RT_EW32_256_VV_SAFE
#elif defined(__AVX__)
    const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
    const __m128i vinf = _mm_set1_epi32(0x7f800000);
    const __m256 v7fff_ps = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fffffff));
    const __m256 vqnan = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000));
#define RT_EW32_AVX1_VV_SAFE(VA, VB, OUT, COMB)                                                      \
    do {                                                                                             \
        __m128i alo_ = _mm_castps_si128(_mm256_castps256_ps128(VA));                                 \
        __m128i ahi_ = _mm_castps_si128(_mm256_extractf128_ps((VA), 1));                             \
        __m128i blo_ = _mm_castps_si128(_mm256_castps256_ps128(VB));                                 \
        __m128i bhi_ = _mm_castps_si128(_mm256_extractf128_ps((VB), 1));                             \
        __m128i nlo_ = _mm_cmpgt_epi32(_mm_max_epi32(_mm_and_si128(alo_, v7fff), _mm_and_si128(blo_, v7fff)), vinf); \
        __m128i nhi_ = _mm_cmpgt_epi32(_mm_max_epi32(_mm_and_si128(ahi_, v7fff), _mm_and_si128(bhi_, v7fff)), vinf); \
        __m256 nmp_ = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(nlo_), nhi_, 1)); \
        __m256 ca = _mm256_andnot_ps(nmp_, (VA));                                                    \
        __m256 cb = _mm256_andnot_ps(nmp_, (VB));                                                    \
        _mm256_storeu_ps((OUT), _mm256_or_ps((COMB), _mm256_and_ps(nmp_, vqnan)));                   \
    } while (0)
#define RT_EW32_AVX1_VV(COMB)                                                                        \
    for (; i + 16 <= n; i += 16) {                                                                   \
        __m256 va0 = _mm256_loadu_ps(rap + i), vb0 = _mm256_loadu_ps(rbp + i);                       \
        __m256 va1 = _mm256_loadu_ps(rap + i + 8), vb1 = _mm256_loadu_ps(rbp + i + 8);               \
        __m256 aa0 = _mm256_and_ps(va0, v7fff_ps), ab0 = _mm256_and_ps(vb0, v7fff_ps);               \
        __m256 aa1 = _mm256_and_ps(va1, v7fff_ps), ab1 = _mm256_and_ps(vb1, v7fff_ps);               \
        __m128i ml0 = _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(aa0)),                   \
                                    _mm_castps_si128(_mm256_castps256_ps128(ab0)));                  \
        __m128i mh0 = _mm_max_epi32(_mm_castps_si128(_mm256_extractf128_ps(aa0, 1)),                 \
                                    _mm_castps_si128(_mm256_extractf128_ps(ab0, 1)));                \
        __m128i ml1 = _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(aa1)),                   \
                                    _mm_castps_si128(_mm256_castps256_ps128(ab1)));                  \
        __m128i mh1 = _mm_max_epi32(_mm_castps_si128(_mm256_extractf128_ps(aa1, 1)),                 \
                                    _mm_castps_si128(_mm256_extractf128_ps(ab1, 1)));                \
        __m128i mx = _mm_max_epi32(_mm_max_epi32(ml0, mh0), _mm_max_epi32(ml1, mh1));                \
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(mx, vinf)) == 0, 1)) {                \
            __m256 ca = va0, cb = vb0; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_ps(op_p + i, (COMB)); \
            ca = va1; cb = vb1; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_ps(op_p + i + 8, (COMB)); \
        } else {                                                                                     \
            RT_EW32_AVX1_VV_SAFE(va0, vb0, op_p + i, COMB);                                          \
            RT_EW32_AVX1_VV_SAFE(va1, vb1, op_p + i + 8, COMB);                                      \
        }                                                                                            \
    }                                                                                                \
    for (; i + 8 <= n; i += 8) {                                                                     \
        __m256 va = _mm256_loadu_ps(rap + i), vb = _mm256_loadu_ps(rbp + i);                         \
        RT_EW32_AVX1_VV_SAFE(va, vb, op_p + i, COMB);                                                \
    }
    if (is_max) { RT_EW32_AVX1_VV(_mm256_and_ps(_mm256_max_ps(ca, cb), _mm256_max_ps(cb, ca))) }
    else { RT_EW32_AVX1_VV(_mm256_or_ps(_mm256_min_ps(ca, cb), _mm256_min_ps(cb, ca))) }
#undef RT_EW32_AVX1_VV
#undef RT_EW32_AVX1_VV_SAFE
#elif defined(__SSE2__)
    const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
    const __m128i vinf = _mm_set1_epi32(0x7f800000);
    const __m128 vqnan = _mm_castsi128_ps(_mm_set1_epi32(0x7fc00000));
#define RT_EW32_SSE2_VV_SAFE(VA, VB, OUT, COMB)                                                     \
    do {                                                                                            \
        __m128i nm_ = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128((VA), v7fff), vinf),               \
                                   _mm_cmpgt_epi32(_mm_and_si128((VB), v7fff), vinf));              \
        __m128 nmp_ = _mm_castsi128_ps(nm_);                                                        \
        __m128 ca = _mm_andnot_ps(nmp_, _mm_castsi128_ps(VA));                                      \
        __m128 cb = _mm_andnot_ps(nmp_, _mm_castsi128_ps(VB));                                      \
        _mm_storeu_ps((OUT), _mm_or_ps((COMB), _mm_and_ps(nmp_, vqnan)));                           \
    } while (0)
#define RT_EW32_SSE2_VV(COMB)                                                                       \
    for (; i + 16 <= n; i += 16) {                                                                  \
        __m128i va0 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i));                    \
        __m128i vb0 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i));                    \
        __m128i va1 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i + 4));                \
        __m128i vb1 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i + 4));                \
        __m128i va2 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i + 8));                \
        __m128i vb2 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i + 8));                \
        __m128i va3 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i + 12));               \
        __m128i vb3 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i + 12));               \
        __m128i n0 = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(va0, v7fff), vinf),                 \
                                  _mm_cmpgt_epi32(_mm_and_si128(vb0, v7fff), vinf));                \
        __m128i n1 = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(va1, v7fff), vinf),                 \
                                  _mm_cmpgt_epi32(_mm_and_si128(vb1, v7fff), vinf));                \
        __m128i n2 = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(va2, v7fff), vinf),                 \
                                  _mm_cmpgt_epi32(_mm_and_si128(vb2, v7fff), vinf));                \
        __m128i n3 = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(va3, v7fff), vinf),                 \
                                  _mm_cmpgt_epi32(_mm_and_si128(vb3, v7fff), vinf));                \
        if (__builtin_expect(_mm_movemask_epi8(_mm_or_si128(_mm_or_si128(n0, n1), _mm_or_si128(n2, n3))) == 0, 1)) { \
            __m128 ca = _mm_castsi128_ps(va0), cb = _mm_castsi128_ps(vb0);                          \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_ps(op_p + i, (COMB));                      \
            ca = _mm_castsi128_ps(va1); cb = _mm_castsi128_ps(vb1);                                 \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_ps(op_p + i + 4, (COMB));                  \
            ca = _mm_castsi128_ps(va2); cb = _mm_castsi128_ps(vb2);                                 \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_ps(op_p + i + 8, (COMB));                  \
            ca = _mm_castsi128_ps(va3); cb = _mm_castsi128_ps(vb3);                                 \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_ps(op_p + i + 12, (COMB));                 \
        } else {                                                                                    \
            RT_EW32_SSE2_VV_SAFE(va0, vb0, op_p + i, COMB);                                         \
            RT_EW32_SSE2_VV_SAFE(va1, vb1, op_p + i + 4, COMB);                                     \
            RT_EW32_SSE2_VV_SAFE(va2, vb2, op_p + i + 8, COMB);                                     \
            RT_EW32_SSE2_VV_SAFE(va3, vb3, op_p + i + 12, COMB);                                    \
        }                                                                                           \
    }                                                                                               \
    for (; i + 4 <= n; i += 4) {                                                                    \
        __m128i va = _mm_loadu_si128((const __m128i *)(const void *)(rap + i));                     \
        __m128i vb = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i));                     \
        RT_EW32_SSE2_VV_SAFE(va, vb, op_p + i, COMB);                                               \
    }
    if (is_max) { RT_EW32_SSE2_VV(_mm_and_ps(_mm_max_ps(ca, cb), _mm_max_ps(cb, ca))) }
    else { RT_EW32_SSE2_VV(_mm_or_ps(_mm_min_ps(ca, cb), _mm_min_ps(cb, ca))) }
#undef RT_EW32_SSE2_VV
#undef RT_EW32_SSE2_VV_SAFE
#else
    if (is_max) {
        for (; i < n; ++i) {
            uint32_t ua = rt_f32_bits(rap[i]), ub = rt_f32_bits(rbp[i]);
            uint32_t m = 0u - (uint32_t)(rt_f32_ord_key(ub) > rt_f32_ord_key(ua));
            uint32_t sel = (ub & m) | (ua & ~m);
            uint32_t nm = 0u - (uint32_t)(((ua & 0x7fffffffu) > 0x7f800000u) | ((ub & 0x7fffffffu) > 0x7f800000u));
            op_p[i] = rt_f32_from_bits((sel & ~nm) | (0x7fc00000u & nm));
        }
    } else {
        for (; i < n; ++i) {
            uint32_t ua = rt_f32_bits(rap[i]), ub = rt_f32_bits(rbp[i]);
            uint32_t m = 0u - (uint32_t)(rt_f32_ord_key(ua) > rt_f32_ord_key(ub));
            uint32_t sel = (ub & m) | (ua & ~m);
            uint32_t nm = 0u - (uint32_t)(((ua & 0x7fffffffu) > 0x7f800000u) | ((ub & 0x7fffffffu) > 0x7f800000u));
            op_p[i] = rt_f32_from_bits((sel & ~nm) | (0x7fc00000u & nm));
        }
    }
    return;
#endif
    if (is_max) { for (; i < n; ++i) op_p[i] = rt_max_f32(rap[i], rbp[i]); }
    else { for (; i < n; ++i) op_p[i] = rt_min_f32(rap[i], rbp[i]); }
}

/* Explicit trap-free SIMD elementwise max/min for f64 (0 traps on qNaN/sNaN, exact +0 > -0, canonical qNaN). */
static void rt_ew_maxmin_f64(bool is_max, const double *ap, const double *bp,
                             int64_t sa, int64_t sb, double * __restrict__ op_p, int64_t n) {
    if (sa == 0 && sb == 0) {
        double v = is_max ? rt_max_f64(ap[0], bp[0]) : rt_min_f64(ap[0], bp[0]);
        for (int64_t i = 0; i < n; ++i) op_p[i] = v;
        return;
    }
    if (sa == 0 || sb == 0) {
        const double * __restrict__ vp = (sa == 0) ? bp : ap;
        double sv = (sa == 0) ? ap[0] : bp[0];
        uint64_t su = rt_f64_bits(sv);
        if ((su & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000)) {
            double qn = (double)NAN;
            for (int64_t i = 0; i < n; ++i) op_p[i] = qn;
            return;
        }
        int64_t i = 0;
#if defined(__AVX512F__)
        const __m512i v7fff = _mm512_set1_epi64(INT64_C(0x7fffffffffffffff));
        const __m512i vinf = _mm512_set1_epi64(INT64_C(0x7ff0000000000000));
        const __m512i vqnan = _mm512_set1_epi64(INT64_C(0x7ff8000000000000));
        const __m512i vs = _mm512_set1_epi64((int64_t)su);
        const __m512i ks = _mm512_set1_epi64(rt_f64_ord_key(su));
#define RT_EW64_512_VS(PB)                                                            \
        for (; i + 8 <= n; i += 8) {                                                  \
            __m512i va = _mm512_loadu_si512((const void *)(vp + i));                  \
            __m512i ka = rt_ops_f64_key512(va, v7fff);                                \
            __mmask8 nm = _mm512_cmpgt_epi64_mask(_mm512_and_si512(va, v7fff), vinf); \
            __mmask8 pb = (PB);                                                       \
            __m512i res = _mm512_mask_mov_epi64(_mm512_mask_mov_epi64(va, pb, vs), nm, vqnan); \
            _mm512_storeu_si512((void *)(op_p + i), res);                             \
        }
        if (is_max) { RT_EW64_512_VS(_mm512_cmpgt_epi64_mask(ks, ka)) }
        else { RT_EW64_512_VS(_mm512_cmpgt_epi64_mask(ka, ks)) }
#undef RT_EW64_512_VS
#elif defined(__AVX2__)
        const __m256i v7fff = _mm256_set1_epi64x(INT64_C(0x7fffffffffffffff));
        const __m256i vinf = _mm256_set1_epi64x(INT64_C(0x7ff0000000000000));
        const __m256d vqnan = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7ff8000000000000)));
        const __m256d vs = _mm256_set1_pd(sv);
#define RT_EW64_256_VS(COMB)                                                                        \
        for (; i + 4 <= n; i += 4) {                                                                \
            __m256i va = _mm256_loadu_si256((const __m256i *)(const void *)(vp + i));               \
            __m256d nmp = _mm256_castsi256_pd(_mm256_cmpgt_epi64(_mm256_and_si256(va, v7fff), vinf)); \
            __m256d ca = _mm256_andnot_pd(nmp, _mm256_castsi256_pd(va));                            \
            __m256d r = (COMB);                                                                     \
            r = _mm256_or_pd(_mm256_andnot_pd(nmp, r), _mm256_and_pd(nmp, vqnan));                  \
            _mm256_storeu_pd(op_p + i, r);                                                          \
        }
        if (is_max) { RT_EW64_256_VS(_mm256_and_pd(_mm256_max_pd(ca, vs), _mm256_max_pd(vs, ca))) }
        else { RT_EW64_256_VS(_mm256_or_pd(_mm256_min_pd(ca, vs), _mm256_min_pd(vs, ca))) }
#undef RT_EW64_256_VS
#elif defined(__AVX__)
        const __m256d vqnan = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7ff8000000000000)));
        const __m256d vs = _mm256_set1_pd(sv);
#define RT_EW64_AVX1_VS(COMB)                                                                       \
        for (; i + 4 <= n; i += 4) {                                                                \
            __m256d v = _mm256_loadu_pd(vp + i);                                                    \
            __m128i nlo = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(v)));          \
            __m128i nhi = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(v, 1)));        \
            __m256d nmp = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(nlo), nhi, 1)); \
            __m256d ca = _mm256_andnot_pd(nmp, v);                                                  \
            __m256d r = (COMB);                                                                     \
            r = _mm256_or_pd(_mm256_andnot_pd(nmp, r), _mm256_and_pd(nmp, vqnan));                  \
            _mm256_storeu_pd(op_p + i, r);                                                          \
        }
        if (is_max) { RT_EW64_AVX1_VS(_mm256_and_pd(_mm256_max_pd(ca, vs), _mm256_max_pd(vs, ca))) }
        else { RT_EW64_AVX1_VS(_mm256_or_pd(_mm256_min_pd(ca, vs), _mm256_min_pd(vs, ca))) }
#undef RT_EW64_AVX1_VS
#elif defined(__SSE2__)
        const __m128i v7fff = _mm_set1_epi64x(INT64_C(0x7fffffffffffffff));
        const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
        const __m128d vqnan = _mm_castsi128_pd(_mm_set1_epi64x(INT64_C(0x7ff8000000000000)));
        const __m128d vs = _mm_set1_pd(sv);
#define RT_EW64_SSE2_VS_SAFE(VA, OUT, COMB)                                                 \
        do {                                                                                \
            __m128d nmp_ = _mm_castsi128_pd(rt_ops_f64_nan_128(VA));                        \
            __m128d ca = _mm_andnot_pd(nmp_, _mm_castsi128_pd(VA));                         \
            __m128d r_ = (COMB);                                                            \
            _mm_storeu_pd((OUT), _mm_or_pd(_mm_andnot_pd(nmp_, r_), _mm_and_pd(nmp_, vqnan))); \
        } while (0)
#define RT_EW64_SSE2_VS(COMB)                                                               \
        for (; i + 8 <= n; i += 8) {                                                        \
            __m128i va0 = _mm_loadu_si128((const __m128i *)(const void *)(vp + i));         \
            __m128i va1 = _mm_loadu_si128((const __m128i *)(const void *)(vp + i + 2));     \
            __m128i va2 = _mm_loadu_si128((const __m128i *)(const void *)(vp + i + 4));     \
            __m128i va3 = _mm_loadu_si128((const __m128i *)(const void *)(vp + i + 6));     \
            __m128i nf = _mm_or_si128(                                                      \
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(va0, v7fff), vbias),               \
                             _mm_add_epi64(_mm_and_si128(va1, v7fff), vbias)),              \
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(va2, v7fff), vbias),               \
                             _mm_add_epi64(_mm_and_si128(va3, v7fff), vbias)));             \
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(nf)) == 0, 1)) {          \
                __m128d ca = _mm_castsi128_pd(va0); __asm__("" : "+x"(ca)); _mm_storeu_pd(op_p + i, (COMB)); \
                ca = _mm_castsi128_pd(va1); __asm__("" : "+x"(ca)); _mm_storeu_pd(op_p + i + 2, (COMB)); \
                ca = _mm_castsi128_pd(va2); __asm__("" : "+x"(ca)); _mm_storeu_pd(op_p + i + 4, (COMB)); \
                ca = _mm_castsi128_pd(va3); __asm__("" : "+x"(ca)); _mm_storeu_pd(op_p + i + 6, (COMB)); \
            } else {                                                                        \
                RT_EW64_SSE2_VS_SAFE(va0, op_p + i, COMB);                                  \
                RT_EW64_SSE2_VS_SAFE(va1, op_p + i + 2, COMB);                              \
                RT_EW64_SSE2_VS_SAFE(va2, op_p + i + 4, COMB);                              \
                RT_EW64_SSE2_VS_SAFE(va3, op_p + i + 6, COMB);                              \
            }                                                                               \
        }                                                                                   \
        for (; i + 2 <= n; i += 2) {                                                        \
            __m128i va = _mm_loadu_si128((const __m128i *)(const void *)(vp + i));          \
            RT_EW64_SSE2_VS_SAFE(va, op_p + i, COMB);                                       \
        }
        if (is_max) { RT_EW64_SSE2_VS(_mm_and_pd(_mm_max_pd(ca, vs), _mm_max_pd(vs, ca))) }
        else { RT_EW64_SSE2_VS(_mm_or_pd(_mm_min_pd(ca, vs), _mm_min_pd(vs, ca))) }
#undef RT_EW64_SSE2_VS
#undef RT_EW64_SSE2_VS_SAFE
#else
#if defined(__GNUC__) || defined(__clang__)
        const int64_t ks = rt_f64_ord_key(su);
        /* Two-stage adaptive screen: Loop 1 uses 4-wide 32-bit hi32 on clean/zero data and breaks to
         * Loop 2 (exact 64-bit NaN screen, 0 false positives on +-Inf) on the first +-Inf chunk.
         * Choosing operand order from sv makes single-compare FP bit-exact on +-0.0. */
#define RT_EW64_PORT_VS(FAST_EXPR, KEY_CMP)                                                         \
        do {                                                                                        \
            for (; i < n; ) {                                                                       \
                int64_t chunk = (n - i > 256) ? 256 : (n - i);                                      \
                uint32_t sp = 0;                                                                    \
                for (int64_t j = 0; j < chunk; ++j)                                                 \
                    sp |= (uint32_t)((rt_f64_hi32(vp + i + j) & 0x7fffffffu) > 0x7fefffffu);        \
                if (__builtin_expect(sp != 0, 0)) break;                                            \
                const double * __restrict__ cv = vp + i;                                            \
                double * __restrict__ co = op_p + i;                                                \
                __asm__("" : "+r"(cv));                                                             \
                for (int64_t j = 0; j < chunk; ++j) {                                               \
                    double a = cv[j];                                                               \
                    co[j] = (FAST_EXPR);                                                            \
                }                                                                                   \
                i += chunk;                                                                         \
            }                                                                                       \
            for (; i < n; ) {                                                                       \
                int64_t chunk = (n - i > 256) ? 256 : (n - i);                                      \
                uint64_t bad = 0;                                                                   \
                for (int64_t j = 0; j < chunk; ++j) {                                               \
                    uint64_t ua;                                                                    \
                    memcpy(&ua, vp + i + j, sizeof ua);                                             \
                    bad |= (ua & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff);      \
                }                                                                                   \
                if (__builtin_expect((bad >> 63) == 0, 1)) {                                        \
                    const double * __restrict__ cv = vp + i;                                        \
                    double * __restrict__ co = op_p + i;                                            \
                    __asm__("" : "+r"(cv));                                                         \
                    for (int64_t j = 0; j < chunk; ++j) {                                           \
                        double a = cv[j];                                                           \
                        co[j] = (FAST_EXPR);                                                        \
                    }                                                                               \
                } else {                                                                            \
                    for (int64_t j = 0; j < chunk; ++j) {                                           \
                        uint64_t ua = rt_f64_bits(vp[i + j]);                                       \
                        uint64_t sel = (KEY_CMP) ? su : ua;                                         \
                        op_p[i + j] = rt_f64_from_bits(                                             \
                            (ua & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000)      \
                                ? UINT64_C(0x7ff8000000000000) : sel);                              \
                    }                                                                               \
                }                                                                                   \
                i += chunk;                                                                         \
            }                                                                                       \
        } while (0)
        if (is_max) {
            if (su == UINT64_C(0x8000000000000000)) { RT_EW64_PORT_VS((sv > a) ? sv : a, ks > rt_f64_ord_key(ua)); }
            else { RT_EW64_PORT_VS((a > sv) ? a : sv, ks > rt_f64_ord_key(ua)); }
        } else {
            if (su == UINT64_C(0)) { RT_EW64_PORT_VS((sv < a) ? sv : a, rt_f64_ord_key(ua) > ks); }
            else { RT_EW64_PORT_VS((a < sv) ? a : sv, rt_f64_ord_key(ua) > ks); }
        }
#undef RT_EW64_PORT_VS
#else
        const int64_t ks = rt_f64_ord_key(su);
        if (is_max) {
            for (; i < n; ++i) {
                uint64_t ua = rt_f64_bits(vp[i]);
                uint64_t sel = ks > rt_f64_ord_key(ua) ? su : ua;
                op_p[i] = rt_f64_from_bits((ua & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000)
                                               ? UINT64_C(0x7ff8000000000000) : sel);
            }
        } else {
            for (; i < n; ++i) {
                uint64_t ua = rt_f64_bits(vp[i]);
                uint64_t sel = rt_f64_ord_key(ua) > ks ? su : ua;
                op_p[i] = rt_f64_from_bits((ua & UINT64_C(0x7fffffffffffffff)) > UINT64_C(0x7ff0000000000000)
                                               ? UINT64_C(0x7ff8000000000000) : sel);
            }
        }
#endif
        return;
#endif
        if (is_max) { for (; i < n; ++i) op_p[i] = rt_max_f64(vp[i], sv); }
        else { for (; i < n; ++i) op_p[i] = rt_min_f64(vp[i], sv); }
        return;
    }
    const double * __restrict__ rap = ap;
    const double * __restrict__ rbp = bp;
    int64_t i = 0;
#if defined(__AVX512F__)
    const __m512i v7fff = _mm512_set1_epi64(INT64_C(0x7fffffffffffffff));
    const __m512i vinf = _mm512_set1_epi64(INT64_C(0x7ff0000000000000));
    const __m512i vqnan = _mm512_set1_epi64(INT64_C(0x7ff8000000000000));
#define RT_EW64_512_VV_SAFE(VA, VB, OUT, PB)                                                  \
    do {                                                                                      \
        __m512i ka = rt_ops_f64_key512((VA), v7fff);                                          \
        __m512i kb = rt_ops_f64_key512((VB), v7fff);                                          \
        __mmask8 nm_ = _mm512_cmpgt_epi64_mask(                                               \
            _mm512_max_epi64(_mm512_and_si512((VA), v7fff), _mm512_and_si512((VB), v7fff)), vinf); \
        __mmask8 pb_ = (PB);                                                                  \
        _mm512_storeu_si512((void *)(OUT),                                                    \
                            _mm512_mask_mov_epi64(_mm512_mask_mov_epi64((VA), pb_, (VB)), nm_, vqnan)); \
    } while (0)
#if defined(__AVX512DQ__)
#define RT_EW64_512_NAN4()                                                                    \
    ((__mmask8)(_mm512_fpclass_pd_mask(_mm512_castsi512_pd(va0), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(vb0), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(va1), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(vb1), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(va2), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(vb2), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(va3), 0x81) |                      \
                _mm512_fpclass_pd_mask(_mm512_castsi512_pd(vb3), 0x81)))
#else
#define RT_EW64_512_NAN4()                                                                    \
    _mm512_cmpgt_epi64_mask(                                                                  \
        _mm512_max_epi64(                                                                     \
            _mm512_max_epi64(_mm512_max_epi64(_mm512_and_si512(va0, v7fff), _mm512_and_si512(vb0, v7fff)), \
                             _mm512_max_epi64(_mm512_and_si512(va1, v7fff), _mm512_and_si512(vb1, v7fff))), \
            _mm512_max_epi64(_mm512_max_epi64(_mm512_and_si512(va2, v7fff), _mm512_and_si512(vb2, v7fff)), \
                             _mm512_max_epi64(_mm512_and_si512(va3, v7fff), _mm512_and_si512(vb3, v7fff)))), \
        vinf)
#endif
#define RT_EW64_512_VV(COMB, PB)                                                              \
    for (; i + 32 <= n; i += 32) {                                                            \
        __m512i va0 = _mm512_loadu_si512((const void *)(rap + i));                            \
        __m512i vb0 = _mm512_loadu_si512((const void *)(rbp + i));                            \
        __m512i va1 = _mm512_loadu_si512((const void *)(rap + i + 8));                        \
        __m512i vb1 = _mm512_loadu_si512((const void *)(rbp + i + 8));                        \
        __m512i va2 = _mm512_loadu_si512((const void *)(rap + i + 16));                       \
        __m512i vb2 = _mm512_loadu_si512((const void *)(rbp + i + 16));                       \
        __m512i va3 = _mm512_loadu_si512((const void *)(rap + i + 24));                       \
        __m512i vb3 = _mm512_loadu_si512((const void *)(rbp + i + 24));                       \
        if (__builtin_expect(RT_EW64_512_NAN4() == 0, 1)) {                                   \
            __m512d ca = _mm512_castsi512_pd(va0), cb = _mm512_castsi512_pd(vb0);             \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_pd(op_p + i, (COMB));             \
            ca = _mm512_castsi512_pd(va1); cb = _mm512_castsi512_pd(vb1);                     \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_pd(op_p + i + 8, (COMB));         \
            ca = _mm512_castsi512_pd(va2); cb = _mm512_castsi512_pd(vb2);                     \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_pd(op_p + i + 16, (COMB));        \
            ca = _mm512_castsi512_pd(va3); cb = _mm512_castsi512_pd(vb3);                     \
            __asm__("" : "+v"(ca), "+v"(cb)); _mm512_storeu_pd(op_p + i + 24, (COMB));        \
        } else {                                                                              \
            RT_EW64_512_VV_SAFE(va0, vb0, op_p + i, PB);                                      \
            RT_EW64_512_VV_SAFE(va1, vb1, op_p + i + 8, PB);                                  \
            RT_EW64_512_VV_SAFE(va2, vb2, op_p + i + 16, PB);                                 \
            RT_EW64_512_VV_SAFE(va3, vb3, op_p + i + 24, PB);                                 \
        }                                                                                     \
    }                                                                                         \
    for (; i + 8 <= n; i += 8) {                                                              \
        __m512i va = _mm512_loadu_si512((const void *)(rap + i));                             \
        __m512i vb = _mm512_loadu_si512((const void *)(rbp + i));                             \
        RT_EW64_512_VV_SAFE(va, vb, op_p + i, PB);                                            \
    }
    if (is_max) {
        RT_EW64_512_VV(_mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(ca, cb)),
                                                            _mm512_castpd_si512(_mm512_max_pd(cb, ca)))),
                       _mm512_cmpgt_epi64_mask(kb, ka))
    } else {
        RT_EW64_512_VV(_mm512_castsi512_pd(_mm512_or_si512(_mm512_castpd_si512(_mm512_min_pd(ca, cb)),
                                                           _mm512_castpd_si512(_mm512_min_pd(cb, ca)))),
                       _mm512_cmpgt_epi64_mask(ka, kb))
    }
#undef RT_EW64_512_VV
#undef RT_EW64_512_NAN4
#undef RT_EW64_512_VV_SAFE
#elif defined(__AVX2__)
    const __m256i v7fff = _mm256_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m256i vbias = _mm256_set1_epi64x(INT64_C(0x000fffffffffffff));
#define RT_EW64_256_VV_SAFE(VA, VB, OUT, COMB)                                                  \
    do {                                                                                        \
        const __m256i vinf_ = _mm256_set1_epi64x(INT64_C(0x7ff0000000000000));                  \
        const __m256d vqnan_ = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7ff8000000000000))); \
        __m256i nm_ = _mm256_or_si256(_mm256_cmpgt_epi64(_mm256_and_si256((VA), v7fff), vinf_), \
                                      _mm256_cmpgt_epi64(_mm256_and_si256((VB), v7fff), vinf_)); \
        __m256d nmp_ = _mm256_castsi256_pd(nm_);                                                \
        __m256d ca = _mm256_andnot_pd(nmp_, _mm256_castsi256_pd(VA));                           \
        __m256d cb = _mm256_andnot_pd(nmp_, _mm256_castsi256_pd(VB));                           \
        _mm256_storeu_pd((OUT), _mm256_or_pd((COMB), _mm256_and_pd(nmp_, vqnan_)));             \
    } while (0)
#define RT_EW64_256_VV(COMB)                                                                    \
    for (; i + 8 <= n; i += 8) {                                                                \
        __m256i va0 = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i));             \
        __m256i vb0 = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i));             \
        __m256i va1 = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i + 4));         \
        __m256i vb1 = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i + 4));         \
        __m256i s0 = _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(va0, v7fff), vbias),     \
                                     _mm256_add_epi64(_mm256_and_si256(vb0, v7fff), vbias));    \
        __m256i s1 = _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(va1, v7fff), vbias),     \
                                     _mm256_add_epi64(_mm256_and_si256(vb1, v7fff), vbias));    \
        if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_or_si256(s0, s1))) == 0, 1)) { \
            __m256d ca = _mm256_castsi256_pd(va0), cb = _mm256_castsi256_pd(vb0);               \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i, (COMB));               \
            ca = _mm256_castsi256_pd(va1); cb = _mm256_castsi256_pd(vb1);                       \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i + 4, (COMB));           \
        } else {                                                                                \
            RT_EW64_256_VV_SAFE(va0, vb0, op_p + i, COMB);                                      \
            RT_EW64_256_VV_SAFE(va1, vb1, op_p + i + 4, COMB);                                  \
        }                                                                                       \
    }                                                                                           \
    for (; i + 4 <= n; i += 4) {                                                                \
        __m256i va = _mm256_loadu_si256((const __m256i *)(const void *)(rap + i));              \
        __m256i vb = _mm256_loadu_si256((const __m256i *)(const void *)(rbp + i));              \
        RT_EW64_256_VV_SAFE(va, vb, op_p + i, COMB);                                            \
    }
    if (is_max) { RT_EW64_256_VV(_mm256_and_pd(_mm256_max_pd(ca, cb), _mm256_max_pd(cb, ca))) }
    else { RT_EW64_256_VV(_mm256_or_pd(_mm256_min_pd(ca, cb), _mm256_min_pd(cb, ca))) }
#undef RT_EW64_256_VV
#undef RT_EW64_256_VV_SAFE
#elif defined(__AVX__)
    const __m256d vhi = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7fffffff00000000)));
    const __m128i v7fe = _mm_set1_epi32(0x7fefffff);
    const __m256d v7fff_256 = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7fffffffffffffff)));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    const __m256d vqnan = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7ff8000000000000)));
#define RT_EW64_AVX1_VV_SAFE(VA, VB, OUT, COMB)                                                       \
    do {                                                                                              \
        __m128i nlo_ = _mm_or_si128(rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(VA))), \
                                    rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(VB))));\
        __m128i nhi_ = _mm_or_si128(rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd((VA), 1))), \
                                    rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd((VB), 1)))); \
        __m256d nmp_ = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(nlo_), nhi_, 1)); \
        __m256d ca = _mm256_andnot_pd(nmp_, (VA));                                                    \
        __m256d cb = _mm256_andnot_pd(nmp_, (VB));                                                    \
        _mm256_storeu_pd((OUT), _mm256_or_pd((COMB), _mm256_and_pd(nmp_, vqnan)));                    \
    } while (0)
#define RT_EW64_AVX1_PADDQ_PAIR(VA, VB, S)                                                            \
    do {                                                                                              \
        __m256d aa_ = _mm256_and_pd((VA), v7fff_256), ab_ = _mm256_and_pd((VB), v7fff_256);           \
        (S) = _mm_or_si128(                                                                           \
            _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(aa_)), vbias),         \
                         _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(aa_, 1)), vbias)),      \
            _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(ab_)), vbias),         \
                         _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(ab_, 1)), vbias)));     \
    } while (0)
#define RT_EW64_AVX1_VV(COMB)                                                                         \
    do {                                                                                              \
        int64_t inf_hits = 0;                                                                         \
        const int64_t inf_lim = 4;                                                                    \
        for (; i + 8 <= n; i += 8) {                                                                  \
            __m256d va0 = _mm256_loadu_pd(rap + i), vb0 = _mm256_loadu_pd(rbp + i);                   \
            __m256d va1 = _mm256_loadu_pd(rap + i + 4), vb1 = _mm256_loadu_pd(rbp + i + 4);           \
            __m256d aa0 = _mm256_and_pd(va0, vhi), ab0 = _mm256_and_pd(vb0, vhi);                     \
            __m256d aa1 = _mm256_and_pd(va1, vhi), ab1 = _mm256_and_pd(vb1, vhi);                     \
            __m128i ml0 = _mm_max_epi32(_mm_castpd_si128(_mm256_castpd256_pd128(aa0)),                \
                                        _mm_castpd_si128(_mm256_castpd256_pd128(ab0)));               \
            __m128i mh0 = _mm_max_epi32(_mm_castpd_si128(_mm256_extractf128_pd(aa0, 1)),              \
                                        _mm_castpd_si128(_mm256_extractf128_pd(ab0, 1)));             \
            __m128i ml1 = _mm_max_epi32(_mm_castpd_si128(_mm256_castpd256_pd128(aa1)),                \
                                        _mm_castpd_si128(_mm256_castpd256_pd128(ab1)));               \
            __m128i mh1 = _mm_max_epi32(_mm_castpd_si128(_mm256_extractf128_pd(aa1, 1)),              \
                                        _mm_castpd_si128(_mm256_extractf128_pd(ab1, 1)));             \
            __m128i mx = _mm_max_epi32(_mm_max_epi32(ml0, mh0), _mm_max_epi32(ml1, mh1));             \
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(mx, v7fe)) == 0, 1)) {             \
                __m256d ca = va0, cb = vb0; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i, (COMB)); \
                ca = va1; cb = vb1; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i + 4, (COMB)); \
            } else {                                                                                  \
                __m128i s0, s1;                                                                       \
                RT_EW64_AVX1_PADDQ_PAIR(va0, vb0, s0);                                                \
                RT_EW64_AVX1_PADDQ_PAIR(va1, vb1, s1);                                                \
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(s0, s1))) == 0, 1)) { \
                    __m256d ca = va0, cb = vb0; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i, (COMB)); \
                    ca = va1; cb = vb1; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i + 4, (COMB)); \
                    if (++inf_hits >= inf_lim) { i += 8; break; }                                     \
                } else {                                                                              \
                    RT_EW64_AVX1_VV_SAFE(va0, vb0, op_p + i, COMB);                                   \
                    RT_EW64_AVX1_VV_SAFE(va1, vb1, op_p + i + 4, COMB);                               \
                }                                                                                     \
            }                                                                                         \
        }                                                                                             \
        for (; i + 8 <= n; i += 8) {                                                                  \
            __m256d va0 = _mm256_loadu_pd(rap + i), vb0 = _mm256_loadu_pd(rbp + i);                   \
            __m128i s0, s1;                                                                           \
            RT_EW64_AVX1_PADDQ_PAIR(va0, vb0, s0);                                                    \
            __m256d va1 = _mm256_loadu_pd(rap + i + 4), vb1 = _mm256_loadu_pd(rbp + i + 4);           \
            RT_EW64_AVX1_PADDQ_PAIR(va1, vb1, s1);                                                    \
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(s0, s1))) == 0, 1)) {  \
                __m256d ca = va0, cb = vb0; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i, (COMB)); \
                ca = va1; cb = vb1; __asm__("" : "+x"(ca), "+x"(cb)); _mm256_storeu_pd(op_p + i + 4, (COMB)); \
            } else {                                                                                  \
                RT_EW64_AVX1_VV_SAFE(va0, vb0, op_p + i, COMB);                                       \
                RT_EW64_AVX1_VV_SAFE(va1, vb1, op_p + i + 4, COMB);                                   \
            }                                                                                         \
        }                                                                                             \
        for (; i + 4 <= n; i += 4) {                                                                  \
            __m256d va = _mm256_loadu_pd(rap + i), vb = _mm256_loadu_pd(rbp + i);                     \
            RT_EW64_AVX1_VV_SAFE(va, vb, op_p + i, COMB);                                             \
        }                                                                                             \
    } while (0)
    if (is_max) { RT_EW64_AVX1_VV(_mm256_and_pd(_mm256_max_pd(ca, cb), _mm256_max_pd(cb, ca))); }
    else { RT_EW64_AVX1_VV(_mm256_or_pd(_mm256_min_pd(ca, cb), _mm256_min_pd(cb, ca))); }
#undef RT_EW64_AVX1_VV
#undef RT_EW64_AVX1_PADDQ_PAIR
#undef RT_EW64_AVX1_VV_SAFE
#elif defined(__SSE2__)
    const __m128i v7fff = _mm_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    const __m128d vqnan = _mm_castsi128_pd(_mm_set1_epi64x(INT64_C(0x7ff8000000000000)));
#define RT_EW64_SSE2_VV_SAFE(VA, VB, OUT, COMB)                                         \
    do {                                                                                \
        __m128d nmp_ = _mm_castsi128_pd(_mm_or_si128(rt_ops_f64_nan_128(VA), rt_ops_f64_nan_128(VB))); \
        __m128d ca = _mm_andnot_pd(nmp_, _mm_castsi128_pd(VA));                         \
        __m128d cb = _mm_andnot_pd(nmp_, _mm_castsi128_pd(VB));                         \
        _mm_storeu_pd((OUT), _mm_or_pd((COMB), _mm_and_pd(nmp_, vqnan)));               \
    } while (0)
#define RT_EW64_SSE2_VV(COMB)                                                           \
    for (; i + 8 <= n; i += 8) {                                                        \
        __m128i va0 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i));        \
        __m128i vb0 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i));        \
        __m128i va1 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i + 2));    \
        __m128i vb1 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i + 2));    \
        __m128i va2 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i + 4));    \
        __m128i vb2 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i + 4));    \
        __m128i va3 = _mm_loadu_si128((const __m128i *)(const void *)(rap + i + 6));    \
        __m128i vb3 = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i + 6));    \
        __m128i s0 = _mm_or_si128(_mm_add_epi64(_mm_and_si128(va0, v7fff), vbias),      \
                                  _mm_add_epi64(_mm_and_si128(vb0, v7fff), vbias));     \
        __m128i s1 = _mm_or_si128(_mm_add_epi64(_mm_and_si128(va1, v7fff), vbias),      \
                                  _mm_add_epi64(_mm_and_si128(vb1, v7fff), vbias));     \
        __m128i s2 = _mm_or_si128(_mm_add_epi64(_mm_and_si128(va2, v7fff), vbias),      \
                                  _mm_add_epi64(_mm_and_si128(vb2, v7fff), vbias));     \
        __m128i s3 = _mm_or_si128(_mm_add_epi64(_mm_and_si128(va3, v7fff), vbias),      \
                                  _mm_add_epi64(_mm_and_si128(vb3, v7fff), vbias));     \
        __m128i any = _mm_or_si128(_mm_or_si128(s0, s1), _mm_or_si128(s2, s3));         \
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(any)) == 0, 1)) {         \
            __m128d ca = _mm_castsi128_pd(va0), cb = _mm_castsi128_pd(vb0);             \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_pd(op_p + i, (COMB));          \
            ca = _mm_castsi128_pd(va1); cb = _mm_castsi128_pd(vb1);                     \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_pd(op_p + i + 2, (COMB));      \
            ca = _mm_castsi128_pd(va2); cb = _mm_castsi128_pd(vb2);                     \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_pd(op_p + i + 4, (COMB));      \
            ca = _mm_castsi128_pd(va3); cb = _mm_castsi128_pd(vb3);                     \
            __asm__("" : "+x"(ca), "+x"(cb)); _mm_storeu_pd(op_p + i + 6, (COMB));      \
        } else {                                                                        \
            RT_EW64_SSE2_VV_SAFE(va0, vb0, op_p + i, COMB);                             \
            RT_EW64_SSE2_VV_SAFE(va1, vb1, op_p + i + 2, COMB);                         \
            RT_EW64_SSE2_VV_SAFE(va2, vb2, op_p + i + 4, COMB);                         \
            RT_EW64_SSE2_VV_SAFE(va3, vb3, op_p + i + 6, COMB);                         \
        }                                                                               \
    }                                                                                   \
    for (; i + 2 <= n; i += 2) {                                                        \
        __m128i va = _mm_loadu_si128((const __m128i *)(const void *)(rap + i));         \
        __m128i vb = _mm_loadu_si128((const __m128i *)(const void *)(rbp + i));         \
        RT_EW64_SSE2_VV_SAFE(va, vb, op_p + i, COMB);                                   \
    }
    if (is_max) { RT_EW64_SSE2_VV(_mm_and_pd(_mm_max_pd(ca, cb), _mm_max_pd(cb, ca))) }
    else { RT_EW64_SSE2_VV(_mm_or_pd(_mm_min_pd(ca, cb), _mm_min_pd(cb, ca))) }
#undef RT_EW64_SSE2_VV
#undef RT_EW64_SSE2_VV_SAFE
#else
#if defined(__GNUC__) || defined(__clang__)
    /* Two-stage adaptive screen: Loop 1 uses 4-wide 32-bit hi32 separating Inf/NaN from both-hi-zero
     * in one pass (zero rescan on clean or zero chunks), breaking cleanly into Loop 2 (exact 64-bit
     * NaN + signed-zero pair screen) on the first +-Inf/NaN chunk so both loops keep zero spills. */
#define RT_EW64_PORT_VV(CMP, BITOP, FIX_DIFF, KEY_CMP)                                              \
    do {                                                                                            \
        for (; i < n; ) {                                                                           \
            int64_t chunk = (n - i > 256) ? 256 : (n - i);                                          \
            uint32_t hi_inf = 0, hi_z = 0;                                                          \
            for (int64_t j = 0; j < chunk; ++j) {                                                   \
                uint32_t ha = rt_f64_hi32(rap + i + j) & 0x7fffffffu;                               \
                uint32_t hb = rt_f64_hi32(rbp + i + j) & 0x7fffffffu;                               \
                hi_inf |= (ha + 0x00100000u) | (hb + 0x00100000u);                                  \
                hi_z |= (ha | hb) - 1u;                                                             \
            }                                                                                       \
            if (__builtin_expect((hi_inf >> 31) != 0, 0)) break;                                    \
            const double * __restrict__ ca = rap + i;                                               \
            const double * __restrict__ cb = rbp + i;                                               \
            double * __restrict__ co = op_p + i;                                                    \
            __asm__("" : "+r"(ca), "+r"(cb));                                                       \
            if (__builtin_expect((hi_z >> 31) == 0, 1)) {                                           \
                for (int64_t j = 0; j < chunk; ++j) {                                               \
                    double a = ca[j], b = cb[j];                                                    \
                    co[j] = (a CMP b) ? a : b;                                                      \
                }                                                                                   \
            } else {                                                                                \
                for (int64_t j = 0; j < chunk; ++j) {                                               \
                    double a = ca[j], b = cb[j];                                                    \
                    double r1 = (a CMP b) ? a : b;                                                  \
                    double r2 = (b CMP a) ? b : a;                                                  \
                    co[j] = rt_f64_from_bits(rt_f64_bits(r1) BITOP rt_f64_bits(r2));                \
                }                                                                                   \
            }                                                                                       \
            i += chunk;                                                                             \
        }                                                                                           \
        for (; i < n; ) {                                                                           \
            int64_t chunk = (n - i > 256) ? 256 : (n - i);                                          \
            uint64_t bad = 0, fix = 0;                                                              \
            for (int64_t j = 0; j < chunk; ++j) {                                                   \
                uint64_t ua, ub;                                                                    \
                memcpy(&ua, rap + i + j, sizeof ua);                                                \
                memcpy(&ub, rbp + i + j, sizeof ub);                                                \
                bad |= ((ua & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff)) |       \
                       ((ub & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff));        \
                uint64_t d = (FIX_DIFF);                                                            \
                fix |= (d - UINT64_C(1)) & ~d;                                                      \
            }                                                                                       \
            if (__builtin_expect((bad >> 63) == 0, 1)) {                                            \
                const double * __restrict__ ca = rap + i;                                           \
                const double * __restrict__ cb = rbp + i;                                           \
                double * __restrict__ co = op_p + i;                                                \
                __asm__("" : "+r"(ca), "+r"(cb));                                                   \
                if (__builtin_expect((fix >> 63) == 0, 1)) {                                        \
                    for (int64_t j = 0; j < chunk; ++j) {                                           \
                        double a = ca[j], b = cb[j];                                                \
                        co[j] = (a CMP b) ? a : b;                                                  \
                    }                                                                               \
                } else {                                                                            \
                    for (int64_t j = 0; j < chunk; ++j) {                                           \
                        double a = ca[j], b = cb[j];                                                \
                        double r1 = (a CMP b) ? a : b;                                              \
                        double r2 = (b CMP a) ? b : a;                                              \
                        co[j] = rt_f64_from_bits(rt_f64_bits(r1) BITOP rt_f64_bits(r2));            \
                    }                                                                               \
                }                                                                                   \
            } else {                                                                                \
                for (int64_t j = 0; j < chunk; ++j) {                                               \
                    uint64_t ua = rt_f64_bits(rap[i + j]), ub = rt_f64_bits(rbp[i + j]);            \
                    uint64_t aa = ua & UINT64_C(0x7fffffffffffffff);                                \
                    uint64_t ab = ub & UINT64_C(0x7fffffffffffffff);                                \
                    uint64_t sel = (KEY_CMP) ? ub : ua;                                             \
                    op_p[i + j] = rt_f64_from_bits(                                                 \
                        (aa > ab ? aa : ab) > UINT64_C(0x7ff0000000000000)                          \
                            ? UINT64_C(0x7ff8000000000000) : sel);                                  \
                }                                                                                   \
            }                                                                                       \
            i += chunk;                                                                             \
        }                                                                                           \
    } while (0)
    if (is_max) {
        RT_EW64_PORT_VV(>, &, (ua | (ub ^ UINT64_C(0x8000000000000000))),
                        rt_f64_ord_key(ub) > rt_f64_ord_key(ua));
    } else {
        RT_EW64_PORT_VV(<, |, ((ua ^ UINT64_C(0x8000000000000000)) | ub),
                        rt_f64_ord_key(ua) > rt_f64_ord_key(ub));
    }
#undef RT_EW64_PORT_VV
#else
    if (is_max) {
        for (; i < n; ++i) {
            uint64_t ua = rt_f64_bits(rap[i]), ub = rt_f64_bits(rbp[i]);
            uint64_t aa = ua & UINT64_C(0x7fffffffffffffff), ab = ub & UINT64_C(0x7fffffffffffffff);
            uint64_t sel = rt_f64_ord_key(ub) > rt_f64_ord_key(ua) ? ub : ua;
            op_p[i] = rt_f64_from_bits((aa > ab ? aa : ab) > UINT64_C(0x7ff0000000000000)
                                           ? UINT64_C(0x7ff8000000000000) : sel);
        }
    } else {
        for (; i < n; ++i) {
            uint64_t ua = rt_f64_bits(rap[i]), ub = rt_f64_bits(rbp[i]);
            uint64_t aa = ua & UINT64_C(0x7fffffffffffffff), ab = ub & UINT64_C(0x7fffffffffffffff);
            uint64_t sel = rt_f64_ord_key(ua) > rt_f64_ord_key(ub) ? ub : ua;
            op_p[i] = rt_f64_from_bits((aa > ab ? aa : ab) > UINT64_C(0x7ff0000000000000)
                                           ? UINT64_C(0x7ff8000000000000) : sel);
        }
    }
#endif
    return;
#endif
    if (is_max) { for (; i < n; ++i) op_p[i] = rt_max_f64(rap[i], rbp[i]); }
    else { for (; i < n; ++i) op_p[i] = rt_min_f64(rap[i], rbp[i]); }
}

static bool rt_op_ew_binary(RtState *st, const char *op, const RtSlot *a, const RtSlot *b,
                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (a && a->is_cuda) || (b && b->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!op || !a || !b || !rt_is_std_dtype(a->dtype))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid binary args");
    if (a->dtype != b->dtype)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "binary dtype mismatch");
    if (!(a->numel == b->numel || (a->numel == 1 && b->numel > 0) || (b->numel == 1 && a->numel > 0)))
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "binary numel mismatch");

    RtBinaryOp bop;
    if (strcmp(op, "add") == 0) bop = BOP_ADD;
    else if (strcmp(op, "sub") == 0) bop = BOP_SUB;
    else if (strcmp(op, "mul") == 0) bop = BOP_MUL;
    else if (strcmp(op, "div") == 0) bop = BOP_DIV;
    else if (strcmp(op, "pow") == 0) bop = BOP_POW;
    else if (strcmp(op, "max") == 0) bop = BOP_MAX;
    else if (strcmp(op, "min") == 0) bop = BOP_MIN;
    else if (strcmp(op, "eq") == 0) bop = BOP_EQ;
    else if (strcmp(op, "ne") == 0) bop = BOP_NE;
    else if (strcmp(op, "lt") == 0) bop = BOP_LT;
    else if (strcmp(op, "le") == 0) bop = BOP_LE;
    else if (strcmp(op, "gt") == 0) bop = BOP_GT;
    else if (strcmp(op, "ge") == 0) bop = BOP_GE;
    else return rt_op_err(errcode, errbuf, errsz, "BAD_OP", "unknown binary op");

    bool is_cmp = (bop >= BOP_EQ);
    RtDtype out_dt = is_cmp ? DT_BOOL : a->dtype;
    int64_t n = a->numel > b->numel ? a->numel : b->numel;
    int64_t sa = (a->numel == 1) ? 0 : 1;
    int64_t sb = (b->numel == 1) ? 0 : 1;

    int slot = rt_alloc_slot_ex(st, out_dt, n, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];

    if (a->dtype == DT_F32) {
        const float *ap = (const float *)a->host_ptr;
        const float *bp = (const float *)b->host_ptr;
        if (is_cmp) {
            rt_ew_cmp_f32(bop, ap, bp, sa, sb, (uint8_t *)out->host_ptr, n);
        } else if (bop == BOP_MAX || bop == BOP_MIN) {
            rt_ew_maxmin_f32(bop == BOP_MAX, ap, bp, sa, sb, (float *)out->host_ptr, n);
        } else if (sa == 1 && sb == 1) {
            const float * __restrict__ rap = ap;
            const float * __restrict__ rbp = bp;
            float * __restrict__ op_p = (float *)out->host_ptr;
            int64_t i = 0;
            switch (bop) {
                case BOP_ADD:
#if defined(__AVX512F__)
                    for (; i + 16 <= n; i += 16)
                        _mm512_storeu_ps(op_p + i, _mm512_add_ps(_mm512_loadu_ps(rap + i), _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] + rbp[i];
                    break;
                case BOP_SUB:
#if defined(__AVX512F__)
                    for (; i + 16 <= n; i += 16)
                        _mm512_storeu_ps(op_p + i, _mm512_sub_ps(_mm512_loadu_ps(rap + i), _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] - rbp[i];
                    break;
                case BOP_MUL:
#if defined(__AVX512F__)
                    for (; i + 16 <= n; i += 16)
                        _mm512_storeu_ps(op_p + i, _mm512_mul_ps(_mm512_loadu_ps(rap + i), _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] * rbp[i];
                    break;
                case BOP_DIV:
#if defined(__AVX512F__)
                    for (; i + 16 <= n; i += 16)
                        _mm512_storeu_ps(op_p + i, _mm512_div_ps(_mm512_loadu_ps(rap + i), _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] / rbp[i];
                    break;
                case BOP_POW:
                    for (; i < n; ++i) op_p[i] = powf(rap[i], rbp[i]);
                    break;
                case BOP_MAX:
                    for (; i < n; ++i) op_p[i] = rt_max_f32(rap[i], rbp[i]);
                    break;
                case BOP_MIN:
                    for (; i < n; ++i) op_p[i] = rt_min_f32(rap[i], rbp[i]);
                    break;
                default: break;
            }
        } else if (sa == 1 && sb == 0) {
            const float * __restrict__ rap = ap;
            float y = bp[0];
            float * __restrict__ op_p = (float *)out->host_ptr;
            int64_t i = 0;
            switch (bop) {
                case BOP_ADD: {
#if defined(__AVX512F__)
                    __m512 vy = _mm512_set1_ps(y);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_add_ps(_mm512_loadu_ps(rap + i), vy));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] + y;
                    break;
                }
                case BOP_SUB: {
#if defined(__AVX512F__)
                    __m512 vy = _mm512_set1_ps(y);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_sub_ps(_mm512_loadu_ps(rap + i), vy));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] - y;
                    break;
                }
                case BOP_MUL: {
#if defined(__AVX512F__)
                    __m512 vy = _mm512_set1_ps(y);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_mul_ps(_mm512_loadu_ps(rap + i), vy));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] * y;
                    break;
                }
                case BOP_DIV: {
#if defined(__AVX512F__)
                    __m512 vy = _mm512_set1_ps(y);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_div_ps(_mm512_loadu_ps(rap + i), vy));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] / y;
                    break;
                }
                case BOP_POW:
                    for (; i < n; ++i) op_p[i] = powf(rap[i], y);
                    break;
                case BOP_MAX:
                    for (; i < n; ++i) op_p[i] = rt_max_f32(rap[i], y);
                    break;
                case BOP_MIN:
                    for (; i < n; ++i) op_p[i] = rt_min_f32(rap[i], y);
                    break;
                default: break;
            }
        } else if (sa == 0 && sb == 1) {
            float x = ap[0];
            const float * __restrict__ rbp = bp;
            float * __restrict__ op_p = (float *)out->host_ptr;
            int64_t i = 0;
            switch (bop) {
                case BOP_ADD: {
#if defined(__AVX512F__)
                    __m512 vx = _mm512_set1_ps(x);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_add_ps(vx, _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = x + rbp[i];
                    break;
                }
                case BOP_SUB: {
#if defined(__AVX512F__)
                    __m512 vx = _mm512_set1_ps(x);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_sub_ps(vx, _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = x - rbp[i];
                    break;
                }
                case BOP_MUL: {
#if defined(__AVX512F__)
                    __m512 vx = _mm512_set1_ps(x);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_mul_ps(vx, _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = x * rbp[i];
                    break;
                }
                case BOP_DIV: {
#if defined(__AVX512F__)
                    __m512 vx = _mm512_set1_ps(x);
                    for (; i + 16 <= n; i += 16) _mm512_storeu_ps(op_p + i, _mm512_div_ps(vx, _mm512_loadu_ps(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = x / rbp[i];
                    break;
                }
                case BOP_POW:
                    for (; i < n; ++i) op_p[i] = powf(x, rbp[i]);
                    break;
                case BOP_MAX:
                    for (; i < n; ++i) op_p[i] = rt_max_f32(x, rbp[i]);
                    break;
                case BOP_MIN:
                    for (; i < n; ++i) op_p[i] = rt_min_f32(x, rbp[i]);
                    break;
                default: break;
            }
        } else if (bop <= BOP_DIV) {
            /* Specialize scalar broadcasting before the loop so each column
             * is independent and the compiler can vectorize it. */
            float * __restrict__ op_p = (float *)out->host_ptr;
            if (sa == 0) {
                float scalar = ap[0];
                switch (bop) {
                    case BOP_ADD: for (int64_t i = 0; i < n; ++i) op_p[i] = scalar + bp[i]; break;
                    case BOP_SUB: for (int64_t i = 0; i < n; ++i) op_p[i] = scalar - bp[i]; break;
                    case BOP_MUL: for (int64_t i = 0; i < n; ++i) op_p[i] = scalar * bp[i]; break;
                    case BOP_DIV: for (int64_t i = 0; i < n; ++i) op_p[i] = scalar / bp[i]; break;
                    default: break;
                }
            } else {
                float scalar = bp[0];
                switch (bop) {
                    case BOP_ADD: for (int64_t i = 0; i < n; ++i) op_p[i] = ap[i] + scalar; break;
                    case BOP_SUB: for (int64_t i = 0; i < n; ++i) op_p[i] = ap[i] - scalar; break;
                    case BOP_MUL: for (int64_t i = 0; i < n; ++i) op_p[i] = ap[i] * scalar; break;
                    case BOP_DIV: for (int64_t i = 0; i < n; ++i) op_p[i] = ap[i] / scalar; break;
                    default: break;
                }
            }
        } else {
            float * __restrict__ op_p = (float *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) {
                float x = ap[0], y = bp[0];
                switch (bop) {
                    case BOP_POW: op_p[i] = powf(x, y); break;
                    case BOP_MAX: op_p[i] = rt_max_f32(x, y); break;
                    case BOP_MIN: op_p[i] = rt_min_f32(x, y); break;
                    default: break;
                }
            }
        }
    } else if (a->dtype == DT_F64) {
        const double *ap = (const double *)a->host_ptr;
        const double *bp = (const double *)b->host_ptr;
        if (is_cmp) {
            rt_ew_cmp_f64(bop, ap, bp, sa, sb, (uint8_t *)out->host_ptr, n);
        } else if (bop == BOP_MAX || bop == BOP_MIN) {
            rt_ew_maxmin_f64(bop == BOP_MAX, ap, bp, sa, sb, (double *)out->host_ptr, n);
        } else if (sa == 1 && sb == 1) {
            const double * __restrict__ rap = ap;
            const double * __restrict__ rbp = bp;
            double * __restrict__ op_p = (double *)out->host_ptr;
            int64_t i = 0;
            switch (bop) {
                case BOP_ADD:
#if defined(__AVX512F__)
                    for (; i + 8 <= n; i += 8)
                        _mm512_storeu_pd(op_p + i, _mm512_add_pd(_mm512_loadu_pd(rap + i), _mm512_loadu_pd(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] + rbp[i];
                    break;
                case BOP_SUB:
#if defined(__AVX512F__)
                    for (; i + 8 <= n; i += 8)
                        _mm512_storeu_pd(op_p + i, _mm512_sub_pd(_mm512_loadu_pd(rap + i), _mm512_loadu_pd(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] - rbp[i];
                    break;
                case BOP_MUL:
#if defined(__AVX512F__)
                    for (; i + 8 <= n; i += 8)
                        _mm512_storeu_pd(op_p + i, _mm512_mul_pd(_mm512_loadu_pd(rap + i), _mm512_loadu_pd(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] * rbp[i];
                    break;
                case BOP_DIV:
#if defined(__AVX512F__)
                    for (; i + 8 <= n; i += 8)
                        _mm512_storeu_pd(op_p + i, _mm512_div_pd(_mm512_loadu_pd(rap + i), _mm512_loadu_pd(rbp + i)));
#endif
                    for (; i < n; ++i) op_p[i] = rap[i] / rbp[i];
                    break;
                case BOP_POW:
                    for (; i < n; ++i) op_p[i] = pow(rap[i], rbp[i]);
                    break;
                case BOP_MAX:
                    for (; i < n; ++i) op_p[i] = rt_max_f64(rap[i], rbp[i]);
                    break;
                case BOP_MIN:
                    for (; i < n; ++i) op_p[i] = rt_min_f64(rap[i], rbp[i]);
                    break;
                default: break;
            }
        } else {
            /* Hoist the opcode and the invariant scalar out of the loop. The
             * two load orders let the compiler broadcast without changing IEEE
             * subtraction/division or the handling of NaNs in min and max. */
            double * __restrict__ dst = (double *)out->host_ptr;
#define RT_F64_SCALAR_BIN(OP) do { \
                if (sa == 0) { \
                    double x = ap[0]; \
                    for (int64_t i = 0; i < n; ++i) { double y = bp[i * sb]; dst[i] = (OP); } \
                } else { \
                    double y = bp[0]; \
                    for (int64_t i = 0; i < n; ++i) { double x = ap[i]; dst[i] = (OP); } \
                } \
            } while (0)
            switch (bop) {
                case BOP_ADD: RT_F64_SCALAR_BIN(x + y); break;
                case BOP_SUB: RT_F64_SCALAR_BIN(x - y); break;
                case BOP_MUL: RT_F64_SCALAR_BIN(x * y); break;
                case BOP_DIV: RT_F64_SCALAR_BIN(x / y); break;
                case BOP_POW: RT_F64_SCALAR_BIN(pow(x, y)); break;
                case BOP_MAX: RT_F64_SCALAR_BIN(rt_max_f64(x, y)); break;
                case BOP_MIN: RT_F64_SCALAR_BIN(rt_min_f64(x, y)); break;
                default: break;
            }
#undef RT_F64_SCALAR_BIN
        }
    } else if (a->dtype == DT_F16 || a->dtype == DT_BF16) {
        const uint16_t *ap = (const uint16_t *)a->host_ptr;
        const uint16_t *bp = (const uint16_t *)b->host_ptr;
        bool is_f16 = (a->dtype == DT_F16);
        if (is_cmp) {
            uint8_t *op_p = (uint8_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) {
                float x = is_f16 ? rt_f16_to_f32(ap[i * sa]) : rt_bf16_to_f32(ap[i * sa]);
                float y = is_f16 ? rt_f16_to_f32(bp[i * sb]) : rt_bf16_to_f32(bp[i * sb]);
                op_p[i] = (uint8_t)(rt_cmp_f32(bop, x, y) ? 1 : 0);
            }
        } else {
            uint16_t *op_p = (uint16_t *)out->host_ptr;
            for (int64_t i = 0; i < n; ++i) {
                float x = is_f16 ? rt_f16_to_f32(ap[i * sa]) : rt_bf16_to_f32(ap[i * sa]);
                float y = is_f16 ? rt_f16_to_f32(bp[i * sb]) : rt_bf16_to_f32(bp[i * sb]);
                float r = 0.0f;
                switch (bop) {
                    case BOP_ADD: r = x + y; break;
                    case BOP_SUB: r = x - y; break;
                    case BOP_MUL: r = x * y; break;
                    case BOP_DIV: r = x / y; break;
                    case BOP_POW: r = powf(x, y); break;
                    case BOP_MAX: r = rt_max_f32(x, y); break;
                    case BOP_MIN: r = rt_min_f32(x, y); break;
                    default: break;
                }
                op_p[i] = is_f16 ? rt_f32_to_f16(r) : rt_f32_to_bf16(r);
            }
        }
    } else if (a->dtype == DT_U32 || a->dtype == DT_U64 || a->dtype == DT_BOOL || a->dtype == DT_U8) {
        for (int64_t i = 0; i < n; ++i) {
            uint64_t x = rt_get_u64(a, i * sa), y = rt_get_u64(b, i * sb);
            if (is_cmp) {
                bool r = (bop == BOP_EQ) ? (x == y) : (bop == BOP_NE) ? (x != y) :
                         (bop == BOP_LT) ? (x < y)  : (bop == BOP_LE) ? (x <= y) :
                         (bop == BOP_GT) ? (x > y)  : (x >= y);
                ((uint8_t *)out->host_ptr)[i] = (uint8_t)(r ? 1 : 0);
            } else {
                uint64_t r = 0;
                if (bop == BOP_DIV && y == 0) {
                    rt_free_slot_idx(st, slot); *out_h = 0;
                    return rt_op_err(errcode, errbuf, errsz, "DIV_ZERO", "integer division by zero");
                }
                switch (bop) {
                    case BOP_ADD: r = x + y; break;
                    case BOP_SUB: r = x - y; break;
                    case BOP_MUL: r = x * y; break;
                    case BOP_DIV: r = x / y; break;
                    case BOP_POW: r = rt_f64_to_u64(pow((double)x, (double)y)); break;
                    case BOP_MAX: r = x > y ? x : y; break;
                    case BOP_MIN: r = x < y ? x : y; break;
                    default: break;
                }
                rt_set_u64(out, i, r);
            }
        }
    } else { /* DT_I32, DT_I64 */
        for (int64_t i = 0; i < n; ++i) {
            int64_t x = rt_get_i64(a, i * sa), y = rt_get_i64(b, i * sb);
            if (is_cmp) {
                bool r = (bop == BOP_EQ) ? (x == y) : (bop == BOP_NE) ? (x != y) :
                         (bop == BOP_LT) ? (x < y)  : (bop == BOP_LE) ? (x <= y) :
                         (bop == BOP_GT) ? (x > y)  : (x >= y);
                ((uint8_t *)out->host_ptr)[i] = (uint8_t)(r ? 1 : 0);
            } else {
                int64_t r = 0;
                if (bop == BOP_DIV && y == 0) {
                    rt_free_slot_idx(st, slot); *out_h = 0;
                    return rt_op_err(errcode, errbuf, errsz, "DIV_ZERO", "integer division by zero");
                }
                switch (bop) {
                    case BOP_ADD: r = (int64_t)((uint64_t)x + (uint64_t)y); break;
                    case BOP_SUB: r = (int64_t)((uint64_t)x - (uint64_t)y); break;
                    case BOP_MUL: r = (int64_t)((uint64_t)x * (uint64_t)y); break;
                    case BOP_DIV: r = (x == INT64_MIN && y == -1) ? INT64_MIN : (x / y); break;
                    case BOP_POW: r = rt_f64_to_i64(pow((double)x, (double)y)); break;
                    case BOP_MAX: r = x > y ? x : y; break;
                    case BOP_MIN: r = x < y ? x : y; break;
                    default: break;
                }
                rt_set_i64(out, i, r);
            }
        }
    }
    return true;
}

/* 5. Elementwise ternary where */
static bool rt_op_ew_ternary_where(RtState *st, const RtSlot *cond, const RtSlot *a, const RtSlot *b,
                                   uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (cond && cond->is_cuda) || (a && a->is_cuda) || (b && b->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!cond || !a || !b || !rt_is_std_dtype(cond->dtype) || !rt_is_std_dtype(a->dtype))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid where args");
    if (a->dtype != b->dtype)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "where dtype mismatch");
    int64_t n = cond->numel;
    if (a->numel > n) n = a->numel;
    if (b->numel > n) n = b->numel;
    bool ok = (cond->numel == n || (cond->numel == 1 && n > 0)) &&
              (a->numel == n || (a->numel == 1 && n > 0)) &&
              (b->numel == n || (b->numel == 1 && n > 0));
    if (!ok) return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "where broadcast mismatch");

    int slot = rt_alloc_slot_ex(st, a->dtype, n, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];

    int64_t sc = (cond->numel == 1) ? 0 : 1;
    int64_t sa = (a->numel == 1) ? 0 : 1;
    int64_t sb = (b->numel == 1) ? 0 : 1;
    if (cond->dtype == DT_BOOL && a->dtype == DT_F32) {
        const uint8_t *cp = (const uint8_t *)cond->host_ptr;
        const float *ap = (const float *)a->host_ptr;
        const float *bp = (const float *)b->host_ptr;
        float *op_p = (float *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__)
        if (sc == 1 && n >= 16) {
            const __m512 va_bcast = (sa == 0) ? _mm512_set1_ps(ap[0]) : _mm512_setzero_ps();
            const __m512 vb_bcast = (sb == 0) ? _mm512_set1_ps(bp[0]) : _mm512_setzero_ps();
            const __m512i vzero = _mm512_setzero_si512();
            for (; i + 16 <= n; i += 16) {
                __m128i c16 = _mm_loadu_si128((const __m128i *)(const void *)(cp + i));
                __mmask16 m = _mm512_cmpneq_epi32_mask(_mm512_cvtepu8_epi32(c16), vzero);
                __m512 va = (sa == 1) ? _mm512_loadu_ps(ap + i) : va_bcast;
                __m512 vb = (sb == 1) ? _mm512_loadu_ps(bp + i) : vb_bcast;
                _mm512_storeu_ps(op_p + i, _mm512_mask_blend_ps(m, vb, va));
            }
        }
#endif
        for (; i < n; ++i) {
            op_p[i] = cp[i * sc] ? ap[i * sa] : bp[i * sb];
        }
        return true;
    }
    size_t esz = rt_dtype_size(a->dtype);
    const uint8_t *ap = (const uint8_t *)a->host_ptr;
    const uint8_t *bp = (const uint8_t *)b->host_ptr;
    uint8_t *op_p = (uint8_t *)out->host_ptr;
    bool cond_is_float = (cond->dtype == DT_F32 || cond->dtype == DT_F64 ||
                          cond->dtype == DT_F16 || cond->dtype == DT_BF16);

    for (int64_t i = 0; i < n; ++i) {
        bool c = cond_is_float ? (rt_get_f64(cond, i * sc) != 0.0) : (rt_get_u64(cond, i * sc) != 0);
        const uint8_t *src = c ? (ap + (size_t)(i * sa) * esz) : (bp + (size_t)(i * sb) * esz);
        memcpy(op_p + (size_t)i * esz, src, esz);
    }
    return true;
}

/* 6. Cast */
static bool rt_op_cast(RtState *st, RtDtype dst_dt, const RtSlot *in, uint64_t *out_h,
                       char *errcode, char *errbuf, size_t errsz) {
    /* CR9-W1: a resident 16-bit CAST (PLAN_RUN's POP_CAST lands here) runs the CUDA cast kernels, the same
     * path as the eager CAST verb, so plans and CUDA Graph replays match the CPU bit for bit. */
    if (st->is_cuda && in && in->is_cuda &&
        (dst_dt == DT_BF16 || dst_dt == DT_F16 || in->dtype == DT_BF16 || in->dtype == DT_F16))
        return rt_cuda_half_cast(st, dst_dt, in, out_h, errcode, errbuf, errsz);
    if (st->is_cuda || (in && in->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!in || !rt_is_std_dtype(in->dtype) || !rt_is_std_dtype(dst_dt))
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "invalid cast dtype");
    int slot = rt_alloc_slot_ex(st, dst_dt, in->numel, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    int64_t n = in->numel;
    if (in->dtype == dst_dt) {
        if (out->nbytes > 0) memcpy(out->host_ptr, in->host_ptr, out->nbytes);
    } else if (in->dtype == DT_F32 && dst_dt == DT_F64) {
        const float *ip = (const float *)in->host_ptr;
        double *op_p = (double *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__)
        for (; i + 8 <= n; i += 8)
            _mm512_storeu_pd(op_p + i, _mm512_cvtps_pd(_mm256_loadu_ps(ip + i)));
#endif
        for (; i < n; ++i) op_p[i] = (double)ip[i];
    } else if (in->dtype == DT_F64 && dst_dt == DT_F32) {
        const double *ip = (const double *)in->host_ptr;
        float *op_p = (float *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__)
        for (; i + 8 <= n; i += 8)
            _mm256_storeu_ps(op_p + i, _mm512_cvtpd_ps(_mm512_loadu_pd(ip + i)));
#endif
        for (; i < n; ++i) op_p[i] = (float)ip[i];
    } else if (in->dtype == DT_F16 && dst_dt == DT_F32) {
        const uint16_t *ip = (const uint16_t *)in->host_ptr;
        float *op_p = (float *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__) && defined(__F16C__)
        for (; i + 16 <= n; i += 16)
            _mm512_storeu_ps(op_p + i, _mm512_cvtph_ps(_mm256_loadu_si256((const __m256i *)(const void *)(ip + i))));
#elif defined(__AVX2__) && defined(__F16C__)
        for (; i + 8 <= n; i += 8)
            _mm256_storeu_ps(op_p + i, _mm256_cvtph_ps(_mm_loadu_si128((const __m128i *)(const void *)(ip + i))));
#endif
        for (; i < n; ++i) op_p[i] = rt_f16_to_f32(ip[i]);
    } else if (in->dtype == DT_F32 && dst_dt == DT_F16) {
        const float *ip = (const float *)in->host_ptr;
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__) && defined(__F16C__)
        for (; i + 16 <= n; i += 16)
            _mm256_storeu_si256((__m256i *)(void *)(op_p + i),
                                _mm512_cvtps_ph(_mm512_loadu_ps(ip + i), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC));
#elif defined(__AVX2__) && defined(__F16C__)
        for (; i + 8 <= n; i += 8)
            _mm_storeu_si128((__m128i *)(void *)(op_p + i),
                             _mm256_cvtps_ph(_mm256_loadu_ps(ip + i), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC));
#endif
        for (; i < n; ++i) op_p[i] = rt_f32_to_f16(ip[i]);
    } else if (in->dtype == DT_BF16 && dst_dt == DT_F32) {
        const uint16_t *ip = (const uint16_t *)in->host_ptr;
        float *op_p = (float *)out->host_ptr;
        int64_t i = 0;
#if defined(__AVX512F__)
        for (; i + 16 <= n; i += 16) {
            __m512i u32 = _mm512_slli_epi32(_mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(ip + i))), 16);
            _mm512_storeu_ps(op_p + i, _mm512_castsi512_ps(u32));
        }
#endif
        for (; i < n; ++i) op_p[i] = rt_bf16_to_f32(ip[i]);
    } else if (in->dtype == DT_F32 && dst_dt == DT_BF16) {
        const float *ip = (const float *)in->host_ptr;
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        for (int64_t i = 0; i < n; ++i) op_p[i] = rt_f32_to_bf16(ip[i]);
    } else if (in->dtype == DT_F16 && dst_dt == DT_BF16) {
        const uint16_t *ip = (const uint16_t *)in->host_ptr;
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        for (int64_t i = 0; i < n; ++i) op_p[i] = rt_f32_to_bf16(rt_f16_to_f32(ip[i]));
    } else if (in->dtype == DT_BF16 && dst_dt == DT_F16) {
        const uint16_t *ip = (const uint16_t *)in->host_ptr;
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        for (int64_t i = 0; i < n; ++i) op_p[i] = rt_f32_to_f16(rt_bf16_to_f32(ip[i]));
    } else if (rt_is_int_dtype(in->dtype) && rt_is_int_dtype(dst_dt)) {
        /* Integer-to-integer casts wrap modulo 2^w for every source width (bool
         * targets test != 0), matching C conversions and ml-eval-pure. */
        bool src_bool = in->dtype == DT_BOOL;
        for (int64_t i = 0; i < n; ++i) {
            uint64_t v = rt_get_u64(in, i);
            rt_set_u64(out, i, src_bool ? (uint64_t)(v != 0) : v);
        }
    } else if (in->dtype == DT_U64) {
        for (int64_t i = 0; i < n; ++i) rt_set_u64(out, i, rt_get_u64(in, i));
    } else if (in->dtype == DT_I64) {
        for (int64_t i = 0; i < n; ++i) rt_set_i64(out, i, rt_get_i64(in, i));
    } else {
        /* Float-to-integer casts truncate toward zero and saturate (NaN -> 0); the
         * remaining integer-to-float casts are exact in f64 and round once. */
        for (int64_t i = 0; i < n; ++i) rt_set_f64(out, i, rt_get_f64(in, i));
    }
    return true;
}

/* 7. Copy strided */
#if defined(__AVX2__)
static inline void rt_store_transpose8_f32(float *dst, int64_t ld, const __m256 r[8]);
#endif
static inline void rt_fill_row_u32(uint32_t * __restrict__ dst, int64_t n, uint32_t v) {
    int64_t i = 0;
#if defined(__AVX512F__)
    __m512i vv = _mm512_set1_epi32((int)v);
    for (; i + 16 <= n; i += 16) _mm512_storeu_si512((void *)(dst + i), vv);
#elif defined(__AVX2__)
    __m256i vv = _mm256_set1_epi32((int)v);
    for (; i + 8 <= n; i += 8) _mm256_storeu_si256((__m256i *)(void *)(dst + i), vv);
#endif
    for (; i < n; ++i) dst[i] = v;
}

static inline void rt_fill_row_u64(uint64_t * __restrict__ dst, int64_t n, uint64_t v) {
    int64_t i = 0;
#if defined(__AVX512F__)
    __m512i vv = _mm512_set1_epi64((long long)v);
    for (; i + 8 <= n; i += 8) _mm512_storeu_si512((void *)(dst + i), vv);
#endif
    for (; i < n; ++i) dst[i] = v;
}

static inline void rt_copy_strided_advance(int d_start, int64_t *coord,
                                           const int64_t *shape,
                                           const int64_t *in_strides,
                                           const int64_t *out_strides,
                                           int64_t *si, int64_t *di) {
    for (int d = d_start; d >= 0; --d) {
        if (coord[d] + 1 < shape[d]) {
            coord[d]++;
            *si += in_strides[d];
            *di += out_strides[d];
            return;
        }
        if (coord[d] > 0) {
            *si -= coord[d] * in_strides[d];
            *di -= coord[d] * out_strides[d];
            coord[d] = 0;
        }
    }
}

static bool rt_op_copy_strided(RtState *st, const RtSlot *in, int rank, int64_t in_off,
                               const int64_t *shape, const int64_t *in_strides,
                               int64_t out_numel, int64_t out_off, const int64_t *out_strides,
                               uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (in && in->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!in || rank < 1 || rank > 8 || !shape || !in_strides || !out_strides || out_numel < 0)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid copy_strided args");
    /* O(rank) leaf planner: pb = {in_off, in_numel, out_off, out_numel | normalized in strides[8], out strides[8] (an
     * extent-1 dim never advances, so its stride becomes 0 and the odometer carry cannot overflow), total, in_contig,
     * out_contig, full_overwrite}, after an exact min/max bounds proof that removes every per-element check. */
    int64_t pb[24];
    pb[0] = in_off; pb[1] = in->numel; pb[2] = out_off; pb[3] = out_numel;
    int64_t prc = mlops_copy_strided_plan(rank, shape, rank * 8, in_strides, rank * 8, out_strides, rank * 8, pb, (int64_t)sizeof pb);
    if (prc != 1) {
        static const char *const msg[5] = {"negative shape dim", "shape overflow", "copy_strided shape exceeds out_numel",
                                           "copy_strided index overflow", "copy_strided index out of bounds"};
        return rt_op_err(errcode, errbuf, errsz, (prc == -4 || prc == -5) ? "OOB" : "BAD_ARG",
                         (prc <= -1 && prc >= -5) ? msg[-prc - 1] : "invalid copy_strided args");
    }
    in_strides = pb + 4;
    out_strides = pb + 12;
    int64_t total = pb[20];
    if (total == 0) {
        int slot = rt_alloc_slot(st, in->dtype, out_numel, out_h, errbuf, errsz);
        if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
        return true;
    }
    bool in_contig = pb[21] != 0, out_contig = pb[22] != 0, full_overwrite = pb[23] != 0;
    int slot = rt_alloc_slot_ex(st, in->dtype, out_numel, !full_overwrite, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];

    size_t esz = rt_dtype_size(in->dtype);
    const uint8_t *ip = (const uint8_t *)in->host_ptr;
    uint8_t *op_p = (uint8_t *)out->host_ptr;

    /* Fast path 1: fully contiguous bulk copy */
    if (in_contig && out_contig) {
        memcpy(op_p + (size_t)out_off * esz, ip + (size_t)in_off * esz, (size_t)total * esz);
        return true;
    }

    /* A trailing singleton has normalized stride zero but never advances.
     * Drop it so the actual innermost row can still take a vector/copy path. */
    while (rank > 1 && shape[rank - 1] == 1) --rank;
    int64_t inner_len = shape[rank - 1];
    int64_t outer_total = total / inner_len;
    int64_t in_s_last = in_strides[rank - 1];
    int64_t out_s_last = out_strides[rank - 1];

    /* Fast path 2: inner contiguous row memcpy */
    if (in_s_last == 1 && out_s_last == 1) {
        size_t row_bytes = (size_t)inner_len * esz;
        if (rank == 2) {
            int64_t s0 = in_strides[0], d0 = out_strides[0];
            for (int64_t r = 0; r < outer_total; ++r) {
                memcpy(op_p + (size_t)(out_off + r * d0) * esz,
                       ip + (size_t)(in_off + r * s0) * esz, row_bytes);
            }
            return true;
        }
        if (rank == 3) {
            int64_t n0 = shape[0], n1 = shape[1];
            int64_t s0 = in_strides[0], s1 = in_strides[1];
            int64_t d0 = out_strides[0], d1 = out_strides[1];
            for (int64_t r0 = 0; r0 < n0; ++r0) {
                int64_t sb = in_off + r0 * s0;
                int64_t db = out_off + r0 * d0;
                for (int64_t r1 = 0; r1 < n1; ++r1) {
                    memcpy(op_p + (size_t)(db + r1 * d1) * esz,
                           ip + (size_t)(sb + r1 * s1) * esz, row_bytes);
                }
            }
            return true;
        }
        int64_t coord[8] = {0};
        int64_t si = in_off, di = out_off;
        for (int64_t step = 0; step < outer_total; ++step) {
            memcpy(op_p + (size_t)di * esz, ip + (size_t)si * esz, row_bytes);
            rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
        }
        return true;
    }

    /* Fast path 3: inner broadcast (in_s_last == 0, out_s_last == 1) */
    if (in_s_last == 0 && out_s_last == 1) {
        int64_t coord[8] = {0};
        int64_t si = in_off, di = out_off;
        for (int64_t step = 0; step < outer_total; ++step) {
            if (esz == 4) {
                uint32_t v = ((const uint32_t *)ip)[si];
                rt_fill_row_u32(((uint32_t *)op_p) + di, inner_len, v);
            } else if (esz == 8) {
                uint64_t v = ((const uint64_t *)ip)[si];
                rt_fill_row_u64(((uint64_t *)op_p) + di, inner_len, v);
            } else if (esz == 2) {
                uint16_t v = ((const uint16_t *)ip)[si];
                uint16_t *dst = ((uint16_t *)op_p) + di;
                for (int64_t j = 0; j < inner_len; ++j) dst[j] = v;
            } else {
                memset(op_p + (size_t)di, ip[si], (size_t)inner_len);
            }
            rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
        }
        return true;
    }

    /* Fast path 4: 2D / batched-2D 32-bit cache-tiled transpose (requires non-overlapping output rows) */
    if (esz == 4 && rank >= 2 && out_s_last == 1 && in_strides[rank - 2] == 1 && in_s_last > 1 &&
        shape[rank - 2] >= 2 &&
        (out_strides[rank - 2] >= inner_len || out_strides[rank - 2] <= -inner_len)) {
        int64_t rows = shape[rank - 2];
        int64_t cols = inner_len;
        int64_t out_row_s = out_strides[rank - 2];
        int64_t batch_total = outer_total / rows;
        const uint32_t *uip = (const uint32_t *)ip;
        uint32_t *uop = (uint32_t *)op_p;
        int64_t coord[8] = {0};
        int64_t b_si = in_off, b_di = out_off;
        for (int64_t b = 0; b < batch_total; ++b) {
            const uint32_t *src_b = uip + b_si;
            uint32_t *dst_b = uop + b_di;
            for (int64_t r0 = 0; r0 < rows; r0 += 8) {
                int64_t r1 = (r0 + 8 < rows) ? (r0 + 8) : rows;
                for (int64_t c0 = 0; c0 < cols; c0 += 8) {
                    int64_t c1 = (c0 + 8 < cols) ? (c0 + 8) : cols;
#if defined(__AVX2__)
                    if (in->dtype == DT_F32 && r1 - r0 == 8 && c1 - c0 == 8) {
                        const float *src = (const float *)in->host_ptr + b_si;
                        float *dst = (float *)out->host_ptr + b_di;
                        __m256 src_cols[8];
                        for (int i = 0; i < 8; ++i)
                            src_cols[i] = _mm256_loadu_ps(src + (c0 + i) * in_s_last + r0);
                        rt_store_transpose8_f32(dst + r0 * out_row_s + c0, out_row_s, src_cols);
                        continue;
                    }
#endif
                    for (int64_t r = r0; r < r1; ++r) {
                        uint32_t *dr = dst_b + r * out_row_s;
                        const uint32_t *sr = src_b + r;
                        for (int64_t c = c0; c < c1; ++c) {
                            dr[c] = sr[c * in_s_last];
                        }
                    }
                }
            }
            rt_copy_strided_advance(rank - 3, coord, shape, in_strides, out_strides, &b_si, &b_di);
        }
        return true;
    }

    /* Fast path 5: contiguous output inner dim with arbitrary strided input */
    if (out_s_last == 1) {
        int64_t coord[8] = {0};
        int64_t si = in_off, di = out_off;
        if (esz == 4) {
            const uint32_t *uip = (const uint32_t *)ip;
            uint32_t *uop = (uint32_t *)op_p;
            for (int64_t step = 0; step < outer_total; ++step) {
                uint32_t * __restrict__ dst = uop + di;
                const uint32_t *src = uip + si;
                for (int64_t j = 0; j < inner_len; ++j) dst[j] = src[j * in_s_last];
                rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
            }
            return true;
        }
        if (esz == 8) {
            const uint64_t *uip = (const uint64_t *)ip;
            uint64_t *uop = (uint64_t *)op_p;
            for (int64_t step = 0; step < outer_total; ++step) {
                uint64_t * __restrict__ dst = uop + di;
                const uint64_t *src = uip + si;
                for (int64_t j = 0; j < inner_len; ++j) dst[j] = src[j * in_s_last];
                rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
            }
            return true;
        }
        if (esz == 2) {
            const uint16_t *uip = (const uint16_t *)ip;
            uint16_t *uop = (uint16_t *)op_p;
            for (int64_t step = 0; step < outer_total; ++step) {
                uint16_t * __restrict__ dst = uop + di;
                const uint16_t *src = uip + si;
                for (int64_t j = 0; j < inner_len; ++j) dst[j] = src[j * in_s_last];
                rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
            }
            return true;
        }
        for (int64_t step = 0; step < outer_total; ++step) {
            uint8_t * __restrict__ dst = op_p + di;
            const uint8_t *src = ip + si;
            for (int64_t j = 0; j < inner_len; ++j) dst[j] = src[j * in_s_last];
            rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
        }
        return true;
    }

    /* Fast path 6: general arbitrary input & output strides (bounds already proven) */
    int64_t coord[8] = {0};
    int64_t si = in_off, di = out_off;
    for (int64_t step = 0; step < outer_total; ++step) {
        if (esz == 4) {
            const uint32_t *src = ((const uint32_t *)ip) + si;
            uint32_t *dst = ((uint32_t *)op_p) + di;
            for (int64_t j = 0; j < inner_len; ++j) dst[j * out_s_last] = src[j * in_s_last];
        } else if (esz == 8) {
            const uint64_t *src = ((const uint64_t *)ip) + si;
            uint64_t *dst = ((uint64_t *)op_p) + di;
            for (int64_t j = 0; j < inner_len; ++j) dst[j * out_s_last] = src[j * in_s_last];
        } else if (esz == 2) {
            const uint16_t *src = ((const uint16_t *)ip) + si;
            uint16_t *dst = ((uint16_t *)op_p) + di;
            for (int64_t j = 0; j < inner_len; ++j) dst[j * out_s_last] = src[j * in_s_last];
        } else {
            const uint8_t *src = ip + si;
            uint8_t *dst = op_p + di;
            for (int64_t j = 0; j < inner_len; ++j) dst[j * out_s_last] = src[j * in_s_last];
        }
        rt_copy_strided_advance(rank - 2, coord, shape, in_strides, out_strides, &si, &di);
    }
    return true;
}

/* Append two packed axis slices per outer row without padded temporaries.
 * Copy bytes, not floating values, so signed zeros and NaN payloads survive. */
static bool rt_op_concat2(RtState *st, const RtSlot *a, const RtSlot *b,
                          int64_t rows, int64_t a_cols, int64_t b_cols,
                          uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (!a || !b || a->dtype != b->dtype || rows < 0 || a_cols < 0 || b_cols < 0)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid concat2 args");
    if (st->is_cuda || a->is_cuda || b->is_cuda)
        return rt_op_err(errcode, errbuf, errsz, "ERR_NO_CUDA", "CONCAT2 is CPU-only");
    int64_t an, bn, total;
    if (__builtin_mul_overflow(rows, a_cols, &an) ||
        __builtin_mul_overflow(rows, b_cols, &bn) ||
        __builtin_add_overflow(an, bn, &total) || an != a->numel || bn != b->numel)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "concat2 numel mismatch");

    int slot = rt_alloc_slot_ex(st, a->dtype, total, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    if (total == 0) return true;
    uint8_t *dst = st->slots[slot].host_ptr;
    const uint8_t *src_a = a->host_ptr, *src_b = b->host_ptr;
    if (an == 0 || bn == 0) {
        const RtSlot *src = an != 0 ? a : b;
        memcpy(dst, src->host_ptr, src->nbytes);
    } else {
        size_t esz = rt_dtype_size(a->dtype);
        size_t ab = (size_t)a_cols * esz, bb = (size_t)b_cols * esz;
        for (int64_t i = 0; i < rows; ++i) {
            memcpy(dst, src_a, ab);
            memcpy(dst + ab, src_b, bb);
            dst += ab + bb;
            src_a += ab;
            src_b += bb;
        }
    }
    return true;
}

/* 8 & 9. GEMM and BMM */
/* Transposes dst[c * rows + r] = src[r * ld + c], reading each source row
 * contiguously so the strided side is the small cache-resident pack buffer. */
static inline void rt_pack_transpose_f64(const double * __restrict__ src, int64_t ld,
                                         double * __restrict__ dst, int64_t rows, int64_t cols) {
    for (int64_t r = 0; r < rows; ++r) {
        const double *srow = src + r * ld;
        for (int64_t c = 0; c < cols; ++c) dst[c * rows + r] = srow[c];
    }
}

#if defined(__AVX2__)
/* Transpose one full 8-by-8 panel from contiguous input rows. This is a
 * bitwise shuffle, independent of the accumulator's floating-point rules. */
static inline void rt_store_transpose8_f32(float *dst, int64_t ld, const __m256 r[8]) {
    __m256 a0 = _mm256_unpacklo_ps(r[0], r[1]);
    __m256 a1 = _mm256_unpackhi_ps(r[0], r[1]);
    __m256 a2 = _mm256_unpacklo_ps(r[2], r[3]);
    __m256 a3 = _mm256_unpackhi_ps(r[2], r[3]);
    __m256 a4 = _mm256_unpacklo_ps(r[4], r[5]);
    __m256 a5 = _mm256_unpackhi_ps(r[4], r[5]);
    __m256 a6 = _mm256_unpacklo_ps(r[6], r[7]);
    __m256 a7 = _mm256_unpackhi_ps(r[6], r[7]);
    __m256 b0 = _mm256_shuffle_ps(a0, a2, 0x44);
    __m256 b1 = _mm256_shuffle_ps(a0, a2, 0xee);
    __m256 b2 = _mm256_shuffle_ps(a1, a3, 0x44);
    __m256 b3 = _mm256_shuffle_ps(a1, a3, 0xee);
    __m256 b4 = _mm256_shuffle_ps(a4, a6, 0x44);
    __m256 b5 = _mm256_shuffle_ps(a4, a6, 0xee);
    __m256 b6 = _mm256_shuffle_ps(a5, a7, 0x44);
    __m256 b7 = _mm256_shuffle_ps(a5, a7, 0xee);
    _mm256_storeu_ps(dst + 0 * ld, _mm256_permute2f128_ps(b0, b4, 0x20));
    _mm256_storeu_ps(dst + 1 * ld, _mm256_permute2f128_ps(b1, b5, 0x20));
    _mm256_storeu_ps(dst + 2 * ld, _mm256_permute2f128_ps(b2, b6, 0x20));
    _mm256_storeu_ps(dst + 3 * ld, _mm256_permute2f128_ps(b3, b7, 0x20));
    _mm256_storeu_ps(dst + 4 * ld, _mm256_permute2f128_ps(b0, b4, 0x31));
    _mm256_storeu_ps(dst + 5 * ld, _mm256_permute2f128_ps(b1, b5, 0x31));
    _mm256_storeu_ps(dst + 6 * ld, _mm256_permute2f128_ps(b2, b6, 0x31));
    _mm256_storeu_ps(dst + 7 * ld, _mm256_permute2f128_ps(b3, b7, 0x31));
}

/* Pack strided input as contiguous transposed rows, without touching tile tails. */
static inline void rt_pack_transpose_f32(const float * __restrict__ src, int64_t ld,
                                         float * __restrict__ dst, int64_t rows, int64_t cols) {
    /* Explicit block bounds let the compiler see that the remainder loops are empty
     * for multiple-of-8 extents (else GCC -O3 warns about out-of-bounds iterations). */
    const int64_t rows8 = rows & ~(int64_t)7;
    const int64_t cols8 = cols & ~(int64_t)7;
    for (int64_t r = 0; r < rows8; r += 8) {
        for (int64_t c = 0; c < cols8; c += 8) {
            __m256 v[8];
            for (int i = 0; i < 8; ++i) v[i] = _mm256_loadu_ps(src + (r + i) * ld + c);
            rt_store_transpose8_f32(dst + c * rows + r, rows, v);
        }
        for (int64_t c = cols8; c < cols; ++c)
            for (int i = 0; i < 8; ++i) dst[c * rows + r + i] = src[(r + i) * ld + c];
    }
    for (int64_t r = rows8; r < rows; ++r)
        for (int64_t c = 0; c < cols; ++c) dst[c * rows + r] = src[r * ld + c];
}
#endif

#if defined(__AVX512F__)
static void rt_gemm_f32_kernel_avx512(const float * __restrict__ Ablk, int64_t lda,
                                      const float * __restrict__ Bblk, int64_t ldb,
                                      float * __restrict__ Cblk, int64_t ldc,
                                      int64_t mc, int64_t nc, int64_t kc) {
    int64_t i = 0;
    for (; i + 8 <= mc; i += 8) {
        const float *a0 = Ablk + (i + 0) * lda;
        const float *a1 = Ablk + (i + 1) * lda;
        const float *a2 = Ablk + (i + 2) * lda;
        const float *a3 = Ablk + (i + 3) * lda;
        const float *a4 = Ablk + (i + 4) * lda;
        const float *a5 = Ablk + (i + 5) * lda;
        const float *a6 = Ablk + (i + 6) * lda;
        const float *a7 = Ablk + (i + 7) * lda;
        float *c0 = Cblk + (i + 0) * ldc;
        float *c1 = Cblk + (i + 1) * ldc;
        float *c2 = Cblk + (i + 2) * ldc;
        float *c3 = Cblk + (i + 3) * ldc;
        float *c4 = Cblk + (i + 4) * ldc;
        float *c5 = Cblk + (i + 5) * ldc;
        float *c6 = Cblk + (i + 6) * ldc;
        float *c7 = Cblk + (i + 7) * ldc;
        int64_t j = 0;
        for (; j + 32 <= nc; j += 32) {
            __m512 r00 = _mm512_loadu_ps(c0 + j), r01 = _mm512_loadu_ps(c0 + j + 16);
            __m512 r10 = _mm512_loadu_ps(c1 + j), r11 = _mm512_loadu_ps(c1 + j + 16);
            __m512 r20 = _mm512_loadu_ps(c2 + j), r21 = _mm512_loadu_ps(c2 + j + 16);
            __m512 r30 = _mm512_loadu_ps(c3 + j), r31 = _mm512_loadu_ps(c3 + j + 16);
            __m512 r40 = _mm512_loadu_ps(c4 + j), r41 = _mm512_loadu_ps(c4 + j + 16);
            __m512 r50 = _mm512_loadu_ps(c5 + j), r51 = _mm512_loadu_ps(c5 + j + 16);
            __m512 r60 = _mm512_loadu_ps(c6 + j), r61 = _mm512_loadu_ps(c6 + j + 16);
            __m512 r70 = _mm512_loadu_ps(c7 + j), r71 = _mm512_loadu_ps(c7 + j + 16);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m512 vb0 = _mm512_loadu_ps(bk);
                __m512 vb1 = _mm512_loadu_ps(bk + 16);
                __m512 va0 = _mm512_set1_ps(a0[k]);
                r00 = _mm512_fmadd_ps(va0, vb0, r00);
                r01 = _mm512_fmadd_ps(va0, vb1, r01);
                __m512 va1 = _mm512_set1_ps(a1[k]);
                r10 = _mm512_fmadd_ps(va1, vb0, r10);
                r11 = _mm512_fmadd_ps(va1, vb1, r11);
                __m512 va2 = _mm512_set1_ps(a2[k]);
                r20 = _mm512_fmadd_ps(va2, vb0, r20);
                r21 = _mm512_fmadd_ps(va2, vb1, r21);
                __m512 va3 = _mm512_set1_ps(a3[k]);
                r30 = _mm512_fmadd_ps(va3, vb0, r30);
                r31 = _mm512_fmadd_ps(va3, vb1, r31);
                __m512 va4 = _mm512_set1_ps(a4[k]);
                r40 = _mm512_fmadd_ps(va4, vb0, r40);
                r41 = _mm512_fmadd_ps(va4, vb1, r41);
                __m512 va5 = _mm512_set1_ps(a5[k]);
                r50 = _mm512_fmadd_ps(va5, vb0, r50);
                r51 = _mm512_fmadd_ps(va5, vb1, r51);
                __m512 va6 = _mm512_set1_ps(a6[k]);
                r60 = _mm512_fmadd_ps(va6, vb0, r60);
                r61 = _mm512_fmadd_ps(va6, vb1, r61);
                __m512 va7 = _mm512_set1_ps(a7[k]);
                r70 = _mm512_fmadd_ps(va7, vb0, r70);
                r71 = _mm512_fmadd_ps(va7, vb1, r71);
            }
            _mm512_storeu_ps(c0 + j, r00); _mm512_storeu_ps(c0 + j + 16, r01);
            _mm512_storeu_ps(c1 + j, r10); _mm512_storeu_ps(c1 + j + 16, r11);
            _mm512_storeu_ps(c2 + j, r20); _mm512_storeu_ps(c2 + j + 16, r21);
            _mm512_storeu_ps(c3 + j, r30); _mm512_storeu_ps(c3 + j + 16, r31);
            _mm512_storeu_ps(c4 + j, r40); _mm512_storeu_ps(c4 + j + 16, r41);
            _mm512_storeu_ps(c5 + j, r50); _mm512_storeu_ps(c5 + j + 16, r51);
            _mm512_storeu_ps(c6 + j, r60); _mm512_storeu_ps(c6 + j + 16, r61);
            _mm512_storeu_ps(c7 + j, r70); _mm512_storeu_ps(c7 + j + 16, r71);
        }
        if (j + 16 <= nc) {
            __m512 r0 = _mm512_loadu_ps(c0 + j), r1 = _mm512_loadu_ps(c1 + j);
            __m512 r2 = _mm512_loadu_ps(c2 + j), r3 = _mm512_loadu_ps(c3 + j);
            __m512 r4 = _mm512_loadu_ps(c4 + j), r5 = _mm512_loadu_ps(c5 + j);
            __m512 r6 = _mm512_loadu_ps(c6 + j), r7 = _mm512_loadu_ps(c7 + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m512 vb = _mm512_loadu_ps(Bblk + k * ldb + j);
                r0 = _mm512_fmadd_ps(_mm512_set1_ps(a0[k]), vb, r0);
                r1 = _mm512_fmadd_ps(_mm512_set1_ps(a1[k]), vb, r1);
                r2 = _mm512_fmadd_ps(_mm512_set1_ps(a2[k]), vb, r2);
                r3 = _mm512_fmadd_ps(_mm512_set1_ps(a3[k]), vb, r3);
                r4 = _mm512_fmadd_ps(_mm512_set1_ps(a4[k]), vb, r4);
                r5 = _mm512_fmadd_ps(_mm512_set1_ps(a5[k]), vb, r5);
                r6 = _mm512_fmadd_ps(_mm512_set1_ps(a6[k]), vb, r6);
                r7 = _mm512_fmadd_ps(_mm512_set1_ps(a7[k]), vb, r7);
            }
            _mm512_storeu_ps(c0 + j, r0); _mm512_storeu_ps(c1 + j, r1);
            _mm512_storeu_ps(c2 + j, r2); _mm512_storeu_ps(c3 + j, r3);
            _mm512_storeu_ps(c4 + j, r4); _mm512_storeu_ps(c5 + j, r5);
            _mm512_storeu_ps(c6 + j, r6); _mm512_storeu_ps(c7 + j, r7);
            j += 16;
        }
        if (j < nc) {
            __mmask16 m = (__mmask16)((1u << (unsigned)(nc - j)) - 1u);
            __m512 r0 = _mm512_mask_loadu_ps(_mm512_set1_ps(c0[j]), m, c0 + j);
            __m512 r1 = _mm512_mask_loadu_ps(_mm512_set1_ps(c1[j]), m, c1 + j);
            __m512 r2 = _mm512_mask_loadu_ps(_mm512_set1_ps(c2[j]), m, c2 + j);
            __m512 r3 = _mm512_mask_loadu_ps(_mm512_set1_ps(c3[j]), m, c3 + j);
            __m512 r4 = _mm512_mask_loadu_ps(_mm512_set1_ps(c4[j]), m, c4 + j);
            __m512 r5 = _mm512_mask_loadu_ps(_mm512_set1_ps(c5[j]), m, c5 + j);
            __m512 r6 = _mm512_mask_loadu_ps(_mm512_set1_ps(c6[j]), m, c6 + j);
            __m512 r7 = _mm512_mask_loadu_ps(_mm512_set1_ps(c7[j]), m, c7 + j);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m512 vb = _mm512_mask_loadu_ps(_mm512_set1_ps(bk[0]), m, bk);
                r0 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a0[k]), vb, r0, m);
                r1 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a1[k]), vb, r1, m);
                r2 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a2[k]), vb, r2, m);
                r3 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a3[k]), vb, r3, m);
                r4 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a4[k]), vb, r4, m);
                r5 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a5[k]), vb, r5, m);
                r6 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a6[k]), vb, r6, m);
                r7 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a7[k]), vb, r7, m);
            }
            _mm512_mask_storeu_ps(c0 + j, m, r0); _mm512_mask_storeu_ps(c1 + j, m, r1);
            _mm512_mask_storeu_ps(c2 + j, m, r2); _mm512_mask_storeu_ps(c3 + j, m, r3);
            _mm512_mask_storeu_ps(c4 + j, m, r4); _mm512_mask_storeu_ps(c5 + j, m, r5);
            _mm512_mask_storeu_ps(c6 + j, m, r6); _mm512_mask_storeu_ps(c7 + j, m, r7);
        }
    }
    if (i + 4 <= mc) {
        const float *a0 = Ablk + (i + 0) * lda;
        const float *a1 = Ablk + (i + 1) * lda;
        const float *a2 = Ablk + (i + 2) * lda;
        const float *a3 = Ablk + (i + 3) * lda;
        float *c0 = Cblk + (i + 0) * ldc;
        float *c1 = Cblk + (i + 1) * ldc;
        float *c2 = Cblk + (i + 2) * ldc;
        float *c3 = Cblk + (i + 3) * ldc;
        int64_t j = 0;
        for (; j + 32 <= nc; j += 32) {
            __m512 r00 = _mm512_loadu_ps(c0 + j), r01 = _mm512_loadu_ps(c0 + j + 16);
            __m512 r10 = _mm512_loadu_ps(c1 + j), r11 = _mm512_loadu_ps(c1 + j + 16);
            __m512 r20 = _mm512_loadu_ps(c2 + j), r21 = _mm512_loadu_ps(c2 + j + 16);
            __m512 r30 = _mm512_loadu_ps(c3 + j), r31 = _mm512_loadu_ps(c3 + j + 16);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m512 vb0 = _mm512_loadu_ps(bk), vb1 = _mm512_loadu_ps(bk + 16);
                __m512 va0 = _mm512_set1_ps(a0[k]);
                r00 = _mm512_fmadd_ps(va0, vb0, r00);
                r01 = _mm512_fmadd_ps(va0, vb1, r01);
                __m512 va1 = _mm512_set1_ps(a1[k]);
                r10 = _mm512_fmadd_ps(va1, vb0, r10);
                r11 = _mm512_fmadd_ps(va1, vb1, r11);
                __m512 va2 = _mm512_set1_ps(a2[k]);
                r20 = _mm512_fmadd_ps(va2, vb0, r20);
                r21 = _mm512_fmadd_ps(va2, vb1, r21);
                __m512 va3 = _mm512_set1_ps(a3[k]);
                r30 = _mm512_fmadd_ps(va3, vb0, r30);
                r31 = _mm512_fmadd_ps(va3, vb1, r31);
            }
            _mm512_storeu_ps(c0 + j, r00); _mm512_storeu_ps(c0 + j + 16, r01);
            _mm512_storeu_ps(c1 + j, r10); _mm512_storeu_ps(c1 + j + 16, r11);
            _mm512_storeu_ps(c2 + j, r20); _mm512_storeu_ps(c2 + j + 16, r21);
            _mm512_storeu_ps(c3 + j, r30); _mm512_storeu_ps(c3 + j + 16, r31);
        }
        if (j + 16 <= nc) {
            __m512 r0 = _mm512_loadu_ps(c0 + j), r1 = _mm512_loadu_ps(c1 + j);
            __m512 r2 = _mm512_loadu_ps(c2 + j), r3 = _mm512_loadu_ps(c3 + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m512 vb = _mm512_loadu_ps(Bblk + k * ldb + j);
                r0 = _mm512_fmadd_ps(_mm512_set1_ps(a0[k]), vb, r0);
                r1 = _mm512_fmadd_ps(_mm512_set1_ps(a1[k]), vb, r1);
                r2 = _mm512_fmadd_ps(_mm512_set1_ps(a2[k]), vb, r2);
                r3 = _mm512_fmadd_ps(_mm512_set1_ps(a3[k]), vb, r3);
            }
            _mm512_storeu_ps(c0 + j, r0); _mm512_storeu_ps(c1 + j, r1);
            _mm512_storeu_ps(c2 + j, r2); _mm512_storeu_ps(c3 + j, r3);
            j += 16;
        }
        if (j < nc) {
            __mmask16 m = (__mmask16)((1u << (unsigned)(nc - j)) - 1u);
            __m512 r0 = _mm512_mask_loadu_ps(_mm512_set1_ps(c0[j]), m, c0 + j);
            __m512 r1 = _mm512_mask_loadu_ps(_mm512_set1_ps(c1[j]), m, c1 + j);
            __m512 r2 = _mm512_mask_loadu_ps(_mm512_set1_ps(c2[j]), m, c2 + j);
            __m512 r3 = _mm512_mask_loadu_ps(_mm512_set1_ps(c3[j]), m, c3 + j);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m512 vb = _mm512_mask_loadu_ps(_mm512_set1_ps(bk[0]), m, bk);
                r0 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a0[k]), vb, r0, m);
                r1 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a1[k]), vb, r1, m);
                r2 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a2[k]), vb, r2, m);
                r3 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a3[k]), vb, r3, m);
            }
            _mm512_mask_storeu_ps(c0 + j, m, r0); _mm512_mask_storeu_ps(c1 + j, m, r1);
            _mm512_mask_storeu_ps(c2 + j, m, r2); _mm512_mask_storeu_ps(c3 + j, m, r3);
        }
        i += 4;
    }
    for (; i < mc; ++i) {
        const float *ai = Ablk + i * lda;
        float *ci = Cblk + i * ldc;
        int64_t j = 0;
        for (; j + 32 <= nc; j += 32) {
            __m512 r0 = _mm512_loadu_ps(ci + j), r1 = _mm512_loadu_ps(ci + j + 16);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m512 va = _mm512_set1_ps(ai[k]);
                r0 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk), r0);
                r1 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 16), r1);
            }
            _mm512_storeu_ps(ci + j, r0); _mm512_storeu_ps(ci + j + 16, r1);
        }
        if (j + 16 <= nc) {
            __m512 r0 = _mm512_loadu_ps(ci + j);
            for (int64_t k = 0; k < kc; ++k) {
                r0 = _mm512_fmadd_ps(_mm512_set1_ps(ai[k]), _mm512_loadu_ps(Bblk + k * ldb + j), r0);
            }
            _mm512_storeu_ps(ci + j, r0);
            j += 16;
        }
        if (j < nc) {
            __mmask16 m = (__mmask16)((1u << (unsigned)(nc - j)) - 1u);
            __m512 r0 = _mm512_mask_loadu_ps(_mm512_set1_ps(ci[j]), m, ci + j);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m512 vb = _mm512_mask_loadu_ps(_mm512_set1_ps(bk[0]), m, bk);
                r0 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(ai[k]), vb, r0, m);
            }
            _mm512_mask_storeu_ps(ci + j, m, r0);
        }
    }
}

/* Dedicated L1D-resident 32-column packed micro-panel kernel (64-byte aligned B, 2x K-unrolled). */
static void rt_gemm_f32_panel32_avx512(const float * __restrict__ Ablk, int64_t lda,
                                       const float * __restrict__ Bpack,
                                       float * __restrict__ Cblk, int64_t ldc,
                                       int64_t mc, int64_t kc, bool first_k) {
    int64_t i = 0;
    for (; i + 8 <= mc; i += 8) {
        const float *a0 = Ablk + (i + 0) * lda;
        const float *a1 = Ablk + (i + 1) * lda;
        const float *a2 = Ablk + (i + 2) * lda;
        const float *a3 = Ablk + (i + 3) * lda;
        const float *a4 = Ablk + (i + 4) * lda;
        const float *a5 = Ablk + (i + 5) * lda;
        const float *a6 = Ablk + (i + 6) * lda;
        const float *a7 = Ablk + (i + 7) * lda;
        float *c0 = Cblk + (i + 0) * ldc;
        float *c1 = Cblk + (i + 1) * ldc;
        float *c2 = Cblk + (i + 2) * ldc;
        float *c3 = Cblk + (i + 3) * ldc;
        float *c4 = Cblk + (i + 4) * ldc;
        float *c5 = Cblk + (i + 5) * ldc;
        float *c6 = Cblk + (i + 6) * ldc;
        float *c7 = Cblk + (i + 7) * ldc;
        __m512 r00, r01, r10, r11, r20, r21, r30, r31;
        __m512 r40, r41, r50, r51, r60, r61, r70, r71;
        if (first_k) {
            r00 = _mm512_setzero_ps(); r01 = _mm512_setzero_ps();
            r10 = _mm512_setzero_ps(); r11 = _mm512_setzero_ps();
            r20 = _mm512_setzero_ps(); r21 = _mm512_setzero_ps();
            r30 = _mm512_setzero_ps(); r31 = _mm512_setzero_ps();
            r40 = _mm512_setzero_ps(); r41 = _mm512_setzero_ps();
            r50 = _mm512_setzero_ps(); r51 = _mm512_setzero_ps();
            r60 = _mm512_setzero_ps(); r61 = _mm512_setzero_ps();
            r70 = _mm512_setzero_ps(); r71 = _mm512_setzero_ps();
        } else {
            r00 = _mm512_loadu_ps(c0); r01 = _mm512_loadu_ps(c0 + 16);
            r10 = _mm512_loadu_ps(c1); r11 = _mm512_loadu_ps(c1 + 16);
            r20 = _mm512_loadu_ps(c2); r21 = _mm512_loadu_ps(c2 + 16);
            r30 = _mm512_loadu_ps(c3); r31 = _mm512_loadu_ps(c3 + 16);
            r40 = _mm512_loadu_ps(c4); r41 = _mm512_loadu_ps(c4 + 16);
            r50 = _mm512_loadu_ps(c5); r51 = _mm512_loadu_ps(c5 + 16);
            r60 = _mm512_loadu_ps(c6); r61 = _mm512_loadu_ps(c6 + 16);
            r70 = _mm512_loadu_ps(c7); r71 = _mm512_loadu_ps(c7 + 16);
        }
        const float *bk = Bpack;
        int64_t k = 0;
        for (; k + 2 <= kc; k += 2, bk += 64) {
            __m512 vb0 = _mm512_load_ps(bk);
            __m512 vb1 = _mm512_load_ps(bk + 16);
            __m512 va0 = _mm512_set1_ps(a0[k]);
            r00 = _mm512_fmadd_ps(va0, vb0, r00);
            r01 = _mm512_fmadd_ps(va0, vb1, r01);
            __m512 va1 = _mm512_set1_ps(a1[k]);
            r10 = _mm512_fmadd_ps(va1, vb0, r10);
            r11 = _mm512_fmadd_ps(va1, vb1, r11);
            __m512 va2 = _mm512_set1_ps(a2[k]);
            r20 = _mm512_fmadd_ps(va2, vb0, r20);
            r21 = _mm512_fmadd_ps(va2, vb1, r21);
            __m512 va3 = _mm512_set1_ps(a3[k]);
            r30 = _mm512_fmadd_ps(va3, vb0, r30);
            r31 = _mm512_fmadd_ps(va3, vb1, r31);
            __m512 va4 = _mm512_set1_ps(a4[k]);
            r40 = _mm512_fmadd_ps(va4, vb0, r40);
            r41 = _mm512_fmadd_ps(va4, vb1, r41);
            __m512 va5 = _mm512_set1_ps(a5[k]);
            r50 = _mm512_fmadd_ps(va5, vb0, r50);
            r51 = _mm512_fmadd_ps(va5, vb1, r51);
            __m512 va6 = _mm512_set1_ps(a6[k]);
            r60 = _mm512_fmadd_ps(va6, vb0, r60);
            r61 = _mm512_fmadd_ps(va6, vb1, r61);
            __m512 va7 = _mm512_set1_ps(a7[k]);
            r70 = _mm512_fmadd_ps(va7, vb0, r70);
            r71 = _mm512_fmadd_ps(va7, vb1, r71);

            vb0 = _mm512_load_ps(bk + 32);
            vb1 = _mm512_load_ps(bk + 48);
            va0 = _mm512_set1_ps(a0[k + 1]);
            r00 = _mm512_fmadd_ps(va0, vb0, r00);
            r01 = _mm512_fmadd_ps(va0, vb1, r01);
            va1 = _mm512_set1_ps(a1[k + 1]);
            r10 = _mm512_fmadd_ps(va1, vb0, r10);
            r11 = _mm512_fmadd_ps(va1, vb1, r11);
            va2 = _mm512_set1_ps(a2[k + 1]);
            r20 = _mm512_fmadd_ps(va2, vb0, r20);
            r21 = _mm512_fmadd_ps(va2, vb1, r21);
            va3 = _mm512_set1_ps(a3[k + 1]);
            r30 = _mm512_fmadd_ps(va3, vb0, r30);
            r31 = _mm512_fmadd_ps(va3, vb1, r31);
            va4 = _mm512_set1_ps(a4[k + 1]);
            r40 = _mm512_fmadd_ps(va4, vb0, r40);
            r41 = _mm512_fmadd_ps(va4, vb1, r41);
            va5 = _mm512_set1_ps(a5[k + 1]);
            r50 = _mm512_fmadd_ps(va5, vb0, r50);
            r51 = _mm512_fmadd_ps(va5, vb1, r51);
            va6 = _mm512_set1_ps(a6[k + 1]);
            r60 = _mm512_fmadd_ps(va6, vb0, r60);
            r61 = _mm512_fmadd_ps(va6, vb1, r61);
            va7 = _mm512_set1_ps(a7[k + 1]);
            r70 = _mm512_fmadd_ps(va7, vb0, r70);
            r71 = _mm512_fmadd_ps(va7, vb1, r71);
        }
        if (k < kc) {
            __m512 vb0 = _mm512_load_ps(bk);
            __m512 vb1 = _mm512_load_ps(bk + 16);
            __m512 va0 = _mm512_set1_ps(a0[k]);
            r00 = _mm512_fmadd_ps(va0, vb0, r00);
            r01 = _mm512_fmadd_ps(va0, vb1, r01);
            __m512 va1 = _mm512_set1_ps(a1[k]);
            r10 = _mm512_fmadd_ps(va1, vb0, r10);
            r11 = _mm512_fmadd_ps(va1, vb1, r11);
            __m512 va2 = _mm512_set1_ps(a2[k]);
            r20 = _mm512_fmadd_ps(va2, vb0, r20);
            r21 = _mm512_fmadd_ps(va2, vb1, r21);
            __m512 va3 = _mm512_set1_ps(a3[k]);
            r30 = _mm512_fmadd_ps(va3, vb0, r30);
            r31 = _mm512_fmadd_ps(va3, vb1, r31);
            __m512 va4 = _mm512_set1_ps(a4[k]);
            r40 = _mm512_fmadd_ps(va4, vb0, r40);
            r41 = _mm512_fmadd_ps(va4, vb1, r41);
            __m512 va5 = _mm512_set1_ps(a5[k]);
            r50 = _mm512_fmadd_ps(va5, vb0, r50);
            r51 = _mm512_fmadd_ps(va5, vb1, r51);
            __m512 va6 = _mm512_set1_ps(a6[k]);
            r60 = _mm512_fmadd_ps(va6, vb0, r60);
            r61 = _mm512_fmadd_ps(va6, vb1, r61);
            __m512 va7 = _mm512_set1_ps(a7[k]);
            r70 = _mm512_fmadd_ps(va7, vb0, r70);
            r71 = _mm512_fmadd_ps(va7, vb1, r71);
        }
        _mm512_storeu_ps(c0, r00); _mm512_storeu_ps(c0 + 16, r01);
        _mm512_storeu_ps(c1, r10); _mm512_storeu_ps(c1 + 16, r11);
        _mm512_storeu_ps(c2, r20); _mm512_storeu_ps(c2 + 16, r21);
        _mm512_storeu_ps(c3, r30); _mm512_storeu_ps(c3 + 16, r31);
        _mm512_storeu_ps(c4, r40); _mm512_storeu_ps(c4 + 16, r41);
        _mm512_storeu_ps(c5, r50); _mm512_storeu_ps(c5 + 16, r51);
        _mm512_storeu_ps(c6, r60); _mm512_storeu_ps(c6 + 16, r61);
        _mm512_storeu_ps(c7, r70); _mm512_storeu_ps(c7 + 16, r71);
    }
    if (i < mc) {
        if (first_k) {
            __m512 vz = _mm512_setzero_ps();
            for (int64_t r = i; r < mc; ++r) {
                _mm512_storeu_ps(Cblk + r * ldc, vz);
                _mm512_storeu_ps(Cblk + r * ldc + 16, vz);
            }
        }
        rt_gemm_f32_kernel_avx512(Ablk + i * lda, lda, Bpack, 32, Cblk + i * ldc, ldc, mc - i, 32, kc);
    }
}

/* A wider panel amortizes each A broadcast across four FMA chains instead of
 * two. At KC=128, the 32 KiB panel fits in L1D; each 6-row A strip is reused
 * before moving to the next strip. */
static void rt_gemm_f32_panel64_avx512(const float * __restrict__ a, int64_t lda,
                                        const float * __restrict__ b,
                                        float * __restrict__ c, int64_t ldc,
                                        int64_t mc, int64_t kc, bool first_k) {
    int64_t i = 0;
    for (; i + 6 <= mc; i += 6) {
#define RT_GEMM64_DECL(R) \
        float *c##R = c + (i + (R)) * ldc; \
        const float *a##R = a + (i + (R)) * lda; \
        __m512 r##R##0 = first_k ? _mm512_setzero_ps() : _mm512_loadu_ps(c##R); \
        __m512 r##R##1 = first_k ? _mm512_setzero_ps() : _mm512_loadu_ps(c##R + 16); \
        __m512 r##R##2 = first_k ? _mm512_setzero_ps() : _mm512_loadu_ps(c##R + 32); \
        __m512 r##R##3 = first_k ? _mm512_setzero_ps() : _mm512_loadu_ps(c##R + 48)
        RT_GEMM64_DECL(0); RT_GEMM64_DECL(1); RT_GEMM64_DECL(2);
        RT_GEMM64_DECL(3); RT_GEMM64_DECL(4); RT_GEMM64_DECL(5);
#undef RT_GEMM64_DECL
        for (int64_t j = 0; j < kc; ++j) {
            const float *bp = b + j * 64;
            __m512 b0 = _mm512_load_ps(bp), b1 = _mm512_load_ps(bp + 16);
            __m512 b2 = _mm512_load_ps(bp + 32), b3 = _mm512_load_ps(bp + 48);
#define RT_GEMM64_STEP(R) do { \
                __m512 av = _mm512_set1_ps(a##R[j]); \
                r##R##0 = _mm512_fmadd_ps(av, b0, r##R##0); \
                r##R##1 = _mm512_fmadd_ps(av, b1, r##R##1); \
                r##R##2 = _mm512_fmadd_ps(av, b2, r##R##2); \
                r##R##3 = _mm512_fmadd_ps(av, b3, r##R##3); \
            } while (0)
            RT_GEMM64_STEP(0); RT_GEMM64_STEP(1); RT_GEMM64_STEP(2);
            RT_GEMM64_STEP(3); RT_GEMM64_STEP(4); RT_GEMM64_STEP(5);
#undef RT_GEMM64_STEP
        }
#define RT_GEMM64_STORE(R) do { \
            _mm512_storeu_ps(c##R, r##R##0); \
            _mm512_storeu_ps(c##R + 16, r##R##1); \
            _mm512_storeu_ps(c##R + 32, r##R##2); \
            _mm512_storeu_ps(c##R + 48, r##R##3); \
        } while (0)
        RT_GEMM64_STORE(0); RT_GEMM64_STORE(1); RT_GEMM64_STORE(2);
        RT_GEMM64_STORE(3); RT_GEMM64_STORE(4); RT_GEMM64_STORE(5);
#undef RT_GEMM64_STORE
    }
    if (i < mc) {
        if (first_k) {
            for (int64_t r = i; r < mc; ++r)
                for (int j = 0; j < 64; j += 16)
                    _mm512_storeu_ps(c + r * ldc + j, _mm512_setzero_ps());
        }
        rt_gemm_f32_kernel_avx512(a + i * lda, lda, b, 64, c + i * ldc, ldc, mc - i, 64, kc);
    }
}

/* Direct small-M (2 <= mc <= 8) FP32 C = A @ B^T over [m0, m1) x [n0, n1) via 512-bit twin-8x8
 * in-register transposes: loads rows [j+r, j+r+8] (8 floats each) into one ZMM so all 3 shuffle
 * stages transpose 16x8 in 24 AVX-512F instructions with zero stack arrays and zero ZMM spills
 * even at -O2. Accumulates in lane order [0..3, 8..11, 4..7, 12..15] and unswizzles once per 16
 * columns, preserving the exact ascending-K FMA chain from +0 (bit-identical to rt_gemm.h). */
#define RT_TB_LOAD_PAIR(dst, base, K, k, r) \
    __m512 dst = _mm512_castpd_ps(_mm512_insertf64x4( \
        _mm512_castps_pd(_mm512_castps256_ps512(_mm256_loadu_ps((base) + ((r) + 0) * (K) + (k)))), \
        _mm256_castps_pd(_mm256_loadu_ps((base) + ((r) + 8) * (K) + (k))), 1))

#define RT_TB_FMA_STEP_2(vb, t) \
    acc0 = _mm512_fmadd_ps(_mm512_set1_ps(a0[k + (t)]), vb, acc0); \
    acc1 = _mm512_fmadd_ps(_mm512_set1_ps(a1[k + (t)]), vb, acc1)
#define RT_TB_FMA_STEP_3(vb, t) RT_TB_FMA_STEP_2(vb, t); acc2 = _mm512_fmadd_ps(_mm512_set1_ps(a2[k + (t)]), vb, acc2)
#define RT_TB_FMA_STEP_4(vb, t) RT_TB_FMA_STEP_3(vb, t); acc3 = _mm512_fmadd_ps(_mm512_set1_ps(a3[k + (t)]), vb, acc3)
#define RT_TB_FMA_STEP_5(vb, t) RT_TB_FMA_STEP_4(vb, t); acc4 = _mm512_fmadd_ps(_mm512_set1_ps(a4[k + (t)]), vb, acc4)
#define RT_TB_FMA_STEP_6(vb, t) RT_TB_FMA_STEP_5(vb, t); acc5 = _mm512_fmadd_ps(_mm512_set1_ps(a5[k + (t)]), vb, acc5)
#define RT_TB_FMA_STEP_7(vb, t) RT_TB_FMA_STEP_6(vb, t); acc6 = _mm512_fmadd_ps(_mm512_set1_ps(a6[k + (t)]), vb, acc6)
#define RT_TB_FMA_STEP_8(vb, t) RT_TB_FMA_STEP_7(vb, t); acc7 = _mm512_fmadd_ps(_mm512_set1_ps(a7[k + (t)]), vb, acc7)

#define RT_TB_MFMA_STEP_2(vb, m) \
    acc0 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a0[k]), vb, acc0, m); \
    acc1 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a1[k]), vb, acc1, m)
#define RT_TB_MFMA_STEP_3(vb, m) RT_TB_MFMA_STEP_2(vb, m); acc2 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a2[k]), vb, acc2, m)
#define RT_TB_MFMA_STEP_4(vb, m) RT_TB_MFMA_STEP_3(vb, m); acc3 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a3[k]), vb, acc3, m)
#define RT_TB_MFMA_STEP_5(vb, m) RT_TB_MFMA_STEP_4(vb, m); acc4 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a4[k]), vb, acc4, m)
#define RT_TB_MFMA_STEP_6(vb, m) RT_TB_MFMA_STEP_5(vb, m); acc5 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a5[k]), vb, acc5, m)
#define RT_TB_MFMA_STEP_7(vb, m) RT_TB_MFMA_STEP_6(vb, m); acc6 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a6[k]), vb, acc6, m)
#define RT_TB_MFMA_STEP_8(vb, m) RT_TB_MFMA_STEP_7(vb, m); acc7 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(a7[k]), vb, acc7, m)

#define RT_TB_DECL_2 \
    const float *a0 = A + (m0 + 0) * K, *a1 = A + (m0 + 1) * K; \
    float *c0 = C + (m0 + 0) * N, *c1 = C + (m0 + 1) * N
#define RT_TB_DECL_3 RT_TB_DECL_2; const float *a2 = A + (m0 + 2) * K; float *c2 = C + (m0 + 2) * N
#define RT_TB_DECL_4 RT_TB_DECL_3; const float *a3 = A + (m0 + 3) * K; float *c3 = C + (m0 + 3) * N
#define RT_TB_DECL_5 RT_TB_DECL_4; const float *a4 = A + (m0 + 4) * K; float *c4 = C + (m0 + 4) * N
#define RT_TB_DECL_6 RT_TB_DECL_5; const float *a5 = A + (m0 + 5) * K; float *c5 = C + (m0 + 5) * N
#define RT_TB_DECL_7 RT_TB_DECL_6; const float *a6 = A + (m0 + 6) * K; float *c6 = C + (m0 + 6) * N
#define RT_TB_DECL_8 RT_TB_DECL_7; const float *a7 = A + (m0 + 7) * K; float *c7 = C + (m0 + 7) * N

#define RT_TB_ZERO_2 __m512 acc0 = _mm512_setzero_ps(), acc1 = _mm512_setzero_ps()
#define RT_TB_ZERO_3 RT_TB_ZERO_2, acc2 = _mm512_setzero_ps()
#define RT_TB_ZERO_4 RT_TB_ZERO_3, acc3 = _mm512_setzero_ps()
#define RT_TB_ZERO_5 RT_TB_ZERO_4, acc4 = _mm512_setzero_ps()
#define RT_TB_ZERO_6 RT_TB_ZERO_5, acc5 = _mm512_setzero_ps()
#define RT_TB_ZERO_7 RT_TB_ZERO_6, acc6 = _mm512_setzero_ps()
#define RT_TB_ZERO_8 RT_TB_ZERO_7, acc7 = _mm512_setzero_ps()

#define RT_TB_UNSWIZ(v) v = _mm512_shuffle_f32x4(v, v, _MM_SHUFFLE(3, 1, 2, 0))
#define RT_TB_UNSWIZ_2 RT_TB_UNSWIZ(acc0); RT_TB_UNSWIZ(acc1)
#define RT_TB_UNSWIZ_3 RT_TB_UNSWIZ_2; RT_TB_UNSWIZ(acc2)
#define RT_TB_UNSWIZ_4 RT_TB_UNSWIZ_3; RT_TB_UNSWIZ(acc3)
#define RT_TB_UNSWIZ_5 RT_TB_UNSWIZ_4; RT_TB_UNSWIZ(acc4)
#define RT_TB_UNSWIZ_6 RT_TB_UNSWIZ_5; RT_TB_UNSWIZ(acc5)
#define RT_TB_UNSWIZ_7 RT_TB_UNSWIZ_6; RT_TB_UNSWIZ(acc6)
#define RT_TB_UNSWIZ_8 RT_TB_UNSWIZ_7; RT_TB_UNSWIZ(acc7)

#define RT_TB_STORE_2 _mm512_storeu_ps(c0 + j, acc0); _mm512_storeu_ps(c1 + j, acc1)
#define RT_TB_STORE_3 RT_TB_STORE_2; _mm512_storeu_ps(c2 + j, acc2)
#define RT_TB_STORE_4 RT_TB_STORE_3; _mm512_storeu_ps(c3 + j, acc3)
#define RT_TB_STORE_5 RT_TB_STORE_4; _mm512_storeu_ps(c4 + j, acc4)
#define RT_TB_STORE_6 RT_TB_STORE_5; _mm512_storeu_ps(c5 + j, acc5)
#define RT_TB_STORE_7 RT_TB_STORE_6; _mm512_storeu_ps(c6 + j, acc6)
#define RT_TB_STORE_8 RT_TB_STORE_7; _mm512_storeu_ps(c7 + j, acc7)

#define RT_TB_MSTORE_2 _mm512_mask_storeu_ps(c0 + j, mask, acc0); _mm512_mask_storeu_ps(c1 + j, mask, acc1)
#define RT_TB_MSTORE_3 RT_TB_MSTORE_2; _mm512_mask_storeu_ps(c2 + j, mask, acc2)
#define RT_TB_MSTORE_4 RT_TB_MSTORE_3; _mm512_mask_storeu_ps(c3 + j, mask, acc3)
#define RT_TB_MSTORE_5 RT_TB_MSTORE_4; _mm512_mask_storeu_ps(c4 + j, mask, acc4)
#define RT_TB_MSTORE_6 RT_TB_MSTORE_5; _mm512_mask_storeu_ps(c5 + j, mask, acc5)
#define RT_TB_MSTORE_7 RT_TB_MSTORE_6; _mm512_mask_storeu_ps(c6 + j, mask, acc6)
#define RT_TB_MSTORE_8 RT_TB_MSTORE_7; _mm512_mask_storeu_ps(c7 + j, mask, acc7)

#define RT_DEFINE_F32_TB_SMALL(MR) \
static void rt_gemm_f32_tb_m##MR##_avx512(const float * __restrict__ A, const float * __restrict__ B, \
                                          float * __restrict__ C, int64_t N, int64_t K, \
                                          int64_t m0, int64_t n0, int64_t n1) { \
    RT_TB_DECL_##MR; \
    int64_t j = n0; \
    for (; j + 16 <= n1; j += 16) { \
        const float *b = B + j * K; \
        RT_TB_ZERO_##MR; \
        int64_t k = 0; \
        for (; k + 8 <= K; k += 8) { \
            RT_TB_LOAD_PAIR(z0, b, K, k, 0); RT_TB_LOAD_PAIR(z1, b, K, k, 1); \
            RT_TB_LOAD_PAIR(z2, b, K, k, 2); RT_TB_LOAD_PAIR(z3, b, K, k, 3); \
            __m512 u0 = _mm512_unpacklo_ps(z0, z1), u1 = _mm512_unpackhi_ps(z0, z1); \
            __m512 u2 = _mm512_unpacklo_ps(z2, z3), u3 = _mm512_unpackhi_ps(z2, z3); \
            __m512 b0 = _mm512_shuffle_ps(u0, u2, 0x44), b1 = _mm512_shuffle_ps(u0, u2, 0xee); \
            __m512 b2 = _mm512_shuffle_ps(u1, u3, 0x44), b3 = _mm512_shuffle_ps(u1, u3, 0xee); \
            RT_TB_LOAD_PAIR(z4, b, K, k, 4); RT_TB_LOAD_PAIR(z5, b, K, k, 5); \
            RT_TB_LOAD_PAIR(z6, b, K, k, 6); RT_TB_LOAD_PAIR(z7, b, K, k, 7); \
            __m512 u4 = _mm512_unpacklo_ps(z4, z5), u5 = _mm512_unpackhi_ps(z4, z5); \
            __m512 u6 = _mm512_unpacklo_ps(z6, z7), u7 = _mm512_unpackhi_ps(z6, z7); \
            __m512 b4 = _mm512_shuffle_ps(u4, u6, 0x44), b5 = _mm512_shuffle_ps(u4, u6, 0xee); \
            __m512 b6 = _mm512_shuffle_ps(u5, u7, 0x44), b7 = _mm512_shuffle_ps(u5, u7, 0xee); \
            /* Execute k+0..k+7 in exact ascending order (lanes [0..3, 8..11, 4..7, 12..15]). */ \
            __m512 v0 = _mm512_shuffle_f32x4(b0, b4, _MM_SHUFFLE(2, 0, 2, 0)); \
            RT_TB_FMA_STEP_##MR(v0, 0); \
            __m512 v1 = _mm512_shuffle_f32x4(b1, b5, _MM_SHUFFLE(2, 0, 2, 0)); \
            RT_TB_FMA_STEP_##MR(v1, 1); \
            __m512 v2 = _mm512_shuffle_f32x4(b2, b6, _MM_SHUFFLE(2, 0, 2, 0)); \
            RT_TB_FMA_STEP_##MR(v2, 2); \
            __m512 v3 = _mm512_shuffle_f32x4(b3, b7, _MM_SHUFFLE(2, 0, 2, 0)); \
            RT_TB_FMA_STEP_##MR(v3, 3); \
            __m512 v4 = _mm512_shuffle_f32x4(b0, b4, _MM_SHUFFLE(3, 1, 3, 1)); \
            RT_TB_FMA_STEP_##MR(v4, 4); \
            __m512 v5 = _mm512_shuffle_f32x4(b1, b5, _MM_SHUFFLE(3, 1, 3, 1)); \
            RT_TB_FMA_STEP_##MR(v5, 5); \
            __m512 v6 = _mm512_shuffle_f32x4(b2, b6, _MM_SHUFFLE(3, 1, 3, 1)); \
            RT_TB_FMA_STEP_##MR(v6, 6); \
            __m512 v7 = _mm512_shuffle_f32x4(b3, b7, _MM_SHUFFLE(3, 1, 3, 1)); \
            RT_TB_FMA_STEP_##MR(v7, 7); \
        } \
        RT_TB_UNSWIZ_##MR; \
        for (; k < K; ++k) { \
            float col[16]; \
            for (int r = 0; r < 16; ++r) col[r] = b[r * K + k]; \
            __m512 vb = _mm512_loadu_ps(col); \
            RT_TB_FMA_STEP_##MR(vb, 0); \
        } \
        RT_TB_STORE_##MR; \
    } \
    if (j < n1) { \
        int64_t nc = n1 - j; \
        __mmask16 mask = (__mmask16)((1u << (unsigned)nc) - 1u); \
        const float *b = B + j * K; \
        RT_TB_ZERO_##MR; \
        for (int64_t k = 0; k < K; ++k) { \
            float col[16]; \
            for (int64_t r = 0; r < nc; ++r) col[r] = b[r * K + k]; \
            for (int64_t r = nc; r < 16; ++r) col[r] = col[0]; \
            __m512 vb = _mm512_loadu_ps(col); \
            RT_TB_MFMA_STEP_##MR(vb, mask); \
        } \
        RT_TB_MSTORE_##MR; \
    } \
}
RT_DEFINE_F32_TB_SMALL(2)
RT_DEFINE_F32_TB_SMALL(3)
RT_DEFINE_F32_TB_SMALL(4)
RT_DEFINE_F32_TB_SMALL(5)
RT_DEFINE_F32_TB_SMALL(6)
RT_DEFINE_F32_TB_SMALL(7)
RT_DEFINE_F32_TB_SMALL(8)
#undef RT_DEFINE_F32_TB_SMALL
#undef RT_TB_LOAD_PAIR
#undef RT_TB_MFMA_STEP_2
#undef RT_TB_MFMA_STEP_3
#undef RT_TB_MFMA_STEP_4
#undef RT_TB_MFMA_STEP_5
#undef RT_TB_MFMA_STEP_6
#undef RT_TB_MFMA_STEP_7
#undef RT_TB_MFMA_STEP_8
#undef RT_TB_FMA_STEP_2
#undef RT_TB_FMA_STEP_3
#undef RT_TB_FMA_STEP_4
#undef RT_TB_FMA_STEP_5
#undef RT_TB_FMA_STEP_6
#undef RT_TB_FMA_STEP_7
#undef RT_TB_FMA_STEP_8
#undef RT_TB_DECL_2
#undef RT_TB_DECL_3
#undef RT_TB_DECL_4
#undef RT_TB_DECL_5
#undef RT_TB_DECL_6
#undef RT_TB_DECL_7
#undef RT_TB_DECL_8
#undef RT_TB_ZERO_2
#undef RT_TB_ZERO_3
#undef RT_TB_ZERO_4
#undef RT_TB_ZERO_5
#undef RT_TB_ZERO_6
#undef RT_TB_ZERO_7
#undef RT_TB_ZERO_8
#undef RT_TB_UNSWIZ
#undef RT_TB_UNSWIZ_2
#undef RT_TB_UNSWIZ_3
#undef RT_TB_UNSWIZ_4
#undef RT_TB_UNSWIZ_5
#undef RT_TB_UNSWIZ_6
#undef RT_TB_UNSWIZ_7
#undef RT_TB_UNSWIZ_8
#undef RT_TB_STORE_2
#undef RT_TB_STORE_3
#undef RT_TB_STORE_4
#undef RT_TB_STORE_5
#undef RT_TB_STORE_6
#undef RT_TB_STORE_7
#undef RT_TB_STORE_8
#undef RT_TB_MSTORE_2
#undef RT_TB_MSTORE_3
#undef RT_TB_MSTORE_4
#undef RT_TB_MSTORE_5
#undef RT_TB_MSTORE_6
#undef RT_TB_MSTORE_7
#undef RT_TB_MSTORE_8

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void rt_gemm_f32_transb_small_m_avx512(const float *A, const float *B, float *C,
                                              int64_t N, int64_t K,
                                              int64_t m0, int64_t m1,
                                              int64_t n0, int64_t n1) {
    if (m0 >= m1 || n0 >= n1 || K <= 0) return;
    switch (m1 - m0) {
        case 2: rt_gemm_f32_tb_m2_avx512(A, B, C, N, K, m0, n0, n1); break;
        case 3: rt_gemm_f32_tb_m3_avx512(A, B, C, N, K, m0, n0, n1); break;
        case 4: rt_gemm_f32_tb_m4_avx512(A, B, C, N, K, m0, n0, n1); break;
        case 5: rt_gemm_f32_tb_m5_avx512(A, B, C, N, K, m0, n0, n1); break;
        case 6: rt_gemm_f32_tb_m6_avx512(A, B, C, N, K, m0, n0, n1); break;
        case 7: rt_gemm_f32_tb_m7_avx512(A, B, C, N, K, m0, n0, n1); break;
        case 8: rt_gemm_f32_tb_m8_avx512(A, B, C, N, K, m0, n0, n1); break;
        default: break;
    }
}

/* Computes rows [m_start, m_end) x columns [n_start, n_end) of C, initializing them on the
 * first K block (f32 outputs are not pre-zeroed). Full 32-column panels and the narrower
 * tail both use one FMA per element in ascending K order,
 * so any column partition is bit-identical. */
static void rt_gemm_f32_tile(const float *A, const float *B, float *C,
                             int64_t M, int64_t N, int64_t K,
                             bool trans_a, bool trans_b,
                             int64_t m_start, int64_t m_end,
                             int64_t n_start, int64_t n_end) {
    if (m_start >= m_end || n_start >= n_end || K <= 0) return;
    /* For a small contiguous tile, read B directly instead of turning an L1-sized
     * product into a packing pass. A single output column has the same layout
     * with either transpose flag. Use the same ascending-K FMA kernel as the tail. */
    if (!trans_a && (!trans_b || N == 1) && M <= 16 && N <= 64 && K <= 128) {
        int64_t nc = n_end - n_start;
        for (int64_t r = m_start; r < m_end; ++r)
            memset(C + r * N + n_start, 0, (size_t)nc * sizeof(float));
        rt_gemm_f32_kernel_avx512(A + m_start * K, K, B + n_start, N,
                                  C + m_start * N + n_start, N, m_end - m_start, nc, K);
        return;
    }
    enum { MC = 64, KC = 128, NR = 32 };
    _Alignas(64) float packA[MC * KC];
    _Alignas(64) float packB[KC * 64];
    for (int64_t pc = 0; pc < K; pc += KC) {
        int64_t kc = (K - pc < KC) ? (K - pc) : KC;
        bool first_k = (pc == 0);
        int64_t jc = n_start;
        /* Large ordinary GEMMs benefit from a wider panel; the narrower path
         * keeps the stack/L1 working set and packing cost small for other layouts. */
        if (!trans_a && !trans_b && K >= KC && m_end - m_start >= 24) {
            for (; jc + 64 <= n_end; jc += 64) {
                for (int64_t j = 0; j < kc; ++j) {
                    const float *src = B + (pc + j) * N + jc;
                    for (int q = 0; q < 64; q += 16)
                        _mm512_store_ps(packB + j * 64 + q, _mm512_loadu_ps(src + q));
                }
                for (int64_t ic = m_start; ic < m_end; ic += MC) {
                    int64_t mc = (m_end - ic < MC) ? (m_end - ic) : MC;
                    rt_gemm_f32_panel64_avx512(A + ic * K + pc, K, packB,
                                             C + ic * N + jc, N, mc, kc, first_k);
                }
            }
        }
        for (; jc + NR <= n_end; jc += NR) {
            if (!trans_b) {
                for (int64_t k = 0; k < kc; ++k) {
                    const float *src = B + (pc + k) * N + jc;
                    _mm512_store_ps(packB + k * NR, _mm512_loadu_ps(src));
                    _mm512_store_ps(packB + k * NR + 16, _mm512_loadu_ps(src + 16));
                }
            } else {
                /* 8x8 register transposes read each B^T row contiguously; a scalar
                 * k-outer gather here made x @ W^T decode ~5x slower than AVX2. */
                rt_pack_transpose_f32(B + jc * K + pc, K, packB, NR, kc);
            }
            for (int64_t ic = m_start; ic < m_end; ic += MC) {
                int64_t mc = (m_end - ic < MC) ? (m_end - ic) : MC;
                const float *Ablk;
                int64_t lda;
                if (!trans_a) {
                    Ablk = A + ic * K + pc;
                    lda = K;
                } else {
                    rt_pack_transpose_f32(A + pc * M + ic, M, packA, kc, mc);
                    Ablk = packA;
                    lda = kc;
                }
                rt_gemm_f32_panel32_avx512(Ablk, lda, packB, C + ic * N + jc, N, mc, kc, first_k);
            }
        }
        if (jc < n_end) {
            int64_t nc = n_end - jc;
            const float *Bblk;
            int64_t ldb;
            if (!trans_b) {
                Bblk = B + pc * N + jc;
                ldb = N;
            } else {
                rt_pack_transpose_f32(B + jc * K + pc, K, packB, nc, kc);
                Bblk = packB;
                ldb = nc;
            }
            for (int64_t ic = m_start; ic < m_end; ic += MC) {
                int64_t mc = (m_end - ic < MC) ? (m_end - ic) : MC;
                const float *Ablk;
                int64_t lda;
                if (!trans_a) {
                    Ablk = A + ic * K + pc;
                    lda = K;
                } else {
                    rt_pack_transpose_f32(A + pc * M + ic, M, packA, kc, mc);
                    Ablk = packA;
                    lda = kc;
                }
                if (first_k) {
                    for (int64_t r = 0; r < mc; ++r) {
                        memset(C + (ic + r) * N + jc, 0, (size_t)nc * sizeof(float));
                    }
                }
                rt_gemm_f32_kernel_avx512(Ablk, lda, Bblk, ldb, C + ic * N + jc, N, mc, nc, kc);
            }
        }
    }
}

static void rt_gemm_f64_kernel_avx512(const double * __restrict__ Ablk, int64_t lda,
                                      const double * __restrict__ Bblk, int64_t ldb,
                                      double * __restrict__ Cblk, int64_t ldc,
                                      int64_t mc, int64_t nc, int64_t kc) {
    int64_t i = 0;
    for (; i + 8 <= mc; i += 8) {
        const double *a0 = Ablk + (i + 0) * lda, *a1 = Ablk + (i + 1) * lda;
        const double *a2 = Ablk + (i + 2) * lda, *a3 = Ablk + (i + 3) * lda;
        const double *a4 = Ablk + (i + 4) * lda, *a5 = Ablk + (i + 5) * lda;
        const double *a6 = Ablk + (i + 6) * lda, *a7 = Ablk + (i + 7) * lda;
        double *c0 = Cblk + (i + 0) * ldc, *c1 = Cblk + (i + 1) * ldc;
        double *c2 = Cblk + (i + 2) * ldc, *c3 = Cblk + (i + 3) * ldc;
        double *c4 = Cblk + (i + 4) * ldc, *c5 = Cblk + (i + 5) * ldc;
        double *c6 = Cblk + (i + 6) * ldc, *c7 = Cblk + (i + 7) * ldc;
        int64_t j = 0;
        for (; j + 16 <= nc; j += 16) {
            __m512d r00 = _mm512_loadu_pd(c0 + j), r01 = _mm512_loadu_pd(c0 + j + 8);
            __m512d r10 = _mm512_loadu_pd(c1 + j), r11 = _mm512_loadu_pd(c1 + j + 8);
            __m512d r20 = _mm512_loadu_pd(c2 + j), r21 = _mm512_loadu_pd(c2 + j + 8);
            __m512d r30 = _mm512_loadu_pd(c3 + j), r31 = _mm512_loadu_pd(c3 + j + 8);
            __m512d r40 = _mm512_loadu_pd(c4 + j), r41 = _mm512_loadu_pd(c4 + j + 8);
            __m512d r50 = _mm512_loadu_pd(c5 + j), r51 = _mm512_loadu_pd(c5 + j + 8);
            __m512d r60 = _mm512_loadu_pd(c6 + j), r61 = _mm512_loadu_pd(c6 + j + 8);
            __m512d r70 = _mm512_loadu_pd(c7 + j), r71 = _mm512_loadu_pd(c7 + j + 8);
            for (int64_t k = 0; k < kc; ++k) {
                const double *bk = Bblk + k * ldb + j;
                __m512d vb0 = _mm512_loadu_pd(bk), vb1 = _mm512_loadu_pd(bk + 8);
                __m512d va0 = _mm512_set1_pd(a0[k]);
                r00 = _mm512_add_pd(r00, _mm512_mul_pd(va0, vb0));
                r01 = _mm512_add_pd(r01, _mm512_mul_pd(va0, vb1));
                __m512d va1 = _mm512_set1_pd(a1[k]);
                r10 = _mm512_add_pd(r10, _mm512_mul_pd(va1, vb0));
                r11 = _mm512_add_pd(r11, _mm512_mul_pd(va1, vb1));
                __m512d va2 = _mm512_set1_pd(a2[k]);
                r20 = _mm512_add_pd(r20, _mm512_mul_pd(va2, vb0));
                r21 = _mm512_add_pd(r21, _mm512_mul_pd(va2, vb1));
                __m512d va3 = _mm512_set1_pd(a3[k]);
                r30 = _mm512_add_pd(r30, _mm512_mul_pd(va3, vb0));
                r31 = _mm512_add_pd(r31, _mm512_mul_pd(va3, vb1));
                __m512d va4 = _mm512_set1_pd(a4[k]);
                r40 = _mm512_add_pd(r40, _mm512_mul_pd(va4, vb0));
                r41 = _mm512_add_pd(r41, _mm512_mul_pd(va4, vb1));
                __m512d va5 = _mm512_set1_pd(a5[k]);
                r50 = _mm512_add_pd(r50, _mm512_mul_pd(va5, vb0));
                r51 = _mm512_add_pd(r51, _mm512_mul_pd(va5, vb1));
                __m512d va6 = _mm512_set1_pd(a6[k]);
                r60 = _mm512_add_pd(r60, _mm512_mul_pd(va6, vb0));
                r61 = _mm512_add_pd(r61, _mm512_mul_pd(va6, vb1));
                __m512d va7 = _mm512_set1_pd(a7[k]);
                r70 = _mm512_add_pd(r70, _mm512_mul_pd(va7, vb0));
                r71 = _mm512_add_pd(r71, _mm512_mul_pd(va7, vb1));
            }
            _mm512_storeu_pd(c0 + j, r00); _mm512_storeu_pd(c0 + j + 8, r01);
            _mm512_storeu_pd(c1 + j, r10); _mm512_storeu_pd(c1 + j + 8, r11);
            _mm512_storeu_pd(c2 + j, r20); _mm512_storeu_pd(c2 + j + 8, r21);
            _mm512_storeu_pd(c3 + j, r30); _mm512_storeu_pd(c3 + j + 8, r31);
            _mm512_storeu_pd(c4 + j, r40); _mm512_storeu_pd(c4 + j + 8, r41);
            _mm512_storeu_pd(c5 + j, r50); _mm512_storeu_pd(c5 + j + 8, r51);
            _mm512_storeu_pd(c6 + j, r60); _mm512_storeu_pd(c6 + j + 8, r61);
            _mm512_storeu_pd(c7 + j, r70); _mm512_storeu_pd(c7 + j + 8, r71);
        }
        if (j + 8 <= nc) {
            __m512d r0 = _mm512_loadu_pd(c0 + j), r1 = _mm512_loadu_pd(c1 + j);
            __m512d r2 = _mm512_loadu_pd(c2 + j), r3 = _mm512_loadu_pd(c3 + j);
            __m512d r4 = _mm512_loadu_pd(c4 + j), r5 = _mm512_loadu_pd(c5 + j);
            __m512d r6 = _mm512_loadu_pd(c6 + j), r7 = _mm512_loadu_pd(c7 + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m512d vb = _mm512_loadu_pd(Bblk + k * ldb + j);
                r0 = _mm512_add_pd(r0, _mm512_mul_pd(_mm512_set1_pd(a0[k]), vb));
                r1 = _mm512_add_pd(r1, _mm512_mul_pd(_mm512_set1_pd(a1[k]), vb));
                r2 = _mm512_add_pd(r2, _mm512_mul_pd(_mm512_set1_pd(a2[k]), vb));
                r3 = _mm512_add_pd(r3, _mm512_mul_pd(_mm512_set1_pd(a3[k]), vb));
                r4 = _mm512_add_pd(r4, _mm512_mul_pd(_mm512_set1_pd(a4[k]), vb));
                r5 = _mm512_add_pd(r5, _mm512_mul_pd(_mm512_set1_pd(a5[k]), vb));
                r6 = _mm512_add_pd(r6, _mm512_mul_pd(_mm512_set1_pd(a6[k]), vb));
                r7 = _mm512_add_pd(r7, _mm512_mul_pd(_mm512_set1_pd(a7[k]), vb));
            }
            _mm512_storeu_pd(c0 + j, r0); _mm512_storeu_pd(c1 + j, r1);
            _mm512_storeu_pd(c2 + j, r2); _mm512_storeu_pd(c3 + j, r3);
            _mm512_storeu_pd(c4 + j, r4); _mm512_storeu_pd(c5 + j, r5);
            _mm512_storeu_pd(c6 + j, r6); _mm512_storeu_pd(c7 + j, r7);
            j += 8;
        }
        if (j < nc) {
            __mmask8 m = (__mmask8)((1u << (unsigned)(nc - j)) - 1u);
            __m512d r0 = _mm512_maskz_loadu_pd(m, c0 + j), r1 = _mm512_maskz_loadu_pd(m, c1 + j);
            __m512d r2 = _mm512_maskz_loadu_pd(m, c2 + j), r3 = _mm512_maskz_loadu_pd(m, c3 + j);
            __m512d r4 = _mm512_maskz_loadu_pd(m, c4 + j), r5 = _mm512_maskz_loadu_pd(m, c5 + j);
            __m512d r6 = _mm512_maskz_loadu_pd(m, c6 + j), r7 = _mm512_maskz_loadu_pd(m, c7 + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m512d vb = _mm512_maskz_loadu_pd(m, Bblk + k * ldb + j);
                r0 = _mm512_add_pd(r0, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a0[k])), vb));
                r1 = _mm512_add_pd(r1, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a1[k])), vb));
                r2 = _mm512_add_pd(r2, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a2[k])), vb));
                r3 = _mm512_add_pd(r3, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a3[k])), vb));
                r4 = _mm512_add_pd(r4, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a4[k])), vb));
                r5 = _mm512_add_pd(r5, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a5[k])), vb));
                r6 = _mm512_add_pd(r6, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a6[k])), vb));
                r7 = _mm512_add_pd(r7, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(a7[k])), vb));
            }
            _mm512_mask_storeu_pd(c0 + j, m, r0); _mm512_mask_storeu_pd(c1 + j, m, r1);
            _mm512_mask_storeu_pd(c2 + j, m, r2); _mm512_mask_storeu_pd(c3 + j, m, r3);
            _mm512_mask_storeu_pd(c4 + j, m, r4); _mm512_mask_storeu_pd(c5 + j, m, r5);
            _mm512_mask_storeu_pd(c6 + j, m, r6); _mm512_mask_storeu_pd(c7 + j, m, r7);
        }
    }
    for (; i < mc; ++i) {
        const double *ai = Ablk + i * lda;
        double *ci = Cblk + i * ldc;
        int64_t j = 0;
        for (; j + 16 <= nc; j += 16) {
            __m512d r0 = _mm512_loadu_pd(ci + j), r1 = _mm512_loadu_pd(ci + j + 8);
            for (int64_t k = 0; k < kc; ++k) {
                const double *bk = Bblk + k * ldb + j;
                __m512d va = _mm512_set1_pd(ai[k]);
                r0 = _mm512_add_pd(r0, _mm512_mul_pd(va, _mm512_loadu_pd(bk)));
                r1 = _mm512_add_pd(r1, _mm512_mul_pd(va, _mm512_loadu_pd(bk + 8)));
            }
            _mm512_storeu_pd(ci + j, r0); _mm512_storeu_pd(ci + j + 8, r1);
        }
        if (j + 8 <= nc) {
            __m512d r0 = _mm512_loadu_pd(ci + j);
            for (int64_t k = 0; k < kc; ++k) {
                r0 = _mm512_add_pd(r0, _mm512_mul_pd(_mm512_set1_pd(ai[k]), _mm512_loadu_pd(Bblk + k * ldb + j)));
            }
            _mm512_storeu_pd(ci + j, r0);
            j += 8;
        }
        if (j < nc) {
            __mmask8 m = (__mmask8)((1u << (unsigned)(nc - j)) - 1u);
            __m512d r0 = _mm512_maskz_loadu_pd(m, ci + j);
            for (int64_t k = 0; k < kc; ++k) {
                r0 = _mm512_add_pd(r0, _mm512_mul_pd(_mm512_maskz_mov_pd(m, _mm512_set1_pd(ai[k])), _mm512_maskz_loadu_pd(m, Bblk + k * ldb + j)));
            }
            _mm512_mask_storeu_pd(ci + j, m, r0);
        }
    }
}

/* f64 counterpart of rt_gemm_f32_tile over rows [m_start, m_end) and columns [n_start, n_end). */
static void rt_gemm_f64_tile(const double *A, const double *B, double *C,
                             int64_t M, int64_t N, int64_t K,
                             bool trans_a, bool trans_b,
                             int64_t m_start, int64_t m_end,
                             int64_t n_start, int64_t n_end) {
    if (m_start >= m_end || n_start >= n_end || K <= 0) return;
    enum { MC = 32, KC = 64, NC = 64 };
    _Alignas(64) double packA[MC * KC];
    _Alignas(64) double packB[KC * NC];
    for (int64_t pc = 0; pc < K; pc += KC) {
        int64_t kc = (K - pc < KC) ? (K - pc) : KC;
        for (int64_t jc = n_start; jc < n_end; jc += NC) {
            int64_t nc = (n_end - jc < NC) ? (n_end - jc) : NC;
            const double *Bblk;
            int64_t ldb;
            if (!trans_b) {
                Bblk = B + pc * N + jc;
                ldb = N;
            } else {
                rt_pack_transpose_f64(B + jc * K + pc, K, packB, nc, kc);
                Bblk = packB;
                ldb = nc;
            }
            for (int64_t ic = m_start; ic < m_end; ic += MC) {
                int64_t mc = (m_end - ic < MC) ? (m_end - ic) : MC;
                const double *Ablk;
                int64_t lda;
                if (!trans_a) {
                    Ablk = A + ic * K + pc;
                    lda = K;
                } else {
                    rt_pack_transpose_f64(A + pc * M + ic, M, packA, kc, mc);
                    Ablk = packA;
                    lda = kc;
                }
                rt_gemm_f64_kernel_avx512(Ablk, lda, Bblk, ldb, C + ic * N + jc, N, mc, nc, kc);
            }
        }
    }
}
#elif defined(__AVX2__)
static void rt_gemm_f32_kernel_avx2(const float * __restrict__ Ablk, int64_t lda,
                                    const float * __restrict__ Bblk, int64_t ldb,
                                    float * __restrict__ Cblk, int64_t ldc,
                                    int64_t mc, int64_t nc, int64_t kc) {
    int64_t i = 0;
    for (; i + 4 <= mc; i += 4) {
        const float *a0 = Ablk + (i + 0) * lda;
        const float *a1 = Ablk + (i + 1) * lda;
        const float *a2 = Ablk + (i + 2) * lda;
        const float *a3 = Ablk + (i + 3) * lda;
        float *c0 = Cblk + (i + 0) * ldc;
        float *c1 = Cblk + (i + 1) * ldc;
        float *c2 = Cblk + (i + 2) * ldc;
        float *c3 = Cblk + (i + 3) * ldc;
        int64_t j = 0;
        for (; j + 16 <= nc; j += 16) {
            __m256 r00 = _mm256_loadu_ps(c0 + j);
            __m256 r01 = _mm256_loadu_ps(c0 + j + 8);
            __m256 r10 = _mm256_loadu_ps(c1 + j);
            __m256 r11 = _mm256_loadu_ps(c1 + j + 8);
            __m256 r20 = _mm256_loadu_ps(c2 + j);
            __m256 r21 = _mm256_loadu_ps(c2 + j + 8);
            __m256 r30 = _mm256_loadu_ps(c3 + j);
            __m256 r31 = _mm256_loadu_ps(c3 + j + 8);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m256 vb0 = _mm256_loadu_ps(bk);
                __m256 vb1 = _mm256_loadu_ps(bk + 8);
                __m256 va0 = _mm256_set1_ps(a0[k]);
                r00 = _mm256_add_ps(r00, _mm256_mul_ps(va0, vb0));
                r01 = _mm256_add_ps(r01, _mm256_mul_ps(va0, vb1));
                __m256 va1 = _mm256_set1_ps(a1[k]);
                r10 = _mm256_add_ps(r10, _mm256_mul_ps(va1, vb0));
                r11 = _mm256_add_ps(r11, _mm256_mul_ps(va1, vb1));
                __m256 va2 = _mm256_set1_ps(a2[k]);
                r20 = _mm256_add_ps(r20, _mm256_mul_ps(va2, vb0));
                r21 = _mm256_add_ps(r21, _mm256_mul_ps(va2, vb1));
                __m256 va3 = _mm256_set1_ps(a3[k]);
                r30 = _mm256_add_ps(r30, _mm256_mul_ps(va3, vb0));
                r31 = _mm256_add_ps(r31, _mm256_mul_ps(va3, vb1));
            }
            _mm256_storeu_ps(c0 + j, r00);
            _mm256_storeu_ps(c0 + j + 8, r01);
            _mm256_storeu_ps(c1 + j, r10);
            _mm256_storeu_ps(c1 + j + 8, r11);
            _mm256_storeu_ps(c2 + j, r20);
            _mm256_storeu_ps(c2 + j + 8, r21);
            _mm256_storeu_ps(c3 + j, r30);
            _mm256_storeu_ps(c3 + j + 8, r31);
        }
        if (j + 8 <= nc) {
            __m256 r00 = _mm256_loadu_ps(c0 + j);
            __m256 r10 = _mm256_loadu_ps(c1 + j);
            __m256 r20 = _mm256_loadu_ps(c2 + j);
            __m256 r30 = _mm256_loadu_ps(c3 + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m256 vb0 = _mm256_loadu_ps(Bblk + k * ldb + j);
                r00 = _mm256_add_ps(r00, _mm256_mul_ps(_mm256_set1_ps(a0[k]), vb0));
                r10 = _mm256_add_ps(r10, _mm256_mul_ps(_mm256_set1_ps(a1[k]), vb0));
                r20 = _mm256_add_ps(r20, _mm256_mul_ps(_mm256_set1_ps(a2[k]), vb0));
                r30 = _mm256_add_ps(r30, _mm256_mul_ps(_mm256_set1_ps(a3[k]), vb0));
            }
            _mm256_storeu_ps(c0 + j, r00);
            _mm256_storeu_ps(c1 + j, r10);
            _mm256_storeu_ps(c2 + j, r20);
            _mm256_storeu_ps(c3 + j, r30);
            j += 8;
        }
        for (; j < nc; ++j) {
            float s0 = c0[j], s1 = c1[j], s2 = c2[j], s3 = c3[j];
            for (int64_t k = 0; k < kc; ++k) {
                float bv = Bblk[k * ldb + j];
                s0 += a0[k] * bv;
                s1 += a1[k] * bv;
                s2 += a2[k] * bv;
                s3 += a3[k] * bv;
            }
            c0[j] = s0; c1[j] = s1; c2[j] = s2; c3[j] = s3;
        }
    }
    for (; i < mc; ++i) {
        const float *ai = Ablk + i * lda;
        float *ci = Cblk + i * ldc;
        int64_t j = 0;
        for (; j + 16 <= nc; j += 16) {
            __m256 r0 = _mm256_loadu_ps(ci + j);
            __m256 r1 = _mm256_loadu_ps(ci + j + 8);
            for (int64_t k = 0; k < kc; ++k) {
                const float *bk = Bblk + k * ldb + j;
                __m256 va = _mm256_set1_ps(ai[k]);
                r0 = _mm256_add_ps(r0, _mm256_mul_ps(va, _mm256_loadu_ps(bk)));
                r1 = _mm256_add_ps(r1, _mm256_mul_ps(va, _mm256_loadu_ps(bk + 8)));
            }
            _mm256_storeu_ps(ci + j, r0);
            _mm256_storeu_ps(ci + j + 8, r1);
        }
        if (j + 8 <= nc) {
            __m256 r0 = _mm256_loadu_ps(ci + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m256 va = _mm256_set1_ps(ai[k]);
                r0 = _mm256_add_ps(r0, _mm256_mul_ps(va, _mm256_loadu_ps(Bblk + k * ldb + j)));
            }
            _mm256_storeu_ps(ci + j, r0);
            j += 8;
        }
        for (; j < nc; ++j) {
            float s = ci[j];
            for (int64_t k = 0; k < kc; ++k) s += ai[k] * Bblk[k * ldb + j];
            ci[j] = s;
        }
    }
}

/* Computes C[m_start:m_end, n_start:n_end]. f32 GEMM outputs are not pre-zeroed, so the
 * tile clears only its own columns first; every element accumulates in ascending K order,
 * so any row or column partition is bit-identical. */
static void rt_gemm_f32_tile(const float *A, const float *B, float *C,
                             int64_t M, int64_t N, int64_t K,
                             bool trans_a, bool trans_b,
                             int64_t m_start, int64_t m_end,
                             int64_t n_start, int64_t n_end) {
    if (m_start >= m_end || n_start >= n_end || K <= 0) return;
    for (int64_t m = m_start; m < m_end; ++m)
        memset(C + m * N + n_start, 0, (size_t)(n_end - n_start) * sizeof(float));
    enum { MC = 64, KC = 64, NC = 64 };
    float packA[MC * KC];
    float packB[KC * NC];
    for (int64_t pc = 0; pc < K; pc += KC) {
        int64_t kc = (K - pc < KC) ? (K - pc) : KC;
        for (int64_t jc = n_start; jc < n_end; jc += NC) {
            int64_t nc = (n_end - jc < NC) ? (n_end - jc) : NC;
            const float *Bblk;
            int64_t ldb;
            if (!trans_b) {
                Bblk = B + pc * N + jc;
                ldb = N;
            } else {
                rt_pack_transpose_f32(B + jc * K + pc, K, packB, nc, kc);
                Bblk = packB;
                ldb = nc;
            }
            for (int64_t ic = m_start; ic < m_end; ic += MC) {
                int64_t mc = (m_end - ic < MC) ? (m_end - ic) : MC;
                const float *Ablk;
                int64_t lda;
                if (!trans_a) {
                    Ablk = A + ic * K + pc;
                    lda = K;
                } else {
                    rt_pack_transpose_f32(A + pc * M + ic, M, packA, kc, mc);
                    Ablk = packA;
                    lda = kc;
                }
                rt_gemm_f32_kernel_avx2(Ablk, lda, Bblk, ldb, C + ic * N + jc, N, mc, nc, kc);
            }
        }
    }
}

static void rt_gemm_f64_kernel_avx2(const double * __restrict__ Ablk, int64_t lda,
                                    const double * __restrict__ Bblk, int64_t ldb,
                                    double * __restrict__ Cblk, int64_t ldc,
                                    int64_t mc, int64_t nc, int64_t kc) {
    int64_t i = 0;
    for (; i + 4 <= mc; i += 4) {
        const double *a0 = Ablk + (i + 0) * lda;
        const double *a1 = Ablk + (i + 1) * lda;
        const double *a2 = Ablk + (i + 2) * lda;
        const double *a3 = Ablk + (i + 3) * lda;
        double *c0 = Cblk + (i + 0) * ldc;
        double *c1 = Cblk + (i + 1) * ldc;
        double *c2 = Cblk + (i + 2) * ldc;
        double *c3 = Cblk + (i + 3) * ldc;
        int64_t j = 0;
        for (; j + 8 <= nc; j += 8) {
            __m256d r00 = _mm256_loadu_pd(c0 + j);
            __m256d r01 = _mm256_loadu_pd(c0 + j + 4);
            __m256d r10 = _mm256_loadu_pd(c1 + j);
            __m256d r11 = _mm256_loadu_pd(c1 + j + 4);
            __m256d r20 = _mm256_loadu_pd(c2 + j);
            __m256d r21 = _mm256_loadu_pd(c2 + j + 4);
            __m256d r30 = _mm256_loadu_pd(c3 + j);
            __m256d r31 = _mm256_loadu_pd(c3 + j + 4);
            for (int64_t k = 0; k < kc; ++k) {
                const double *bk = Bblk + k * ldb + j;
                __m256d vb0 = _mm256_loadu_pd(bk);
                __m256d vb1 = _mm256_loadu_pd(bk + 4);
                __m256d va0 = _mm256_set1_pd(a0[k]);
                r00 = _mm256_add_pd(r00, _mm256_mul_pd(va0, vb0));
                r01 = _mm256_add_pd(r01, _mm256_mul_pd(va0, vb1));
                __m256d va1 = _mm256_set1_pd(a1[k]);
                r10 = _mm256_add_pd(r10, _mm256_mul_pd(va1, vb0));
                r11 = _mm256_add_pd(r11, _mm256_mul_pd(va1, vb1));
                __m256d va2 = _mm256_set1_pd(a2[k]);
                r20 = _mm256_add_pd(r20, _mm256_mul_pd(va2, vb0));
                r21 = _mm256_add_pd(r21, _mm256_mul_pd(va2, vb1));
                __m256d va3 = _mm256_set1_pd(a3[k]);
                r30 = _mm256_add_pd(r30, _mm256_mul_pd(va3, vb0));
                r31 = _mm256_add_pd(r31, _mm256_mul_pd(va3, vb1));
            }
            _mm256_storeu_pd(c0 + j, r00);
            _mm256_storeu_pd(c0 + j + 4, r01);
            _mm256_storeu_pd(c1 + j, r10);
            _mm256_storeu_pd(c1 + j + 4, r11);
            _mm256_storeu_pd(c2 + j, r20);
            _mm256_storeu_pd(c2 + j + 4, r21);
            _mm256_storeu_pd(c3 + j, r30);
            _mm256_storeu_pd(c3 + j + 4, r31);
        }
        if (j + 4 <= nc) {
            __m256d r00 = _mm256_loadu_pd(c0 + j);
            __m256d r10 = _mm256_loadu_pd(c1 + j);
            __m256d r20 = _mm256_loadu_pd(c2 + j);
            __m256d r30 = _mm256_loadu_pd(c3 + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m256d vb0 = _mm256_loadu_pd(Bblk + k * ldb + j);
                r00 = _mm256_add_pd(r00, _mm256_mul_pd(_mm256_set1_pd(a0[k]), vb0));
                r10 = _mm256_add_pd(r10, _mm256_mul_pd(_mm256_set1_pd(a1[k]), vb0));
                r20 = _mm256_add_pd(r20, _mm256_mul_pd(_mm256_set1_pd(a2[k]), vb0));
                r30 = _mm256_add_pd(r30, _mm256_mul_pd(_mm256_set1_pd(a3[k]), vb0));
            }
            _mm256_storeu_pd(c0 + j, r00);
            _mm256_storeu_pd(c1 + j, r10);
            _mm256_storeu_pd(c2 + j, r20);
            _mm256_storeu_pd(c3 + j, r30);
            j += 4;
        }
        for (; j < nc; ++j) {
            double s0 = c0[j], s1 = c1[j], s2 = c2[j], s3 = c3[j];
            for (int64_t k = 0; k < kc; ++k) {
                double bv = Bblk[k * ldb + j];
                s0 += a0[k] * bv;
                s1 += a1[k] * bv;
                s2 += a2[k] * bv;
                s3 += a3[k] * bv;
            }
            c0[j] = s0; c1[j] = s1; c2[j] = s2; c3[j] = s3;
        }
    }
    for (; i < mc; ++i) {
        const double *ai = Ablk + i * lda;
        double *ci = Cblk + i * ldc;
        int64_t j = 0;
        for (; j + 8 <= nc; j += 8) {
            __m256d r0 = _mm256_loadu_pd(ci + j);
            __m256d r1 = _mm256_loadu_pd(ci + j + 4);
            for (int64_t k = 0; k < kc; ++k) {
                const double *bk = Bblk + k * ldb + j;
                __m256d va = _mm256_set1_pd(ai[k]);
                r0 = _mm256_add_pd(r0, _mm256_mul_pd(va, _mm256_loadu_pd(bk)));
                r1 = _mm256_add_pd(r1, _mm256_mul_pd(va, _mm256_loadu_pd(bk + 4)));
            }
            _mm256_storeu_pd(ci + j, r0);
            _mm256_storeu_pd(ci + j + 4, r1);
        }
        if (j + 4 <= nc) {
            __m256d r0 = _mm256_loadu_pd(ci + j);
            for (int64_t k = 0; k < kc; ++k) {
                __m256d va = _mm256_set1_pd(ai[k]);
                r0 = _mm256_add_pd(r0, _mm256_mul_pd(va, _mm256_loadu_pd(Bblk + k * ldb + j)));
            }
            _mm256_storeu_pd(ci + j, r0);
            j += 4;
        }
        for (; j < nc; ++j) {
            double s = ci[j];
            for (int64_t k = 0; k < kc; ++k) s += ai[k] * Bblk[k * ldb + j];
            ci[j] = s;
        }
    }
}

/* f64 counterpart of rt_gemm_f32_tile with the same ascending-K element order. */
static void rt_gemm_f64_tile(const double *A, const double *B, double *C,
                             int64_t M, int64_t N, int64_t K,
                             bool trans_a, bool trans_b,
                             int64_t m_start, int64_t m_end,
                             int64_t n_start, int64_t n_end) {
    if (m_start >= m_end || n_start >= n_end || K <= 0) return;
    enum { MC = 32, KC = 64, NC = 32 };
    double packA[MC * KC];
    double packB[KC * NC];
    for (int64_t pc = 0; pc < K; pc += KC) {
        int64_t kc = (K - pc < KC) ? (K - pc) : KC;
        for (int64_t jc = n_start; jc < n_end; jc += NC) {
            int64_t nc = (n_end - jc < NC) ? (n_end - jc) : NC;
            const double *Bblk;
            int64_t ldb;
            if (!trans_b) {
                Bblk = B + pc * N + jc;
                ldb = N;
            } else {
                rt_pack_transpose_f64(B + jc * K + pc, K, packB, nc, kc);
                Bblk = packB;
                ldb = nc;
            }
            for (int64_t ic = m_start; ic < m_end; ic += MC) {
                int64_t mc = (m_end - ic < MC) ? (m_end - ic) : MC;
                const double *Ablk;
                int64_t lda;
                if (!trans_a) {
                    Ablk = A + ic * K + pc;
                    lda = K;
                } else {
                    rt_pack_transpose_f64(A + pc * M + ic, M, packA, kc, mc);
                    Ablk = packA;
                    lda = kc;
                }
                rt_gemm_f64_kernel_avx2(Ablk, lda, Bblk, ldb, C + ic * N + jc, N, mc, nc, kc);
            }
        }
    }
}
#else
/* Portable tile kernels: each element still accumulates in ascending K order. f32
 * outputs are not pre-zeroed, so the accumulating path clears only its own columns. */
static void rt_gemm_f32_tile(const float *A, const float *B, float *C,
                             int64_t M, int64_t N, int64_t K,
                             bool trans_a, bool trans_b,
                             int64_t m_start, int64_t m_end,
                             int64_t n_start, int64_t n_end) {
#if defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    rt_neon_gemm_f32_tile(A, B, C, M, N, K, trans_a, trans_b, m_start, m_end, n_start, n_end);
    return;
#endif
    if (m_start >= m_end || n_start >= n_end || K <= 0) return;
    if (!trans_b) {
        for (int64_t m = m_start; m < m_end; ++m)
            memset(C + m * N + n_start, 0, (size_t)(n_end - n_start) * sizeof(float));
        for (int64_t m = m_start; m < m_end; ++m) {
            float *cm = C + m * N;
            for (int64_t k = 0; k < K; ++k) {
                float av = trans_a ? A[k * M + m] : A[m * K + k];
                const float *bk = B + k * N;
                for (int64_t n = n_start; n < n_end; ++n) cm[n] += av * bk[n];
            }
        }
    } else {
        for (int64_t m = m_start; m < m_end; ++m) {
            for (int64_t n = n_start; n < n_end; ++n) {
                const float *bn = B + n * K;
                float acc = 0.0f;
                if (!trans_a) {
                    const float *am = A + m * K;
                    for (int64_t k = 0; k < K; ++k) acc += am[k] * bn[k];
                } else {
                    for (int64_t k = 0; k < K; ++k) acc += A[k * M + m] * bn[k];
                }
                C[m * N + n] = acc;
            }
        }
    }
}

static void rt_gemm_f64_tile(const double *A, const double *B, double *C,
                             int64_t M, int64_t N, int64_t K,
                             bool trans_a, bool trans_b,
                             int64_t m_start, int64_t m_end,
                             int64_t n_start, int64_t n_end) {
    if (!trans_b) {
        for (int64_t m = m_start; m < m_end; ++m) {
            double *cm = C + m * N;
            for (int64_t k = 0; k < K; ++k) {
                double av = trans_a ? A[k * M + m] : A[m * K + k];
                const double *bk = B + k * N;
                for (int64_t n = n_start; n < n_end; ++n) cm[n] += av * bk[n];
            }
        }
    } else {
        for (int64_t m = m_start; m < m_end; ++m) {
            for (int64_t n = n_start; n < n_end; ++n) {
                const double *bn = B + n * K;
                double acc = 0.0;
                if (!trans_a) {
                    const double *am = A + m * K;
                    for (int64_t k = 0; k < K; ++k) acc += am[k] * bn[k];
                } else {
                    for (int64_t k = 0; k < K; ++k) acc += A[k * M + m] * bn[k];
                }
                C[m * N + n] = acc;
            }
        }
    }
}
#endif

static void rt_gemm_f32_range(const float *A, const float *B, float *C,
                              int64_t M, int64_t N, int64_t K,
                              bool trans_a, bool trans_b,
                              int64_t m_start, int64_t m_end) {
    rt_gemm_f32_tile(A, B, C, M, N, K, trans_a, trans_b, m_start, m_end, 0, N);
}

static void rt_gemm_f64_range(const double *A, const double *B, double *C,
                              int64_t M, int64_t N, int64_t K,
                              bool trans_a, bool trans_b,
                              int64_t m_start, int64_t m_end) {
    rt_gemm_f64_tile(A, B, C, M, N, K, trans_a, trans_b, m_start, m_end, 0, N);
}

static void rt_gemm_f32(const float *A, const float *B, float *C,
                        int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b) {
    rt_gemm_f32_range(A, B, C, M, N, K, trans_a, trans_b, 0, M);
}

static void rt_gemm_f64(const double *A, const double *B, double *C,
                        int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b) {
    rt_gemm_f64_range(A, B, C, M, N, K, trans_a, trans_b, 0, M);
}

/* Accumulate an unpacked FP32 tile in monotonically increasing K order. */
static void rt_half_tile_accumulate(const float *a, const float *b, float *c,
                                    int64_t mc, int64_t nc, int64_t kc) {
#if defined(__AVX512F__)
    rt_gemm_f32_kernel_avx512(a, kc, b, nc, c, nc, mc, nc, kc);
#elif defined(__AVX2__)
    rt_gemm_f32_kernel_avx2(a, kc, b, nc, c, nc, mc, nc, kc);
#else
    for (int64_t i = 0; i < mc; ++i) {
        float *row = c + i * nc;
        for (int64_t k = 0; k < kc; ++k) {
            float av = a[i * kc + k];
            const float *brow = b + k * nc;
            for (int64_t j = 0; j < nc; ++j) row[j] += av * brow[j];
        }
    }
#endif
}

static inline float rt_half_decode(uint16_t x, bool bf16) {
    return bf16 ? rt_bf16_to_f32(x) : rt_f16_to_f32(x);
}

static inline uint16_t rt_half_encode(float x, bool bf16) {
    return bf16 ? rt_f32_to_bf16(x) : rt_f32_to_f16(x);
}

/* Widen a full row group without rounding. F16C also quiets half NaNs,
 * matching rt_f16_to_f32; BF16 widening preserves every input bit. */
#if defined(__AVX2__)
static inline __m256 rt_half_load8(const uint16_t *src, bool bf16) {
    if (bf16) {
        __m128i bits = _mm_loadu_si128((const __m128i_u *)src);
        return _mm256_castsi256_ps(_mm256_slli_epi32(_mm256_cvtepu16_epi32(bits), 16));
    }
#if defined(__F16C__)
    return _mm256_cvtph_ps(_mm_loadu_si128((const __m128i_u *)src));
#else
    return _mm256_setr_ps(rt_f16_to_f32(src[0]), rt_f16_to_f32(src[1]),
                          rt_f16_to_f32(src[2]), rt_f16_to_f32(src[3]),
                          rt_f16_to_f32(src[4]), rt_f16_to_f32(src[5]),
                          rt_f16_to_f32(src[6]), rt_f16_to_f32(src[7]));
#endif
}
#endif

static inline void rt_half_decode_row(const uint16_t * __restrict__ src, float * __restrict__ dst,
                                      int64_t n, bool bf16) {
    int64_t i = 0;
    if (bf16) {
#if defined(__AVX512F__)
        for (; i + 16 <= n; i += 16) {
            __m512i u32 = _mm512_slli_epi32(
                _mm512_cvtepu16_epi32(_mm256_loadu_si256((const __m256i *)(const void *)(src + i))), 16);
            _mm512_storeu_ps(dst + i, _mm512_castsi512_ps(u32));
        }
#elif defined(__AVX2__)
        for (; i + 8 <= n; i += 8) {
            __m256i u32 = _mm256_slli_epi32(
                _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(src + i))), 16);
            _mm256_storeu_ps(dst + i, _mm256_castsi256_ps(u32));
        }
#endif
        for (; i < n; ++i) dst[i] = rt_bf16_to_f32(src[i]);
    } else {
#if defined(__AVX512F__) && defined(__F16C__)
        for (; i + 16 <= n; i += 16) {
            _mm512_storeu_ps(dst + i, _mm512_cvtph_ps(_mm256_loadu_si256((const __m256i *)(const void *)(src + i))));
        }
#elif defined(__AVX2__) && defined(__F16C__)
        for (; i + 8 <= n; i += 8) {
            _mm256_storeu_ps(dst + i, _mm256_cvtph_ps(_mm_loadu_si128((const __m128i *)(const void *)(src + i))));
        }
#endif
        for (; i < n; ++i) dst[i] = rt_f16_to_f32(src[i]);
    }
}

/* Pack a K panel into FP32, optionally transposing while the rows are in registers. */
static inline void rt_pack_half(const uint16_t * __restrict__ src, int64_t ld,
                                float * __restrict__ dst, int64_t rows, int64_t cols,
                                bool transpose, bool bf16) {
    if (!transpose) {
        for (int64_t r = 0; r < rows; ++r) {
            rt_half_decode_row(src + r * ld, dst + r * cols, cols, bf16);
        }
        return;
    }

    int64_t r = 0;
#if defined(__AVX2__)
#if !defined(__F16C__)
    if (bf16)
#endif
    for (; r + 8 <= rows; r += 8) {
        int64_t c = 0;
        for (; c + 8 <= cols; c += 8) {
            __m256 v[8];
            for (int i = 0; i < 8; ++i) v[i] = rt_half_load8(src + (r + i) * ld + c, bf16);
            rt_store_transpose8_f32(dst + c * rows + r, rows, v);
        }
        for (; c < cols; ++c)
            for (int i = 0; i < 8; ++i) dst[c * rows + r + i] = rt_half_decode(src[(r + i) * ld + c], bf16);
    }
#endif
    for (; r < rows; ++r)
        for (int64_t c = 0; c < cols; ++c) dst[c * rows + r] = rt_half_decode(src[r * ld + c], bf16);
}

/* Narrow each completed accumulator once, with the scalar ties-to-even and NaN rules. */
static inline void rt_store_half(uint16_t * __restrict__ dst, const float * __restrict__ src,
                                 int64_t n, bool bf16) {
    int64_t i = 0;
#if defined(__AVX2__)
    if (bf16) {
        const __m256i ones = _mm256_set1_epi32(1);
        const __m256i bias = _mm256_set1_epi32(0x7fff);
        const __m256i abs_mask = _mm256_set1_epi32(0x7fffffff);
        const __m256i inf = _mm256_set1_epi32(0x7f800000);
        const __m256i quiet = _mm256_set1_epi32(0x0040);
        for (; i + 8 <= n; i += 8) {
            __m256i bits = _mm256_castps_si256(_mm256_loadu_ps(src + i));
            __m256i top = _mm256_srli_epi32(bits, 16);
            __m256i lsb = _mm256_and_si256(top, ones);
            __m256i rounded = _mm256_srli_epi32(_mm256_add_epi32(bits, _mm256_add_epi32(bias, lsb)), 16);
            __m256i nan_mask = _mm256_cmpgt_epi32(_mm256_and_si256(bits, abs_mask), inf);
            __m256i half = _mm256_blendv_epi8(rounded, _mm256_or_si256(top, quiet), nan_mask);
            __m128i packed = _mm_packus_epi32(_mm256_castsi256_si128(half), _mm256_extracti128_si256(half, 1));
            _mm_storeu_si128((__m128i_u *)(dst + i), packed);
        }
    }
#if defined(__F16C__)
    else {
#if defined(__AVX512F__)
        for (; i + 16 <= n; i += 16) {
            _mm256_storeu_si256((__m256i *)(void *)(dst + i),
                                _mm512_cvtps_ph(_mm512_loadu_ps(src + i), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC));
        }
#endif
        for (; i + 8 <= n; i += 8) {
            __m128i packed = _mm256_cvtps_ph(_mm256_loadu_ps(src + i), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
            _mm_storeu_si128((__m128i_u *)(dst + i), packed);
        }
    }
#endif
#endif
    for (; i < n; ++i) dst[i] = rt_half_encode(src[i], bf16);
}

/* Packing amortizes half-to-float conversions over a tile. Keep the FP32
 * accumulators across all K panels and narrow each result exactly once.
 * Both paths widen exactly, accumulate each element in ascending K order and
 * narrow it once with the same rounding, so any row or column partition of C
 * produces bit-identical outputs. */
static inline void rt_gemm_half_tile(const uint16_t *a, const uint16_t *b, uint16_t *c,
                                     int64_t m, int64_t n, int64_t k,
                                     bool ta, bool tb, bool bf16,
                                     int64_t m_start, int64_t m_end,
                                     int64_t n_start, int64_t n_end) {
    if (m_start >= m_end || n_start >= n_end) return;
    if (k <= 0) {
        for (int64_t i = m_start; i < m_end; ++i)
            memset(c + i * n + n_start, 0, (size_t)(n_end - n_start) * sizeof(*c));
        return;
    }
#if defined(__AVX2__) && defined(__F16C__)
    const bool narrow_rows_fast = true;
#elif defined(__AVX2__)
    const bool narrow_rows_fast = bf16;
#else
    const bool narrow_rows_fast = false;
#endif
    if ((!narrow_rows_fast && m_end - m_start < 4) || n < 8 || k < 8) {
        for (int64_t i = m_start; i < m_end; ++i) {
            for (int64_t j = n_start; j < n_end; ++j) {
                float acc = 0.0f;
                for (int64_t p = 0; p < k; ++p) {
                    float av = rt_half_decode(ta ? a[p * m + i] : a[i * k + p], bf16);
                    float bv = rt_half_decode(tb ? b[j * k + p] : b[p * n + j], bf16);
                    acc += av * bv;
                }
                c[i * n + j] = rt_half_encode(acc, bf16);
            }
        }
        return;
    }
    enum { TM = 32, TN = 64, TK = 64 };
    _Alignas(64) float pa[TM * TK];
    _Alignas(64) float pb[TK * TN];
    _Alignas(64) float acc[TM * TN];
    for (int64_t i = m_start; i < m_end; ) {
        int64_t mc = m_end - i < TM ? m_end - i : TM;
        for (int64_t j = n_start; j < n_end; ) {
            int64_t nc = n_end - j < TN ? n_end - j : TN;
            memset(acc, 0, (size_t)(mc * nc) * sizeof(float));
            for (int64_t p = 0; p < k; ) {
                int64_t kc = k - p < TK ? k - p : TK;
                if (ta) rt_pack_half(a + p * m + i, m, pa, kc, mc, true, bf16);
                else rt_pack_half(a + i * k + p, k, pa, mc, kc, false, bf16);
                if (tb) rt_pack_half(b + j * k + p, k, pb, nc, kc, true, bf16);
                else rt_pack_half(b + p * n + j, n, pb, kc, nc, false, bf16);
                rt_half_tile_accumulate(pa, pb, acc, mc, nc, kc);
                p += kc;
            }
            for (int64_t r = 0; r < mc; ++r)
                rt_store_half(c + (i + r) * n + j, acc + r * nc, nc, bf16);
            j += nc;
        }
        i += mc;
    }
}

static void rt_gemm_f16_range(const uint16_t *a, const uint16_t *b, uint16_t *c,
                              int64_t m, int64_t n, int64_t k, bool ta, bool tb,
                              int64_t m_start, int64_t m_end) {
    rt_gemm_half_tile(a, b, c, m, n, k, ta, tb, false, m_start, m_end, 0, n);
}

/* CR1-W1 begin */
static void rt_gemm_bf16_range(const uint16_t *a, const uint16_t *b, uint16_t *c,
                               int64_t m, int64_t n, int64_t k, bool ta, bool tb,
                               int64_t m_start, int64_t m_end,
                               RtBf16GemmScratch *scratch) {
#if RT_CPU_HAS_AVX512_BF16
    if (m == 1 && m_start == 0 && m_end == 1) {
        rt_cpu_bf16_gemv_nrange(a, b, c, n, k, tb, 0, n);
        return;
    }
    rt_cpu_bf16_gemm_tile(a, b, c, m, n, k, ta, tb, m_start, m_end, 0, n, scratch);
    return;
#else
    (void)scratch;
#endif
/* CR1-W1 end */
    rt_gemm_half_tile(a, b, c, m, n, k, ta, tb, true, m_start, m_end, 0, n);
}

/* CR1-W1 begin */
/* Computes one output tile, using preallocated scratch for native BF16. */
static void rt_gemm_block(RtDtype dt, const void *A, const void *B, void *C,
                          int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b,
                          int64_t m0, int64_t m1, int64_t n0, int64_t n1,
                          RtBf16GemmScratch *scratch) {
#if !RT_CPU_HAS_AVX512_BF16
    (void)scratch;
#endif
/* CR1-W1 end */
    if (dt == DT_F32) {
#if defined(__AVX512F__)
        /* Only route true small-M (2 <= M <= 8) transposed GEMMs here; larger M keeps the
         * packed 32-column panel kernel even when a worker thread receives a 2..8-row shard. */
        if (!trans_a && trans_b && M >= 2 && M <= 8 && m1 - m0 >= 2 && m1 - m0 <= 8) {
            rt_gemm_f32_transb_small_m_avx512((const float *)A, (const float *)B, (float *)C,
                                              N, K, m0, m1, n0, n1);
            return;
        }
#endif
        rt_gemm_f32_tile((const float *)A, (const float *)B, (float *)C,
                         M, N, K, trans_a, trans_b, m0, m1, n0, n1);
    } else if (dt == DT_F64)
        rt_gemm_f64_tile((const double *)A, (const double *)B, (double *)C,
                         M, N, K, trans_a, trans_b, m0, m1, n0, n1);
/* CR1-W1 begin */
#if RT_CPU_HAS_AVX512_BF16
    else if (dt == DT_BF16)
        rt_cpu_bf16_gemm_tile((const uint16_t *)A, (const uint16_t *)B, (uint16_t *)C,
                              M, N, K, trans_a, trans_b, m0, m1, n0, n1, scratch);
#endif
/* CR1-W1 end */
    else
        rt_gemm_half_tile((const uint16_t *)A, (const uint16_t *)B, (uint16_t *)C,
                          M, N, K, trans_a, trans_b, dt == DT_BF16, m0, m1, n0, n1);
}

/* Decode-shaped products (M below this) always shard columns: one autoregressive
 * token row would otherwise run on a single core. Skinny products with
 * M * RT_GEMM_NSPLIT_ASPECT <= N shard columns too, because a row shard makes
 * every worker re-stream all of B while a column shard re-reads only A. */
#ifndef RT_GEMM_NSPLIT_MAX_M
#define RT_GEMM_NSPLIT_MAX_M 4
#endif
#ifndef RT_GEMM_NSPLIT_ASPECT
#define RT_GEMM_NSPLIT_ASPECT 4
#endif
/* Minimum multiply-accumulates before a row- or column-sharded GEMM (or a B >= 2
 * BMM) wakes the pool; smaller products run on the calling thread (8b4dea5). */
#ifndef RT_GEMM_POOL_MIN_WORK
#define RT_GEMM_POOL_MIN_WORK 4194304.0
#endif

typedef struct {
    RtDtype dtype;
    const void *A;
    const void *B;
    void *C;
    int64_t M, N, K;
    bool trans_a, trans_b;
    int64_t n_unit; /* > 0: shard columns in whole units of n_unit; 0: shard rows */
/* CR1-W1 begin */
    RtBf16GemmScratch *scratch;
/* CR1-W1 end */
} RtGemmPoolCtx;

/* Column shard granularity: one 32-column f32 panel (two AVX2 strips), one f64
 * vector pair, and a 32-column half tile, so shard edges never split a SIMD strip. */
static inline int64_t rt_gemm_n_unit(RtDtype dt) {
    return dt == DT_F64 ? 16 : 32;
}

static void rt_gemm_pool_task(void *ctx, int tid, int nthreads) {
    RtGemmPoolCtx *c = (RtGemmPoolCtx *)ctx;
    int64_t m0 = 0, m1 = c->M, n0 = 0, n1 = c->N;
    if (c->n_unit > 0) {
        /* Balanced whole-unit column shards; each worker owns n0..n1 of every row. */
        int64_t units = (c->N + c->n_unit - 1) / c->n_unit;
        int64_t base = units / nthreads, rem = units % nthreads;
        int64_t u0 = (int64_t)tid * base + (tid < rem ? tid : rem);
        int64_t u1 = u0 + base + (tid < rem ? 1 : 0);
        n0 = u0 * c->n_unit;
        n1 = u1 * c->n_unit;
        if (n1 > c->N) n1 = c->N;
        if (n0 >= n1) return;
    } else {
        int64_t chunk = (c->M + nthreads - 1) / nthreads;
        if (c->M >= 8 * (int64_t)nthreads) chunk = (chunk + 7) & ~7LL;
        else if (c->M >= 4 * (int64_t)nthreads) chunk = (chunk + 3) & ~3LL;
        m0 = (int64_t)tid * chunk;
        m1 = m0 + chunk;
        if (m0 >= c->M) return;
        if (m1 > c->M) m1 = c->M;
    }
/* CR1-W1 begin */
    RtBf16GemmScratch *scratch = NULL;
#if RT_CPU_HAS_AVX512_BF16
    if (c->scratch) scratch = &c->scratch[tid];
#endif
    rt_gemm_block(c->dtype, c->A, c->B, c->C, c->M, c->N, c->K, c->trans_a, c->trans_b,
                  m0, m1, n0, n1, scratch);
/* CR1-W1 end */
}

/* CR1-W1 begin */
/* Shard dense GEMM as before, reserving BF16 scratch before any worker writes C.
 * Every output has a fixed reduction order; false means no workspace was available. */
static bool rt_gemm_run(RtState *st, RtDtype dt, const void *A, const void *B, void *C,
                        int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b) {
    RtGemmPoolCtx gctx = { dt, A, B, C, M, N, K, trans_a, trans_b, 0, NULL };
    int max_t = 1;
    double work = (double)M * (double)N * (double)K;
    double min_work = (dt == DT_F32 && !trans_a && trans_b && M >= 2 && M <= 8)
                          ? 524288.0
                          : RT_GEMM_POOL_MIN_WORK;
    if (work >= min_work) {
        bool skinny = M < RT_GEMM_NSPLIT_MAX_M ||
                      (double)M * (double)RT_GEMM_NSPLIT_ASPECT <= (double)N;
        if (skinny) {
            int64_t unit = rt_gemm_n_unit(dt);
            int64_t units = (N + unit - 1) / unit;
            if (units >= 2) {
                gctx.n_unit = unit;
                max_t = units < RT_POOL_MAX_THREADS ? (int)units : RT_POOL_MAX_THREADS;
            }
        }
        if (gctx.n_unit == 0 && M >= 2)
            max_t = M < RT_POOL_MAX_THREADS ? (int)M : RT_POOL_MAX_THREADS;
    }
    bool ws_owned = false;
#if RT_CPU_HAS_AVX512_BF16
    if (dt == DT_BF16) {
        /* Pack A and B once into shared panels (bit-identical to the per-worker tile path); an ineligible
         * shape or a failed panel allocation keeps the tile path below. */
        int pp = work < RT_BF16_PREPACK_MIN_MACS ? 0
                 : rt_cpu_bf16_gemm_prepacked(st, (const uint16_t *)A, (const uint16_t *)B, (uint16_t *)C,
                                              M, N, K, trans_a, trans_b, gctx.n_unit > 0, max_t);
        if (pp != 0) return true;
        gctx.scratch = rt_bf16_acquire_gemm_scratch(st, max_t, &ws_owned);
        if (!gctx.scratch) return false;
    }
#endif
    if (max_t > 1)
        rt_pool_run(&st->pool, max_t, rt_gemm_pool_task, &gctx);
    else
        rt_gemm_block(dt, A, B, C, M, N, K, trans_a, trans_b, 0, M, 0, N, gctx.scratch);
    if (gctx.scratch) rt_bf16_ws_release(st, gctx.scratch, ws_owned);
    return true;
}
/* CR1-W1 end */

/* Zero-instruction contraction barriers for Clang: -ffp-contract=fast sets LLVM FPOpFusion::Fast
 * globally and ignores #pragma STDC FP_CONTRACT OFF / #pragma clang fp contract(off) on vector and
 * scalar mul+add pairs. GCC respects #pragma GCC optimize("fp-contract=off"). Together they keep
 * rt_gemv_f32_nrange and rt_gemv_rows_f32_* bit-identical even if built with -ffp-contract=fast. */
#if defined(__AVX512F__)
static inline __m512 rt_mul512_nc(__m512 a, __m512 b) {
    __m512 p = _mm512_mul_ps(a, b);
#if defined(__clang__)
    __asm__("" : "+v"(p));
#endif
    return p;
}
#elif defined(__AVX2__)
static inline __m256 rt_mul256_nc(__m256 a, __m256 b) {
    __m256 p = _mm256_mul_ps(a, b);
#if defined(__clang__)
    __asm__("" : "+x"(p));
#endif
    return p;
}
#endif

static inline float rt_mul_f32_nc(float a, float b) {
    float p = a * b;
#if defined(__clang__) && (defined(__x86_64__) || defined(__i386__))
    __asm__("" : "+x"(p));
#elif defined(__clang__) && defined(__aarch64__)
    __asm__("" : "+w"(p));
#endif
    return p;
}

#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

/* Dedicated M == 1 FP32 GEMV kernel over column slice [n0, n1) without packing B. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void rt_gemv_f32_nrange(const float * __restrict__ A, const float * __restrict__ B,
                               float * __restrict__ C, int64_t N, int64_t K,
                               bool trans_b, int64_t n0, int64_t n1) {
#if defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    rt_neon_gemv_f32_range(A, B, C, N, K, trans_b, n0, n1);
    return;
#endif
    if (n0 >= n1 || K <= 0) return;
    if (!trans_b) {
        int64_t jc = n0;
#if defined(__AVX512F__)
        /* Match the multi-row kernels: one FMA per element in ascending K,
         * including vector and masked column tails. */
        for (; jc + 128 <= n1; jc += 128) {
            __m512 r0 = _mm512_setzero_ps(), r1 = _mm512_setzero_ps();
            __m512 r2 = _mm512_setzero_ps(), r3 = _mm512_setzero_ps();
            __m512 r4 = _mm512_setzero_ps(), r5 = _mm512_setzero_ps();
            __m512 r6 = _mm512_setzero_ps(), r7 = _mm512_setzero_ps();
            const uint64_t nstride = (uint64_t)N * 4u;
            for (int64_t k = 0; k < K; ++k) {
                const float *bk = B + k * N + jc;
                /* Bounded software prefetch: bring the first cache line of the weight
                 * chunk 4 K-steps ahead into L1, covering the hardware prefetcher's
                 * 4 KiB page-crossing blind spots on the strided row-major stream.
                 * One line per step keeps bandwidth overhead low under contention. */
                if (k + 4 < K)
                    _mm_prefetch((const char *)((uintptr_t)bk + 4u * nstride), _MM_HINT_T0);
                __m512 va = _mm512_set1_ps(A[k]);
                r0 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 0), r0);
                r1 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 16), r1);
                r2 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 32), r2);
                r3 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 48), r3);
                r4 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 64), r4);
                r5 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 80), r5);
                r6 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 96), r6);
                r7 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 112), r7);
            }
            _mm512_storeu_ps(C + jc + 0, r0);   _mm512_storeu_ps(C + jc + 16, r1);
            _mm512_storeu_ps(C + jc + 32, r2);  _mm512_storeu_ps(C + jc + 48, r3);
            _mm512_storeu_ps(C + jc + 64, r4);  _mm512_storeu_ps(C + jc + 80, r5);
            _mm512_storeu_ps(C + jc + 96, r6);  _mm512_storeu_ps(C + jc + 112, r7);
        }
        /* Worker shards often have 64 or 96 columns left. Reuse each broadcast across four vectors. */
        if (jc + 64 <= n1) {
            __m512 r[4] = {0};
            for (int64_t k = 0; k < K; ++k) {
                const float *bk = B + k * N + jc;
                __m512 va = _mm512_set1_ps(A[k]);
                for (int c = 0; c < 4; ++c)
                    r[c] = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 16 * c), r[c]);
            }
            for (int c = 0; c < 4; ++c) _mm512_storeu_ps(C + jc + 16 * c, r[c]);
            jc += 64;
        }
        for (; jc + 32 <= n1; jc += 32) {
            __m512 r0 = _mm512_setzero_ps(), r1 = _mm512_setzero_ps();
            for (int64_t k = 0; k < K; ++k) {
                const float *bk = B + k * N + jc;
                __m512 va = _mm512_set1_ps(A[k]);
                r0 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 0), r0);
                r1 = _mm512_fmadd_ps(va, _mm512_loadu_ps(bk + 16), r1);
            }
            _mm512_storeu_ps(C + jc + 0, r0);
            _mm512_storeu_ps(C + jc + 16, r1);
        }
        if (jc + 16 <= n1) {
            __m512 r0 = _mm512_setzero_ps();
            for (int64_t k = 0; k < K; ++k) {
                const float *bk = B + k * N + jc;
                r0 = _mm512_fmadd_ps(_mm512_set1_ps(A[k]), _mm512_loadu_ps(bk), r0);
            }
            _mm512_storeu_ps(C + jc, r0);
            jc += 16;
        }
        if (jc < n1) {
            __mmask16 mask = (__mmask16)((1u << (unsigned)(n1 - jc)) - 1u);
            __m512 r0 = _mm512_setzero_ps();
            for (int64_t k = 0; k < K; ++k) {
                const float *bk = B + k * N + jc;
                __m512 vb = _mm512_mask_loadu_ps(_mm512_set1_ps(bk[0]), mask, bk);
                r0 = _mm512_mask3_fmadd_ps(_mm512_set1_ps(A[k]), vb, r0, mask);
            }
            _mm512_mask_storeu_ps(C + jc, mask, r0);
        }
#elif defined(__AVX2__)
        for (; jc + 32 <= n1; jc += 32) {
            __m256 r0 = _mm256_setzero_ps(), r1 = _mm256_setzero_ps();
            __m256 r2 = _mm256_setzero_ps(), r3 = _mm256_setzero_ps();
            const float *bk = B + jc;
            for (int64_t k = 0; k < K; ++k, bk += N) {
                __m256 va = _mm256_set1_ps(A[k]);
                r0 = _mm256_add_ps(r0, rt_mul256_nc(va, _mm256_loadu_ps(bk + 0)));
                r1 = _mm256_add_ps(r1, rt_mul256_nc(va, _mm256_loadu_ps(bk + 8)));
                r2 = _mm256_add_ps(r2, rt_mul256_nc(va, _mm256_loadu_ps(bk + 16)));
                r3 = _mm256_add_ps(r3, rt_mul256_nc(va, _mm256_loadu_ps(bk + 24)));
            }
            _mm256_storeu_ps(C + jc + 0, r0);  _mm256_storeu_ps(C + jc + 8, r1);
            _mm256_storeu_ps(C + jc + 16, r2); _mm256_storeu_ps(C + jc + 24, r3);
        }
        for (; jc + 8 <= n1; jc += 8) {
            __m256 r0 = _mm256_setzero_ps();
            const float *bk = B + jc;
            for (int64_t k = 0; k < K; ++k, bk += N) {
                r0 = _mm256_add_ps(r0, rt_mul256_nc(_mm256_set1_ps(A[k]), _mm256_loadu_ps(bk)));
            }
            _mm256_storeu_ps(C + jc, r0);
        }
        if (jc < n1) {
            for (int64_t j = jc; j < n1; ++j) C[j] = 0.0f;
            for (int64_t k = 0; k < K; ++k) {
                float av = A[k];
                const float *bk = B + k * N;
                for (int64_t j = jc; j < n1; ++j) C[j] += rt_mul_f32_nc(av, bk[j]);
            }
        }
#else
        for (int64_t j = jc; j < n1; ++j) C[j] = 0.0f;
        for (int64_t k = 0; k < K; ++k) {
            float av = A[k];
            const float *bk = B + k * N;
            for (int64_t j = jc; j < n1; ++j) C[j] += rt_mul_f32_nc(av, bk[j]);
        }
#endif
    } else {
        int64_t j = n0;
#if defined(__AVX512F__)
        /* 4-row x 2x K-unroll with separate mul + add (contract-off bit-exact across compilers)
         * and hoisted b0..b3 pointers; shards on unit=16 -> thread-invariant. */
        for (; j + 4 <= n1; j += 4) {
            const float *b0 = B + (j + 0) * K;
            const float *b1 = b0 + K, *b2 = b1 + K, *b3 = b2 + K;
            /* Prefetch next 2 rows into L2 to warm TLB and cache for the next iteration. */
            if (j + 8 <= n1) {
                _mm_prefetch((const char *)((uintptr_t)b3 + (uint64_t)K * 4u), _MM_HINT_T1);
                _mm_prefetch((const char *)((uintptr_t)b3 + (uint64_t)K * 8u), _MM_HINT_T1);
            }
            __m512 s0a = _mm512_setzero_ps(), s0b = _mm512_setzero_ps();
            __m512 s1a = _mm512_setzero_ps(), s1b = _mm512_setzero_ps();
            __m512 s2a = _mm512_setzero_ps(), s2b = _mm512_setzero_ps();
            __m512 s3a = _mm512_setzero_ps(), s3b = _mm512_setzero_ps();
            int64_t k = 0;
            for (; k + 32 <= K; k += 32) {
                if (k + 128 < K) {
                    _mm_prefetch((const char *)(b0 + k + 128), _MM_HINT_T0); _mm_prefetch((const char *)(b1 + k + 128), _MM_HINT_T0);
                    _mm_prefetch((const char *)(b2 + k + 128), _MM_HINT_T0); _mm_prefetch((const char *)(b3 + k + 128), _MM_HINT_T0);
                }
                __m512 va0 = _mm512_loadu_ps(A + k);
                __m512 va1 = _mm512_loadu_ps(A + k + 16);
                s0a = _mm512_add_ps(s0a, rt_mul512_nc(va0, _mm512_loadu_ps(b0 + k)));
                s0b = _mm512_add_ps(s0b, rt_mul512_nc(va1, _mm512_loadu_ps(b0 + k + 16)));
                s1a = _mm512_add_ps(s1a, rt_mul512_nc(va0, _mm512_loadu_ps(b1 + k)));
                s1b = _mm512_add_ps(s1b, rt_mul512_nc(va1, _mm512_loadu_ps(b1 + k + 16)));
                s2a = _mm512_add_ps(s2a, rt_mul512_nc(va0, _mm512_loadu_ps(b2 + k)));
                s2b = _mm512_add_ps(s2b, rt_mul512_nc(va1, _mm512_loadu_ps(b2 + k + 16)));
                s3a = _mm512_add_ps(s3a, rt_mul512_nc(va0, _mm512_loadu_ps(b3 + k)));
                s3b = _mm512_add_ps(s3b, rt_mul512_nc(va1, _mm512_loadu_ps(b3 + k + 16)));
            }
            for (; k + 16 <= K; k += 16) {
                __m512 va = _mm512_loadu_ps(A + k);
                s0a = _mm512_add_ps(s0a, rt_mul512_nc(va, _mm512_loadu_ps(b0 + k)));
                s1a = _mm512_add_ps(s1a, rt_mul512_nc(va, _mm512_loadu_ps(b1 + k)));
                s2a = _mm512_add_ps(s2a, rt_mul512_nc(va, _mm512_loadu_ps(b2 + k)));
                s3a = _mm512_add_ps(s3a, rt_mul512_nc(va, _mm512_loadu_ps(b3 + k)));
            }
            __m512 t0 = _mm512_add_ps(s0a, s0b), t1 = _mm512_add_ps(s1a, s1b);
            __m512 t2 = _mm512_add_ps(s2a, s2b), t3 = _mm512_add_ps(s3a, s3b);
            float a0 = _mm512_reduce_add_ps(t0), a1 = _mm512_reduce_add_ps(t1);
            float a2 = _mm512_reduce_add_ps(t2), a3 = _mm512_reduce_add_ps(t3);
            for (; k < K; ++k) {
                float av = A[k];
                a0 += rt_mul_f32_nc(av, b0[k]); a1 += rt_mul_f32_nc(av, b1[k]);
                a2 += rt_mul_f32_nc(av, b2[k]); a3 += rt_mul_f32_nc(av, b3[k]);
            }
            C[j + 0] = a0; C[j + 1] = a1; C[j + 2] = a2; C[j + 3] = a3;
        }
#endif
        for (; j < n1; ++j) {
            const float *bj = B + j * K;
            float acc = 0.0f;
            int64_t k = 0;
#if defined(__AVX512F__)
            __m512 vs = _mm512_setzero_ps();
            for (; k + 16 <= K; k += 16)
                vs = _mm512_add_ps(vs, rt_mul512_nc(_mm512_loadu_ps(A + k), _mm512_loadu_ps(bj + k)));
            acc = _mm512_reduce_add_ps(vs);
#elif defined(__AVX2__)
            __m256 vs = _mm256_setzero_ps();
            for (; k + 8 <= K; k += 8)
                vs = _mm256_add_ps(vs, rt_mul256_nc(_mm256_loadu_ps(A + k), _mm256_loadu_ps(bj + k)));
            __m128 s4 = _mm_add_ps(_mm256_castps256_ps128(vs), _mm256_extractf128_ps(vs, 1));
            s4 = _mm_add_ps(s4, _mm_movehdup_ps(s4));
            s4 = _mm_add_ss(s4, _mm_movehl_ps(s4, s4));
            acc = _mm_cvtss_f32(s4);
#endif
            for (; k < K; ++k) acc += rt_mul_f32_nc(A[k], bj[k]);
            C[j] = acc;
        }
    }
}

#if defined(__clang__)
#pragma STDC FP_CONTRACT DEFAULT
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif

typedef struct {
    const float *A;
    const float *B;
    float *C;
    int64_t N, K;
    bool trans_b;
    _Atomic int64_t next_u;
} RtGemvF32PoolCtx;

static void rt_gemv_f32_pool_task(void *ctx, int tid, int nthreads) {
    RtGemvF32PoolCtx *c = (RtGemvF32PoolCtx *)ctx;
    const int64_t unit = 16;
    int64_t units = (c->N + unit - 1) / unit;
    if (nthreads > 1 && units >= (int64_t)nthreads * 2) {
        int64_t ch = units / ((int64_t)nthreads * 4);
        ch = ch < 1 ? 1 : ch > 32 ? 32 : ch;
        for (;;) {
            int64_t u0 = atomic_fetch_add_explicit(&c->next_u, ch, memory_order_relaxed);
            if (u0 >= units) return;
            int64_t n0 = u0 * unit, n1 = (u0 + ch) * unit;
            rt_gemv_f32_nrange(c->A, c->B, c->C, c->N, c->K, c->trans_b, n0, n1 > c->N ? c->N : n1);
        }
    }
    int64_t base = units / nthreads, rem = units % nthreads;
    int64_t u0 = (int64_t)tid * base + (tid < rem ? tid : rem);
    int64_t n0 = u0 * unit, n1 = (u0 + base + (tid < rem ? 1 : 0)) * unit;
    if (n1 > c->N) n1 = c->N;
    if (n0 < n1) rt_gemv_f32_nrange(c->A, c->B, c->C, c->N, c->K, c->trans_b, n0, n1);
}

/* Keep the original GEMV fanout for spinning workers, but demand more
 * work per thread when paying to wake the pool. */
static inline int rt_f32_gemv_workers(const RtPool *pool, int64_t N, int64_t K) {
    if (N < 64) return 1;
    double work = (double)N * (double)K;
    if (work < 131072.0) return 1;
    int64_t strips = (N + 15) / 16;
    int cap = strips < RT_POOL_MAX_THREADS ? (int)strips : RT_POOL_MAX_THREADS;
    return rt_pool_gemv_workers(pool, cap, work, 131072.0);
}

/* Runs one GEMM into C: f32 M == 1 products take the dedicated column-sharded GEMV
 * (every column on one worker, so thread-count invariant); everything else goes
 * through rt_gemm_run. Shared by GEMM and single-batch BMM so both agree bit for bit. */
/* CR1-W1 begin */
static bool rt_gemm_dispatch(RtState *st, RtDtype dt, const void *A, const void *B, void *C,
                             int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b) {
/* CR1-W1 end */
    if (dt == DT_F32 && M == 1) {
        int max_t = rt_f32_gemv_workers(&st->pool, N, K);
        if (max_t > 1) {
            RtGemvF32PoolCtx vctx = {
                (const float *)A, (const float *)B, (float *)C, N, K, trans_b, 0
            };
            atomic_init(&vctx.next_u, 0);
            rt_pool_run(&st->pool, max_t, rt_gemv_f32_pool_task, &vctx);
        } else {
            rt_gemv_f32_nrange((const float *)A, (const float *)B, (float *)C, N, K, trans_b, 0, N);
        }
/* CR1-W1 begin */
        return true;
    }
#if RT_CPU_HAS_AVX512_BF16
    if (dt == DT_BF16 && M == 1) {
        rt_cpu_bf16_gemv_dispatch(st, (const uint16_t *)A, (const uint16_t *)B,
                                  (uint16_t *)C, N, K, trans_b);
        return true;
    }
#endif
    return rt_gemm_run(st, dt, A, B, C, M, N, K, trans_a, trans_b);
}

/* Release uninitialized output on scratch allocation failure. */
static bool rt_bf16_gemm_oom(RtState *st, int slot, uint64_t *out_h,
                             char *errcode, char *errbuf, size_t errsz) {
    rt_free_slot_idx(st, slot);
    *out_h = 0;
    return rt_op_err(errcode, errbuf, errsz, "ERR_OOM", "OOM allocating BF16 GEMM workspace");
}
/* CR1-W1 end */

static bool rt_op_gemm(RtState *st, const RtSlot *a, const RtSlot *b,
                       int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b,
                       uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (a && a->is_cuda) || (b && b->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!a || !b || a->dtype != b->dtype ||
        (a->dtype != DT_F32 && a->dtype != DT_F64 && a->dtype != DT_F16 && a->dtype != DT_BF16))
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "gemm requires matching f32/f64/f16/bf16");
    int64_t mk = 0, kn = 0, mn = 0;
    if (M < 0 || N < 0 || K < 0 ||
        __builtin_mul_overflow(M, K, &mk) ||
        __builtin_mul_overflow(K, N, &kn) ||
        __builtin_mul_overflow(M, N, &mn) ||
        a->numel < mk || b->numel < kn)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "gemm shape mismatch");
/* CR1-W1 begin */
    bool need_zero = (mn == 0 || K == 0) || (a->dtype != DT_F32 && !(RT_CPU_HAS_AVX512_BF16 && a->dtype == DT_BF16));
/* CR1-W1 end */
    int slot = rt_alloc_slot_ex(st, a->dtype, mn, need_zero, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (mn == 0 || K == 0) return true;
/* CR1-W1 begin */
    if (!rt_gemm_dispatch(st, a->dtype, a->host_ptr, b->host_ptr, out->host_ptr, M, N, K, trans_a, trans_b))
        return rt_bf16_gemm_oom(st, slot, out_h, errcode, errbuf, errsz);
/* CR1-W1 end */
    return true;
}

/* Single-pass multi-row FP32 A[M,K] @ B[N,K]^T over columns [n0, n1), bit-for-bit identical
 * to M calls to rt_gemv_f32_nrange(A[r], B, C[r], N, K, true, n0, n1) on every SIMD tier and
 * under both -ffp-contract=off and -ffp-contract=fast. Uses explicit scalar ZMM registers per
 * row (zero stack spills) and streams each B row once per strip of up to 6 rows of A. */
#if defined(__clang__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

#if defined(__AVX512F__)
#define RT_GR_STEP32(r) do { \
    __m512 va0 = _mm512_loadu_ps(a##r + k); \
    __m512 va1 = _mm512_loadu_ps(a##r + k + 16); \
    p##r##a = _mm512_add_ps(p##r##a, rt_mul512_nc(va0, vb00)); \
    p##r##b = _mm512_add_ps(p##r##b, rt_mul512_nc(va1, vb01)); \
    q##r##a = _mm512_add_ps(q##r##a, rt_mul512_nc(va0, vb10)); \
    q##r##b = _mm512_add_ps(q##r##b, rt_mul512_nc(va1, vb11)); \
} while (0)
#define RT_GR_STEP16(r) do { \
    __m512 va = _mm512_loadu_ps(a##r + k); \
    p##r##a = _mm512_add_ps(p##r##a, rt_mul512_nc(va, vb0)); \
    q##r##a = _mm512_add_ps(q##r##a, rt_mul512_nc(va, vb1)); \
} while (0)
#define RT_GR_FIN2_RED(r) \
    float s0_##r = _mm512_reduce_add_ps(_mm512_add_ps(p##r##a, p##r##b)); \
    float s1_##r = _mm512_reduce_add_ps(_mm512_add_ps(q##r##a, q##r##b))
#define RT_GR_FIN2_TAIL(r) do { \
    for (int64_t kt = k; kt < K; ++kt) { \
        float av = a##r[kt]; \
        s0_##r += rt_mul_f32_nc(av, b0[kt]); \
        s1_##r += rt_mul_f32_nc(av, b1[kt]); \
    } \
} while (0)
#define RT_GR_FIN2_STORE(r) do { c##r[j + 0] = s0_##r; c##r[j + 1] = s1_##r; } while (0)
#define RT_GR_TAIL1(r) do { \
    float s0 = _mm512_reduce_add_ps(v##r); \
    for (int64_t kt = k; kt < K; ++kt) s0 += rt_mul_f32_nc(a##r[kt], bj[kt]); \
    c##r[j] = s0; \
} while (0)

#define RT_GR_FOR2(M) M(0); M(1)
#define RT_GR_FOR3(M) RT_GR_FOR2(M); M(2)
#define RT_GR_FOR4(M) RT_GR_FOR3(M); M(3)
#define RT_GR_FOR5(M) RT_GR_FOR4(M); M(4)
#define RT_GR_FOR6(M) RT_GR_FOR5(M); M(5)
#define RT_GR_DECL_PTR(r) const float *a##r = A + (r) * K; float *c##r = C + (r) * N
#define RT_GR_DECL_ACC(r) __m512 p##r##a = _mm512_setzero_ps(), p##r##b = _mm512_setzero_ps(), \
                                 q##r##a = _mm512_setzero_ps(), q##r##b = _mm512_setzero_ps()
#define RT_GR_DECL_V(r) __m512 v##r = _mm512_setzero_ps()
#define RT_GR_STEP_V(r) v##r = _mm512_add_ps(v##r, rt_mul512_nc(_mm512_loadu_ps(a##r + k), vb))

#define RT_DEF_GEMV_ROWS_M(MB, FOR_M) \
static void rt_gemv_rows_f32_m##MB##_avx512(const float * __restrict__ A, \
                                            const float * __restrict__ B, \
                                            float * __restrict__ C, \
                                            int64_t N, int64_t K, int64_t n0, int64_t n1) { \
    FOR_M(RT_GR_DECL_PTR); \
    const int64_t n4 = n0 + ((n1 - n0) & ~3LL); \
    int64_t j = n0; \
    for (; j + 2 <= n4; j += 2) { \
        const float *b0 = B + j * K, *b1 = b0 + K; \
        FOR_M(RT_GR_DECL_ACC); \
        int64_t k = 0; \
        for (; k + 32 <= K; k += 32) { \
            __m512 vb00 = _mm512_loadu_ps(b0 + k), vb01 = _mm512_loadu_ps(b0 + k + 16); \
            __m512 vb10 = _mm512_loadu_ps(b1 + k), vb11 = _mm512_loadu_ps(b1 + k + 16); \
            FOR_M(RT_GR_STEP32); \
        } \
        for (; k + 16 <= K; k += 16) { \
            __m512 vb0 = _mm512_loadu_ps(b0 + k), vb1 = _mm512_loadu_ps(b1 + k); \
            FOR_M(RT_GR_STEP16); \
        } \
        FOR_M(RT_GR_FIN2_RED); \
        if (__builtin_expect(k < K, 0)) { FOR_M(RT_GR_FIN2_TAIL); } \
        FOR_M(RT_GR_FIN2_STORE); \
    } \
    for (; j < n1; ++j) { \
        const float *bj = B + j * K; \
        FOR_M(RT_GR_DECL_V); \
        int64_t k = 0; \
        for (; k + 16 <= K; k += 16) { \
            __m512 vb = _mm512_loadu_ps(bj + k); \
            FOR_M(RT_GR_STEP_V); \
        } \
        FOR_M(RT_GR_TAIL1); \
    } \
}

RT_DEF_GEMV_ROWS_M(2, RT_GR_FOR2)
RT_DEF_GEMV_ROWS_M(3, RT_GR_FOR3)
RT_DEF_GEMV_ROWS_M(4, RT_GR_FOR4)
RT_DEF_GEMV_ROWS_M(5, RT_GR_FOR5)
RT_DEF_GEMV_ROWS_M(6, RT_GR_FOR6)

#undef RT_DEF_GEMV_ROWS_M
#undef RT_GR_STEP_V
#undef RT_GR_DECL_V
#undef RT_GR_DECL_ACC
#undef RT_GR_DECL_PTR
#undef RT_GR_FOR6
#undef RT_GR_FOR5
#undef RT_GR_FOR4
#undef RT_GR_FOR3
#undef RT_GR_FOR2
#undef RT_GR_TAIL1
#undef RT_GR_FIN2_STORE
#undef RT_GR_FIN2_TAIL
#undef RT_GR_FIN2_RED
#undef RT_GR_STEP16
#undef RT_GR_STEP32
#endif

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void rt_gemv_rows_f32_nrange(const float * __restrict__ A, const float * __restrict__ B,
                                    float * __restrict__ C, int64_t M, int64_t N, int64_t K,
                                    int64_t n0, int64_t n1) {
    if (n0 >= n1 || M <= 0 || K <= 0) return;
    if (M == 1) {
        rt_gemv_f32_nrange(A, B, C, N, K, true, n0, n1);
        return;
    }
#if defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    for (int64_t r = 0; r < M; ++r)
        rt_neon_gemv_f32_range(A + r * K, B, C + r * N, N, K, true, n0, n1);
    return;
#elif defined(__AVX512F__)
    for (int64_t m0 = 0; m0 < M; m0 += 6) {
        int64_t mb = M - m0;
        if (mb > 6) mb = 6;
        const float *Am = A + m0 * K;
        float *Cm = C + m0 * N;
        switch (mb) {
            case 1: rt_gemv_f32_nrange(Am, B, Cm, N, K, true, n0, n1); break;
            case 2: rt_gemv_rows_f32_m2_avx512(Am, B, Cm, N, K, n0, n1); break;
            case 3: rt_gemv_rows_f32_m3_avx512(Am, B, Cm, N, K, n0, n1); break;
            case 4: rt_gemv_rows_f32_m4_avx512(Am, B, Cm, N, K, n0, n1); break;
            case 5: rt_gemv_rows_f32_m5_avx512(Am, B, Cm, N, K, n0, n1); break;
            default: rt_gemv_rows_f32_m6_avx512(Am, B, Cm, N, K, n0, n1); break;
        }
    }
#else
    for (int64_t m0 = 0; m0 < M; m0 += 6) {
        int64_t mb = M - m0;
        if (mb > 6) mb = 6;
        const float *Am = A + m0 * K;
        float *Cm = C + m0 * N;
        for (int64_t j = n0; j < n1; ++j) {
            const float *bj = B + j * K;
#if defined(__AVX2__)
            int64_t k = 0;
            __m256 vs[6];
            for (int64_t r = 0; r < mb; ++r) vs[r] = _mm256_setzero_ps();
            for (; k + 8 <= K; k += 8) {
                __m256 vb = _mm256_loadu_ps(bj + k);
                for (int64_t r = 0; r < mb; ++r)
                    vs[r] = _mm256_add_ps(vs[r], rt_mul256_nc(_mm256_loadu_ps(Am + r * K + k), vb));
            }
            for (int64_t r = 0; r < mb; ++r) {
                __m128 s4 = _mm_add_ps(_mm256_castps256_ps128(vs[r]), _mm256_extractf128_ps(vs[r], 1));
                s4 = _mm_add_ps(s4, _mm_movehdup_ps(s4));
                s4 = _mm_add_ss(s4, _mm_movehl_ps(s4, s4));
                float acc = _mm_cvtss_f32(s4);
                const float *ar = Am + r * K;
                for (int64_t kt = k; kt < K; ++kt) acc += rt_mul_f32_nc(ar[kt], bj[kt]);
                Cm[r * N + j] = acc;
            }
#else
            for (int64_t r = 0; r < mb; ++r) {
                float acc = 0.0f;
                const float *ar = Am + r * K;
                for (int64_t kt = 0; kt < K; ++kt) acc += rt_mul_f32_nc(ar[kt], bj[kt]);
                Cm[r * N + j] = acc;
            }
#endif
        }
    }
#endif
}

#if defined(__clang__)
#pragma STDC FP_CONTRACT DEFAULT
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif

typedef struct {
    const float *A;
    const float *B;
    float *C;
    int64_t M, N, K;
} RtGemvRowsF32PoolCtx;

static void rt_gemv_rows_f32_pool_task(void *ctx, int tid, int nthreads) {
    const RtGemvRowsF32PoolCtx *c = (const RtGemvRowsF32PoolCtx *)ctx;
    const int64_t unit = 16;
    int64_t units = (c->N + unit - 1) / unit;
    int64_t base = units / nthreads, rem = units % nthreads;
    int64_t u0 = (int64_t)tid * base + (tid < rem ? tid : rem);
    int64_t n0 = u0 * unit;
    int64_t n1 = (u0 + base + (tid < rem ? 1 : 0)) * unit;
    if (n1 > c->N) n1 = c->N;
    if (n0 >= n1) return;
    rt_gemv_rows_f32_nrange(c->A, c->B, c->C, c->M, c->N, c->K, n0, n1);
}

static bool rt_op_gemv_rows(RtState *st, const RtSlot *a, const RtSlot *b,
                            int64_t M, int64_t N, int64_t K,
                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (a && a->is_cuda) || (b && b->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "GEMV_ROWS is CPU-only");
    if (!a || !b || a->dtype != DT_F32 || b->dtype != DT_F32)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "GEMV_ROWS requires f32 tensors");
    int64_t mk = 0, kn = 0, mn = 0;
    if (M < 0 || N < 0 || K < 0 ||
        __builtin_mul_overflow(M, K, &mk) ||
        __builtin_mul_overflow(K, N, &kn) ||
        __builtin_mul_overflow(M, N, &mn) ||
        a->numel < mk || b->numel < kn)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "GEMV_ROWS shape mismatch");
    bool need_zero = (mn == 0 || K == 0);
    int slot = rt_alloc_slot_ex(st, DT_F32, mn, need_zero, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (mn == 0 || K == 0) return true;
    int max_t = 1;
    if (N >= 64) {
        double weight_elems = (double)N * (double)K;
        if (weight_elems >= 262144.0) {
            double work = (double)M * weight_elems;
            int64_t strips = (N + 15) / 16;
            int cap = strips < RT_POOL_MAX_THREADS ? (int)strips : RT_POOL_MAX_THREADS;
            max_t = rt_pool_gemv_workers(&st->pool, cap, work, 262144.0);
        }
    }
    if (max_t > 1) {
        RtGemvRowsF32PoolCtx vctx = { (const float *)a->host_ptr, (const float *)b->host_ptr,
                                      (float *)out->host_ptr, M, N, K };
        rt_pool_run(&st->pool, max_t, rt_gemv_rows_f32_pool_task, &vctx);
    } else {
        rt_gemv_rows_f32_nrange((const float *)a->host_ptr, (const float *)b->host_ptr,
                                (float *)out->host_ptr, M, N, K, 0, N);
    }
    return true;
}

typedef struct {
    RtDtype dtype;
    const void *A;
    const void *B;
    void *C;
    int64_t B_cnt, M, N, K;
    int64_t mk, kn, mn;
    bool trans_a, trans_b;
/* CR1-W1 begin */
    RtBf16GemmScratch *scratch;
/* CR1-W1 end */
} RtBmmPoolCtx;

static void rt_bmm_pool_task(void *ctx, int tid, int nthreads) {
    RtBmmPoolCtx *c = (RtBmmPoolCtx *)ctx;
    int64_t base = c->B_cnt / nthreads;
    int64_t rem = c->B_cnt % nthreads;
    int64_t b0 = (int64_t)tid * base + (tid < rem ? tid : rem);
    int64_t b1 = b0 + base + (tid < rem ? 1 : 0);
    if (c->dtype == DT_F32) {
        const float *ap = (const float *)c->A;
        const float *bp = (const float *)c->B;
        float *cp = (float *)c->C;
        if (c->M == 1) {
            for (int64_t bi = b0; bi < b1; ++bi)
                rt_gemv_f32_nrange(ap + bi * c->mk, bp + bi * c->kn, cp + bi * c->mn,
                                   c->N, c->K, c->trans_b, 0, c->N);
        } else {
            for (int64_t bi = b0; bi < b1; ++bi)
                rt_gemm_f32(ap + bi * c->mk, bp + bi * c->kn, cp + bi * c->mn,
                            c->M, c->N, c->K, c->trans_a, c->trans_b);
        }
    } else if (c->dtype == DT_F64) {
        const double *ap = (const double *)c->A;
        const double *bp = (const double *)c->B;
        double *cp = (double *)c->C;
        for (int64_t bi = b0; bi < b1; ++bi)
            rt_gemm_f64(ap + bi * c->mk, bp + bi * c->kn, cp + bi * c->mn,
                        c->M, c->N, c->K, c->trans_a, c->trans_b);
    } else if (c->dtype == DT_F16) {
        const uint16_t *ap = (const uint16_t *)c->A;
        const uint16_t *bp = (const uint16_t *)c->B;
        uint16_t *cp = (uint16_t *)c->C;
        for (int64_t bi = b0; bi < b1; ++bi)
            rt_gemm_f16_range(ap + bi * c->mk, bp + bi * c->kn, cp + bi * c->mn,
                              c->M, c->N, c->K, c->trans_a, c->trans_b, 0, c->M);
    } else {
        const uint16_t *ap = (const uint16_t *)c->A;
        const uint16_t *bp = (const uint16_t *)c->B;
        uint16_t *cp = (uint16_t *)c->C;
/* CR1-W1 begin */
        RtBf16GemmScratch *scratch = NULL;
#if RT_CPU_HAS_AVX512_BF16
        if (c->scratch) scratch = &c->scratch[tid];
#endif
        for (int64_t bi = b0; bi < b1; ++bi)
            rt_gemm_bf16_range(ap + bi * c->mk, bp + bi * c->kn, cp + bi * c->mn,
                               c->M, c->N, c->K, c->trans_a, c->trans_b, 0, c->M, scratch);
/* CR1-W1 end */
    }
}

static bool rt_op_bmm(RtState *st, const RtSlot *a, const RtSlot *b,
                      int64_t B, int64_t M, int64_t N, int64_t K, bool trans_a, bool trans_b,
                      uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (a && a->is_cuda) || (b && b->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!a || !b || a->dtype != b->dtype ||
        (a->dtype != DT_F32 && a->dtype != DT_F64 && a->dtype != DT_F16 && a->dtype != DT_BF16))
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "bmm requires matching f32/f64/f16/bf16");
    int64_t mk = 0, bmk = 0, kn = 0, bkn = 0, mn = 0, bmn = 0;
    if (B < 0 || M < 0 || N < 0 || K < 0 ||
        __builtin_mul_overflow(M, K, &mk) || __builtin_mul_overflow(B, mk, &bmk) ||
        __builtin_mul_overflow(K, N, &kn) || __builtin_mul_overflow(B, kn, &bkn) ||
        __builtin_mul_overflow(M, N, &mn) || __builtin_mul_overflow(B, mn, &bmn) ||
        a->numel < bmk || b->numel < bkn)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "bmm shape mismatch");
/* CR1-W1 begin */
    bool need_zero = (bmn == 0 || K == 0) || (a->dtype != DT_F32 && !(RT_CPU_HAS_AVX512_BF16 && a->dtype == DT_BF16));
/* CR1-W1 end */
    int slot = rt_alloc_slot_ex(st, a->dtype, bmn, need_zero, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (bmn == 0 || K == 0) return true;
    if (B == 1) {
        /* A single batch is a plain GEMM; reuse its GEMV, row or column sharding. */
/* CR1-W1 begin */
        if (!rt_gemm_dispatch(st, a->dtype, a->host_ptr, b->host_ptr, out->host_ptr, M, N, K, trans_a, trans_b))
            return rt_bf16_gemm_oom(st, slot, out_h, errcode, errbuf, errsz);
        return true;
    }
    bool parallel = (double)B * (double)M * (double)N * (double)K >= RT_GEMM_POOL_MIN_WORK;
    if (parallel || (RT_CPU_HAS_AVX512_BF16 && a->dtype == DT_BF16)) {
        RtBmmPoolCtx bctx = {
            a->dtype, a->host_ptr, b->host_ptr, out->host_ptr,
            B, M, N, K, mk, kn, mn, trans_a, trans_b, NULL
        };
        int max_t = !parallel ? 1 : B < RT_POOL_MAX_THREADS ? (int)B : RT_POOL_MAX_THREADS;
#if RT_CPU_HAS_AVX512_BF16
        bool ws_owned = false;
        if (a->dtype == DT_BF16 && M > 1) {
            bctx.scratch = rt_bf16_acquire_gemm_scratch(st, max_t, &ws_owned);
            if (!bctx.scratch) return rt_bf16_gemm_oom(st, slot, out_h, errcode, errbuf, errsz);
        }
#endif
        rt_pool_run(&st->pool, max_t, rt_bmm_pool_task, &bctx);
#if RT_CPU_HAS_AVX512_BF16
        if (bctx.scratch) rt_bf16_ws_release(st, bctx.scratch, ws_owned);
#endif
/* CR1-W1 end */
    } else if (a->dtype == DT_F32) {
        const float *ap = (const float *)a->host_ptr;
        const float *bp = (const float *)b->host_ptr;
        float *cp = (float *)out->host_ptr;
        if (M == 1) {
            for (int64_t bi = 0; bi < B; ++bi)
                rt_gemv_f32_nrange(ap + bi * mk, bp + bi * kn, cp + bi * mn, N, K, trans_b, 0, N);
        } else {
            for (int64_t bi = 0; bi < B; ++bi)
                rt_gemm_f32(ap + bi * mk, bp + bi * kn, cp + bi * mn, M, N, K, trans_a, trans_b);
        }
    } else if (a->dtype == DT_F64) {
        const double *ap = (const double *)a->host_ptr;
        const double *bp = (const double *)b->host_ptr;
        double *cp = (double *)out->host_ptr;
        for (int64_t bi = 0; bi < B; ++bi)
            rt_gemm_f64(ap + bi * mk, bp + bi * kn, cp + bi * mn, M, N, K, trans_a, trans_b);
    } else if (a->dtype == DT_F16) {
        const uint16_t *ap = (const uint16_t *)a->host_ptr;
        const uint16_t *bp = (const uint16_t *)b->host_ptr;
        uint16_t *cp = (uint16_t *)out->host_ptr;
        for (int64_t bi = 0; bi < B; ++bi)
            rt_gemm_f16_range(ap + bi * mk, bp + bi * kn, cp + bi * mn, M, N, K, trans_a, trans_b, 0, M);
    } else {
        const uint16_t *ap = (const uint16_t *)a->host_ptr;
        const uint16_t *bp = (const uint16_t *)b->host_ptr;
        uint16_t *cp = (uint16_t *)out->host_ptr;
/* CR1-W1 begin */
        for (int64_t bi = 0; bi < B; ++bi)
            rt_gemm_bf16_range(ap + bi * mk, bp + bi * kn, cp + bi * mn, M, N, K, trans_a, trans_b, 0, M, NULL);
/* CR1-W1 end */
    }
    return true;
}

static inline float rt_bmm_ex_load16(const uint16_t *p, RtDtype dt, int64_t idx) {
    return (dt == DT_BF16) ? rt_bf16_to_f32(p[idx]) : rt_f16_to_f32(p[idx]);
}

static inline void rt_bmm_ex_store(void *out, RtDtype dt, int64_t idx, float v) {
    if (dt == DT_F32) ((float *)out)[idx] = v;
    else if (dt == DT_BF16) ((uint16_t *)out)[idx] = rt_f32_to_bf16(v);
    else ((uint16_t *)out)[idx] = rt_f32_to_f16(v);
}

static void rt_bmm_ex_gemm_rows(const uint16_t *ap, RtDtype a_dt,
                                const uint16_t *bp, RtDtype b_dt,
                                void *cp, RtDtype out_dt, int64_t c_base,
                                int64_t M, int64_t N, int64_t K,
                                bool trans_a, bool trans_b, float alpha,
                                int64_t r0, int64_t r1) {
    for (int64_t i = r0; i < r1; ++i) {
        for (int64_t j = 0; j < N; ++j) {
            float acc = 0.0f;
            for (int64_t p = 0; p < K; ++p) {
                float av = rt_bmm_ex_load16(ap, a_dt, trans_a ? (p * M + i) : (i * K + p));
                float bv = rt_bmm_ex_load16(bp, b_dt, trans_b ? (j * K + p) : (p * N + j));
                acc += av * bv;
            }
            rt_bmm_ex_store(cp, out_dt, c_base + i * N + j, alpha * acc);
        }
    }
}

typedef struct {
    RtDtype a_dt, b_dt, out_dt;
    const uint16_t *A;
    const uint16_t *B;
    void *C;
    int64_t B_cnt, M, N, K;
    int64_t mk, kn, mn;
    bool trans_a, trans_b;
    float alpha;
    bool shard_rows;
} RtBmmExPoolCtx;

static void rt_bmm_ex_pool_task(void *ctx, int tid, int nthreads) {
    RtBmmExPoolCtx *c = (RtBmmExPoolCtx *)ctx;
    if (c->shard_rows) {
        int64_t base = c->M / nthreads;
        int64_t rem = c->M % nthreads;
        int64_t r0 = (int64_t)tid * base + (tid < rem ? tid : rem);
        int64_t r1 = r0 + base + (tid < rem ? 1 : 0);
        rt_bmm_ex_gemm_rows(c->A, c->a_dt, c->B, c->b_dt, c->C, c->out_dt, 0,
                            c->M, c->N, c->K, c->trans_a, c->trans_b, c->alpha, r0, r1);
        return;
    }
    int64_t base = c->B_cnt / nthreads;
    int64_t rem = c->B_cnt % nthreads;
    int64_t b0 = (int64_t)tid * base + (tid < rem ? tid : rem);
    int64_t b1 = b0 + base + (tid < rem ? 1 : 0);
    for (int64_t bi = b0; bi < b1; ++bi) {
        rt_bmm_ex_gemm_rows(c->A + bi * c->mk, c->a_dt, c->B + bi * c->kn, c->b_dt,
                            c->C, c->out_dt, bi * c->mn,
                            c->M, c->N, c->K, c->trans_a, c->trans_b, c->alpha, 0, c->M);
    }
}

/* Parse BMM_EX geometry and optional paired transposes/alpha for both wire paths. */
static inline bool rt_bmm_ex_parse(char **toks, int ntoks, int64_t dims[6], RtDtype *dt, AlienArg *alpha) {
    if (ntoks != 8 && ntoks != 9 && ntoks != 10 && ntoks != 11) return false;
    for (int i = 0; i < 4; ++i) {
        if (!rt_parse_i64(toks[3 + i], &dims[i])) return false;
    }
    int dtype_idx = 7;
    dims[4] = dims[5] = 0;
    if (ntoks >= 10) {
        if (!rt_parse_i64(toks[7], &dims[4]) || !rt_parse_i64(toks[8], &dims[5])) return false;
        dtype_idx = 9;
    }
    return rt_parse_dtype(toks[dtype_idx], dt) &&
           rt_parse_scalar_val(DT_F32, ntoks > dtype_idx + 1 ? toks[dtype_idx + 1] : "1", alpha);
}

/* Clean numerical CPU fallback for BMM_EX: row-major C[B,M,N] = alpha * op(A) @ op(B)
 * with BF16/F16 inputs, exact IEEE FP32 accumulation, and F32/BF16/F16 output. */
static bool rt_op_bmm_ex(RtState *st, const RtSlot *a, const RtSlot *b,
                         int64_t B, int64_t M, int64_t N, int64_t K,
                         bool trans_a, bool trans_b, RtDtype out_dt, float alpha,
                         uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (a && a->is_cuda) || (b && b->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!a || !b)
        return rt_op_err(errcode, errbuf, errsz, "ERR_STALE_HANDLE", "stale handle");
    if ((a->dtype != DT_BF16 && a->dtype != DT_F16) ||
        (b->dtype != DT_BF16 && b->dtype != DT_F16))
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "bmm_ex requires bf16 or f16 inputs");
    if (out_dt != DT_F32 && out_dt != DT_BF16 && out_dt != DT_F16)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "bmm_ex output dtype must be f32, bf16, or f16");
    if (!isfinite(alpha))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "bmm_ex alpha must be finite");
    int64_t mk = 0, bmk = 0, kn = 0, bkn = 0, mn = 0, bmn = 0;
    size_t out_bytes = 0;
    if (B < 0 || M < 0 || N < 0 || K < 0 ||
        B > INT_MAX || M > INT_MAX || N > INT_MAX || K > INT_MAX ||
        __builtin_mul_overflow(M, K, &mk) || __builtin_mul_overflow(B, mk, &bmk) ||
        __builtin_mul_overflow(K, N, &kn) || __builtin_mul_overflow(B, kn, &bkn) ||
        __builtin_mul_overflow(M, N, &mn) || __builtin_mul_overflow(B, mn, &bmn) ||
        a->numel < bmk || b->numel < bkn ||
        __builtin_mul_overflow((size_t)bmn, rt_dtype_size(out_dt), &out_bytes) ||
        out_bytes > RT_MAX_SLOT_BYTES)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "bmm_ex shape mismatch");
    if ((bmk > 0 && !a->host_ptr) || (bkn > 0 && !b->host_ptr))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "bmm_ex requires host-backed input slots");

    /* BLAS rule: empty K or alpha == 0 yields exact zero without reading A/B (no 0 * NaN). */
    bool zero_out = (bmn == 0 || K == 0 || alpha == 0.0f);
    int slot = rt_alloc_slot_ex(st, out_dt, bmn, zero_out, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    if (zero_out) return true;

    RtSlot *out = &st->slots[slot];
    const uint16_t *ap = (const uint16_t *)a->host_ptr;
    const uint16_t *bp = (const uint16_t *)b->host_ptr;
    bool parallel = (double)B * (double)M * (double)N * (double)K >= RT_GEMM_POOL_MIN_WORK;
    if (parallel && (B > 1 || M > 1)) {
        bool shard_rows = (B == 1);
        int64_t units = shard_rows ? M : B;
        int max_t = units < RT_POOL_MAX_THREADS ? (int)units : RT_POOL_MAX_THREADS;
        RtBmmExPoolCtx bctx = {
            a->dtype, b->dtype, out_dt, ap, bp, out->host_ptr,
            B, M, N, K, mk, kn, mn, trans_a, trans_b, alpha, shard_rows
        };
        rt_pool_run(&st->pool, max_t, rt_bmm_ex_pool_task, &bctx);
    } else {
        for (int64_t bi = 0; bi < B; ++bi) {
            rt_bmm_ex_gemm_rows(ap + bi * mk, a->dtype, bp + bi * kn, b->dtype,
                                out->host_ptr, out_dt, bi * mn,
                                M, N, K, trans_a, trans_b, alpha, 0, M);
        }
    }
    return true;
}

/* 10. Reduce axis */
/* Chunk height target (128 KiB) so short-row strips stay in L2/L1-dTLB regardless of axis_len;
 * medium-width strips (49..96 f32 / 25..48 f64) cap at 1 MiB and switch to streaming row-wise above it. */
#define RT_RMAX_STRIP_CHUNK_BYTES ((uint64_t)128u << 10)
#define RT_RMAX_MEDIUM_MAX_BYTES  ((uint64_t)1u << 20)
#if defined(__AVX512F__)
static inline __mmask16 rt_ops_m16(int64_t rem) {
    return rem >= 16 ? (__mmask16)0xFFFFu : (__mmask16)((1u << rem) - 1u);
}

static inline __mmask8 rt_ops_m8(int64_t rem) {
    return rem >= 8 ? (__mmask8)0xFFu : (__mmask8)((1u << rem) - 1u);
}

static inline __mmask16 rt_ops_nan_mask_ps512(__m512 v, __m512i vabs, __m512i vinf) {
#if defined(__AVX512DQ__)
    (void)vabs;
    (void)vinf;
    return _mm512_fpclass_ps_mask(v, 0x81);
#else
    return _mm512_cmpgt_epi32_mask(_mm512_and_si512(_mm512_castps_si512(v), vabs), vinf);
#endif
}

static inline __mmask8 rt_ops_nan_mask_pd512(__m512d v, __m512i vabs, __m512i vinf) {
#if defined(__AVX512DQ__)
    (void)vabs;
    (void)vinf;
    return _mm512_fpclass_pd_mask(v, 0x81);
#else
    return _mm512_cmpgt_epi64_mask(_mm512_and_si512(_mm512_castpd_si512(v), vabs), vinf);
#endif
}

/* Trap-free AVX-512F row max for f32: early-return 1..64 paths + 64-unrolled loop with unmasked
 * overlapping tail, screening NaNs via vfpclassps (DQ) or integer bit-screen (F-only) before vmaxps,
 * plus exact in-loop +0.0 > -0.0 tracking (zero rescan). */
static inline float rt_reduce_max_row_f32(const float * __restrict__ base, int64_t axis_len) {
    if (axis_len == 1) return base[0];
    const __m512 ninf = _mm512_set1_ps(-INFINITY);
    const __m512i vabs = _mm512_set1_epi32(0x7fffffff);
    const __m512i vinf = _mm512_set1_epi32(0x7f800000);
    const __m512i vz = _mm512_setzero_si512();
    if (axis_len <= 16) {
        __mmask16 km = rt_ops_m16(axis_len);
        __m512 v0 = (axis_len == 16) ? _mm512_loadu_ps(base) : _mm512_mask_loadu_ps(ninf, km, base);
        if (__builtin_expect(rt_ops_nan_mask_ps512(v0, vabs, vinf) != 0, 0)) return (float)NAN;
        float m = _mm512_reduce_max_ps(v0);
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) &&
            _mm512_mask_cmpeq_epi32_mask(km, _mm512_castps_si512(v0), vz) != 0)
            return 0.0f;
        return m;
    }
    if (axis_len <= 32) {
        __m512 v0 = _mm512_loadu_ps(base);
        __m512 v1 = (axis_len == 32) ? _mm512_loadu_ps(base + 16) : _mm512_loadu_ps(base + axis_len - 16);
        __mmask16 nm = (__mmask16)(rt_ops_nan_mask_ps512(v0, vabs, vinf) | rt_ops_nan_mask_ps512(v1, vabs, vinf));
        if (__builtin_expect(nm != 0, 0)) return (float)NAN;
        float m = _mm512_reduce_max_ps(_mm512_max_ps(v0, v1));
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) &&
            (_mm512_cmpeq_epi32_mask(_mm512_castps_si512(v0), vz) |
             _mm512_cmpeq_epi32_mask(_mm512_castps_si512(v1), vz)) != 0)
            return 0.0f;
        return m;
    }
    if (axis_len <= 48) {
        __m512 v0 = _mm512_loadu_ps(base);
        __m512 v1 = _mm512_loadu_ps(base + 16);
        __m512 v2 = _mm512_loadu_ps(base + axis_len - 16);
        __mmask16 nm = (__mmask16)(rt_ops_nan_mask_ps512(v0, vabs, vinf) |
                                   rt_ops_nan_mask_ps512(v1, vabs, vinf) |
                                   rt_ops_nan_mask_ps512(v2, vabs, vinf));
        if (__builtin_expect(nm != 0, 0)) return (float)NAN;
        float m = _mm512_reduce_max_ps(_mm512_max_ps(_mm512_max_ps(v0, v1), v2));
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) &&
            (_mm512_cmpeq_epi32_mask(_mm512_castps_si512(v0), vz) |
             _mm512_cmpeq_epi32_mask(_mm512_castps_si512(v1), vz) |
             _mm512_cmpeq_epi32_mask(_mm512_castps_si512(v2), vz)) != 0)
            return 0.0f;
        return m;
    }
    if (axis_len <= 64) {
        __m512 v0 = _mm512_loadu_ps(base);
        __m512 v1 = _mm512_loadu_ps(base + 16);
        __m512 v2 = _mm512_loadu_ps(base + 32);
        __m512 v3 = _mm512_loadu_ps(base + axis_len - 16);
        __mmask16 nm = (__mmask16)(rt_ops_nan_mask_ps512(v0, vabs, vinf) |
                                   rt_ops_nan_mask_ps512(v1, vabs, vinf) |
                                   rt_ops_nan_mask_ps512(v2, vabs, vinf) |
                                   rt_ops_nan_mask_ps512(v3, vabs, vinf));
        if (__builtin_expect(nm != 0, 0)) return (float)NAN;
        float m = _mm512_reduce_max_ps(_mm512_max_ps(_mm512_max_ps(v0, v1), _mm512_max_ps(v2, v3)));
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) &&
            (_mm512_cmpeq_epi32_mask(_mm512_castps_si512(v0), vz) |
             _mm512_cmpeq_epi32_mask(_mm512_castps_si512(v1), vz) |
             _mm512_cmpeq_epi32_mask(_mm512_castps_si512(v2), vz) |
             _mm512_cmpeq_epi32_mask(_mm512_castps_si512(v3), vz)) != 0)
            return 0.0f;
        return m;
    }
    __m512 vm0 = ninf, vm1 = ninf;
    __m512i pz0 = _mm512_set1_epi32(-1), pz1 = pz0;
    int64_t a = 0;
    for (; a + 64 <= axis_len; a += 64) {
        __m512 v0 = _mm512_loadu_ps(base + a);
        __m512 v1 = _mm512_loadu_ps(base + a + 16);
        __m512 v2 = _mm512_loadu_ps(base + a + 32);
        __m512 v3 = _mm512_loadu_ps(base + a + 48);
#if defined(__AVX512DQ__)
        __mmask16 nm = (__mmask16)(_mm512_fpclass_ps_mask(v0, 0x81) |
                                   _mm512_fpclass_ps_mask(v1, 0x81) |
                                   _mm512_fpclass_ps_mask(v2, 0x81) |
                                   _mm512_fpclass_ps_mask(v3, 0x81));
        if (__builtin_expect(nm != 0, 0)) return (float)NAN;
#else
        __m512i a0 = _mm512_and_si512(_mm512_castps_si512(v0), vabs);
        __m512i a1 = _mm512_and_si512(_mm512_castps_si512(v1), vabs);
        __m512i a2 = _mm512_and_si512(_mm512_castps_si512(v2), vabs);
        __m512i a3 = _mm512_and_si512(_mm512_castps_si512(v3), vabs);
        __m512i am = _mm512_max_epi32(_mm512_max_epi32(a0, a1), _mm512_max_epi32(a2, a3));
        if (__builtin_expect(_mm512_cmpgt_epi32_mask(am, vinf) != 0, 0)) return (float)NAN;
#endif
        pz0 = _mm512_min_epu32(pz0, _mm512_min_epu32(_mm512_castps_si512(v0), _mm512_castps_si512(v1)));
        pz1 = _mm512_min_epu32(pz1, _mm512_min_epu32(_mm512_castps_si512(v2), _mm512_castps_si512(v3)));
        vm0 = _mm512_max_ps(vm0, _mm512_max_ps(v0, v1));
        vm1 = _mm512_max_ps(vm1, _mm512_max_ps(v2, v3));
    }
    int64_t rem = axis_len - a;
    if (rem > 0) {
        const float *p = base + a;
        if (rem <= 16) {
            __m512 v0 = _mm512_loadu_ps(base + axis_len - 16);
            if (__builtin_expect(rt_ops_nan_mask_ps512(v0, vabs, vinf) != 0, 0)) return (float)NAN;
            pz0 = _mm512_min_epu32(pz0, _mm512_castps_si512(v0));
            vm0 = _mm512_max_ps(vm0, v0);
        } else if (rem <= 32) {
            __m512 v0 = _mm512_loadu_ps(p);
            __m512 v1 = _mm512_loadu_ps(base + axis_len - 16);
            __mmask16 nm = (__mmask16)(rt_ops_nan_mask_ps512(v0, vabs, vinf) | rt_ops_nan_mask_ps512(v1, vabs, vinf));
            if (__builtin_expect(nm != 0, 0)) return (float)NAN;
            pz0 = _mm512_min_epu32(pz0, _mm512_min_epu32(_mm512_castps_si512(v0), _mm512_castps_si512(v1)));
            vm0 = _mm512_max_ps(vm0, v0);
            vm1 = _mm512_max_ps(vm1, v1);
        } else if (rem <= 48) {
            __m512 v0 = _mm512_loadu_ps(p);
            __m512 v1 = _mm512_loadu_ps(p + 16);
            __m512 v2 = _mm512_loadu_ps(base + axis_len - 16);
            __mmask16 nm = (__mmask16)(rt_ops_nan_mask_ps512(v0, vabs, vinf) |
                                       rt_ops_nan_mask_ps512(v1, vabs, vinf) |
                                       rt_ops_nan_mask_ps512(v2, vabs, vinf));
            if (__builtin_expect(nm != 0, 0)) return (float)NAN;
            pz0 = _mm512_min_epu32(pz0, _mm512_min_epu32(_mm512_castps_si512(v0), _mm512_castps_si512(v1)));
            pz1 = _mm512_min_epu32(pz1, _mm512_castps_si512(v2));
            vm0 = _mm512_max_ps(vm0, _mm512_max_ps(v0, v1));
            vm1 = _mm512_max_ps(vm1, v2);
        } else {
            __m512 v0 = _mm512_loadu_ps(p);
            __m512 v1 = _mm512_loadu_ps(p + 16);
            __m512 v2 = _mm512_loadu_ps(p + 32);
            __m512 v3 = _mm512_loadu_ps(base + axis_len - 16);
            __mmask16 nm = (__mmask16)(rt_ops_nan_mask_ps512(v0, vabs, vinf) |
                                       rt_ops_nan_mask_ps512(v1, vabs, vinf) |
                                       rt_ops_nan_mask_ps512(v2, vabs, vinf) |
                                       rt_ops_nan_mask_ps512(v3, vabs, vinf));
            if (__builtin_expect(nm != 0, 0)) return (float)NAN;
            pz0 = _mm512_min_epu32(pz0, _mm512_min_epu32(_mm512_castps_si512(v0), _mm512_castps_si512(v1)));
            pz1 = _mm512_min_epu32(pz1, _mm512_min_epu32(_mm512_castps_si512(v2), _mm512_castps_si512(v3)));
            vm0 = _mm512_max_ps(vm0, _mm512_max_ps(v0, v1));
            vm1 = _mm512_max_ps(vm1, _mm512_max_ps(v2, v3));
        }
    }
    float m = _mm512_reduce_max_ps(_mm512_max_ps(vm0, vm1));
    if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) &&
        _mm512_cmpeq_epi32_mask(_mm512_min_epu32(pz0, pz1), vz) != 0)
        return 0.0f;
    return m;
}

/* Trap-free AVX-512F row max for f64 via branchless integer order keys (kmax/kmin) with unrolled 1..32 remainder. */
static inline double rt_reduce_max_row_f64(const double * __restrict__ base, int64_t axis_len) {
    if (axis_len == 1) return base[0];
    const __m512i v7fff = _mm512_set1_epi64(INT64_C(0x7fffffffffffffff));
    const __m512i vinf = _mm512_set1_epi64(INT64_C(0x7ff0000000000000));
    const __m512i vninf_k = _mm512_set1_epi64((int64_t)UINT64_C(0x800fffffffffffff));
    const __m512i vninf_u = _mm512_set1_epi64((int64_t)UINT64_C(0xfff0000000000000));
    __m512i kmx0 = vninf_k, kmx1 = vninf_k, kmn0 = vinf, kmn1 = vinf;
    int64_t a = 0;
    if (axis_len > 32) {
        for (; a + 32 <= axis_len; a += 32) {
            __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + a)), v7fff);
            __m512i k1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + a + 8)), v7fff);
            __m512i k2 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + a + 16)), v7fff);
            __m512i k3 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + a + 24)), v7fff);
            kmx0 = _mm512_max_epi64(kmx0, _mm512_max_epi64(k0, k1));
            kmx1 = _mm512_max_epi64(kmx1, _mm512_max_epi64(k2, k3));
            kmn0 = _mm512_min_epi64(kmn0, _mm512_min_epi64(k0, k1));
            kmn1 = _mm512_min_epi64(kmn1, _mm512_min_epi64(k2, k3));
        }
    }
    int64_t rem = axis_len - a;
    if (rem > 0) {
        const double *p = base + a;
        if (rem <= 8) {
            __m512i v0 = (rem == 8) ? _mm512_loadu_si512((const void *)p)
                                    : _mm512_mask_loadu_epi64(vninf_u, rt_ops_m8(rem), p);
            __m512i k0 = rt_ops_f64_key512(v0, v7fff);
            kmx0 = (a == 0) ? k0 : _mm512_max_epi64(kmx0, k0);
            kmn0 = (a == 0) ? k0 : _mm512_min_epi64(kmn0, k0);
        } else if (rem <= 16) {
            __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)p), v7fff);
            __m512i v1 = (rem == 16) ? _mm512_loadu_si512((const void *)(p + 8))
                                     : _mm512_mask_loadu_epi64(vninf_u, rt_ops_m8(rem - 8), p + 8);
            __m512i k1 = rt_ops_f64_key512(v1, v7fff);
            kmx0 = (a == 0) ? k0 : _mm512_max_epi64(kmx0, k0);
            kmx1 = (a == 0) ? k1 : _mm512_max_epi64(kmx1, k1);
            kmn0 = (a == 0) ? k0 : _mm512_min_epi64(kmn0, k0);
            kmn1 = (a == 0) ? k1 : _mm512_min_epi64(kmn1, k1);
        } else if (rem <= 24) {
            __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)p), v7fff);
            __m512i k1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(p + 8)), v7fff);
            __m512i v2 = (rem == 24) ? _mm512_loadu_si512((const void *)(p + 16))
                                     : _mm512_mask_loadu_epi64(vninf_u, rt_ops_m8(rem - 16), p + 16);
            __m512i k2 = rt_ops_f64_key512(v2, v7fff);
            __m512i mx01 = _mm512_max_epi64(k0, k1), mn01 = _mm512_min_epi64(k0, k1);
            kmx0 = (a == 0) ? mx01 : _mm512_max_epi64(kmx0, mx01);
            kmx1 = (a == 0) ? k2 : _mm512_max_epi64(kmx1, k2);
            kmn0 = (a == 0) ? mn01 : _mm512_min_epi64(kmn0, mn01);
            kmn1 = (a == 0) ? k2 : _mm512_min_epi64(kmn1, k2);
        } else {
            __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)p), v7fff);
            __m512i k1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(p + 8)), v7fff);
            __m512i k2 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(p + 16)), v7fff);
            __m512i v3 = (rem == 32) ? _mm512_loadu_si512((const void *)(p + 24))
                                     : _mm512_mask_loadu_epi64(vninf_u, rt_ops_m8(rem - 24), p + 24);
            __m512i k3 = rt_ops_f64_key512(v3, v7fff);
            __m512i mx01 = _mm512_max_epi64(k0, k1), mx23 = _mm512_max_epi64(k2, k3);
            __m512i mn01 = _mm512_min_epi64(k0, k1), mn23 = _mm512_min_epi64(k2, k3);
            kmx0 = (a == 0) ? mx01 : _mm512_max_epi64(kmx0, mx01);
            kmx1 = (a == 0) ? mx23 : _mm512_max_epi64(kmx1, mx23);
            kmn0 = (a == 0) ? mn01 : _mm512_min_epi64(kmn0, mn01);
            kmn1 = (a == 0) ? mn23 : _mm512_min_epi64(kmn1, mn23);
        }
    }
    __m512i kmax = (a == 0 && rem <= 8) ? kmx0 : _mm512_max_epi64(kmx0, kmx1);
    __m512i kmin = (a == 0 && rem <= 8) ? kmn0 : _mm512_min_epi64(kmn0, kmn1);
    if (__builtin_expect((_mm512_cmpgt_epi64_mask(kmax, vinf) |
                          _mm512_cmplt_epi64_mask(kmin, vninf_k)) != 0, 0))
        return (double)NAN;
    return rt_f64_from_bits(rt_f64_unkey(_mm512_reduce_max_epi64(kmax)));
}

/* Trap-free AVX-512F inner > 1 reduce max for f32: single-pass register-resident up to inner <= 64,
 * and 4x-unrolled two-phase NaN-screened vmaxps + same-pass masked tail for inner > 64. */
static inline void rt_reduce_max_inner_f32(float * __restrict__ dst, const float * __restrict__ base,
                                           int64_t axis_len, int64_t inner) {
    if (axis_len == 1) {
        memcpy(dst, base, (size_t)inner * sizeof(float));
        return;
    }
    const __m512i v7fff = _mm512_set1_epi32(0x7fffffff);
    const __m512i vinf = _mm512_set1_epi32(0x7f800000);
    const __m512i vninf_k = _mm512_set1_epi32((int)0x807fffffu);
    const __m512i vninf_u = _mm512_set1_epi32((int)0xff800000u);
    const __m512i vqnan = _mm512_set1_epi32(0x7fc00000);
    if (inner <= 16) {
        __mmask16 km = rt_ops_m16(inner);
        __m512i k0 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km, base), v7fff);
        __m512i kmax = k0, kmin = k0;
        for (int64_t a = 1; a < axis_len; ++a) {
            __m512i ks = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km, base + a * inner), v7fff);
            kmax = _mm512_max_epi32(kmax, ks);
            kmin = _mm512_min_epi32(kmin, ks);
        }
        __mmask16 nm = _mm512_cmpgt_epi32_mask(kmax, vinf) | _mm512_cmplt_epi32_mask(kmin, vninf_k);
        __m512i out = _mm512_mask_mov_epi32(rt_ops_f32_key512(kmax, v7fff), nm, vqnan);
        _mm512_mask_storeu_epi32(dst, km, out);
        return;
    }
    if (inner <= 32) {
        __mmask16 km1 = rt_ops_m16(inner - 16);
        __m512i k0 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)base), v7fff);
        __m512i k1 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km1, base + 16), v7fff);
        __m512i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1;
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m512i s0 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)src), v7fff);
            __m512i s1 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km1, src + 16), v7fff);
            kmx0 = _mm512_max_epi32(kmx0, s0); kmn0 = _mm512_min_epi32(kmn0, s0);
            kmx1 = _mm512_max_epi32(kmx1, s1); kmn1 = _mm512_min_epi32(kmn1, s1);
        }
        __mmask16 nm0 = _mm512_cmpgt_epi32_mask(kmx0, vinf) | _mm512_cmplt_epi32_mask(kmn0, vninf_k);
        __mmask16 nm1 = _mm512_cmpgt_epi32_mask(kmx1, vinf) | _mm512_cmplt_epi32_mask(kmn1, vninf_k);
        _mm512_storeu_si512((void *)dst, _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx0, v7fff), nm0, vqnan));
        _mm512_mask_storeu_epi32(dst + 16, km1, _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx1, v7fff), nm1, vqnan));
        return;
    }
    if (inner <= 48) {
        __mmask16 km2 = rt_ops_m16(inner - 32);
        __m512i k0 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)base), v7fff);
        __m512i k1 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(base + 16)), v7fff);
        __m512i k2 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km2, base + 32), v7fff);
        __m512i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1, kmx2 = k2, kmn2 = k2;
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m512i s0 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)src), v7fff);
            __m512i s1 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(src + 16)), v7fff);
            __m512i s2 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km2, src + 32), v7fff);
            kmx0 = _mm512_max_epi32(kmx0, s0); kmn0 = _mm512_min_epi32(kmn0, s0);
            kmx1 = _mm512_max_epi32(kmx1, s1); kmn1 = _mm512_min_epi32(kmn1, s1);
            kmx2 = _mm512_max_epi32(kmx2, s2); kmn2 = _mm512_min_epi32(kmn2, s2);
        }
        __mmask16 nm0 = _mm512_cmpgt_epi32_mask(kmx0, vinf) | _mm512_cmplt_epi32_mask(kmn0, vninf_k);
        __mmask16 nm1 = _mm512_cmpgt_epi32_mask(kmx1, vinf) | _mm512_cmplt_epi32_mask(kmn1, vninf_k);
        __mmask16 nm2 = _mm512_cmpgt_epi32_mask(kmx2, vinf) | _mm512_cmplt_epi32_mask(kmn2, vninf_k);
        _mm512_storeu_si512((void *)dst, _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx0, v7fff), nm0, vqnan));
        _mm512_storeu_si512((void *)(dst + 16), _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx1, v7fff), nm1, vqnan));
        _mm512_mask_storeu_epi32(dst + 32, km2, _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx2, v7fff), nm2, vqnan));
        return;
    }
    if (inner <= 64) {
        __mmask16 km3 = rt_ops_m16(inner - 48);
        __m512i k0 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)base), v7fff);
        __m512i k1 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(base + 16)), v7fff);
        __m512i k2 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(base + 32)), v7fff);
        __m512i k3 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km3, base + 48), v7fff);
        __m512i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1, kmx2 = k2, kmn2 = k2, kmx3 = k3, kmn3 = k3;
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m512i s0 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)src), v7fff);
            __m512i s1 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(src + 16)), v7fff);
            __m512i s2 = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(src + 32)), v7fff);
            __m512i s3 = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, km3, src + 48), v7fff);
            kmx0 = _mm512_max_epi32(kmx0, s0); kmn0 = _mm512_min_epi32(kmn0, s0);
            kmx1 = _mm512_max_epi32(kmx1, s1); kmn1 = _mm512_min_epi32(kmn1, s1);
            kmx2 = _mm512_max_epi32(kmx2, s2); kmn2 = _mm512_min_epi32(kmn2, s2);
            kmx3 = _mm512_max_epi32(kmx3, s3); kmn3 = _mm512_min_epi32(kmn3, s3);
        }
        __mmask16 nm0 = _mm512_cmpgt_epi32_mask(kmx0, vinf) | _mm512_cmplt_epi32_mask(kmn0, vninf_k);
        __mmask16 nm1 = _mm512_cmpgt_epi32_mask(kmx1, vinf) | _mm512_cmplt_epi32_mask(kmn1, vninf_k);
        __mmask16 nm2 = _mm512_cmpgt_epi32_mask(kmx2, vinf) | _mm512_cmplt_epi32_mask(kmn2, vninf_k);
        __mmask16 nm3 = _mm512_cmpgt_epi32_mask(kmx3, vinf) | _mm512_cmplt_epi32_mask(kmn3, vninf_k);
        _mm512_storeu_si512((void *)dst, _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx0, v7fff), nm0, vqnan));
        _mm512_storeu_si512((void *)(dst + 16), _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx1, v7fff), nm1, vqnan));
        _mm512_storeu_si512((void *)(dst + 32), _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx2, v7fff), nm2, vqnan));
        _mm512_mask_storeu_epi32(dst + 48, km3, _mm512_mask_mov_epi32(rt_ops_f32_key512(kmx3, v7fff), nm3, vqnan));
        return;
    }
    int64_t full = inner & ~INT64_C(15);
    bool has_tail = (full < inner);
    __mmask16 kmt = has_tail ? rt_ops_m16(inner - full) : (__mmask16)0;
    int64_t nan_a = -1, nan_i = 0;
    for (int64_t i = 0; i < full; i += 16) {
        __m512 v0 = _mm512_loadu_ps(base + i);
        if (__builtin_expect(rt_ops_nan_mask_ps512(v0, v7fff, vinf) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm512_storeu_ps(dst + i, v0);
    }
    if (__builtin_expect(nan_a < 0, 1) && has_tail) {
        __m512 vt = _mm512_maskz_loadu_ps(kmt, base + full);
        if (__builtin_expect(rt_ops_nan_mask_ps512(vt, v7fff, vinf) != 0, 0)) {
            nan_a = 0; nan_i = full;
        } else {
            _mm512_mask_storeu_ps(dst + full, kmt, vt);
        }
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            int64_t i = 0;
            for (; i + 64 <= full; i += 64) {
                __m512 s0 = _mm512_loadu_ps(src + i);
                __m512 s1 = _mm512_loadu_ps(src + i + 16);
                __m512 s2 = _mm512_loadu_ps(src + i + 32);
                __m512 s3 = _mm512_loadu_ps(src + i + 48);
#if defined(__AVX512DQ__)
                __mmask16 nm = (__mmask16)(_mm512_fpclass_ps_mask(s0, 0x81) |
                                           _mm512_fpclass_ps_mask(s1, 0x81) |
                                           _mm512_fpclass_ps_mask(s2, 0x81) |
                                           _mm512_fpclass_ps_mask(s3, 0x81));
#else
                __m512i mx = _mm512_max_epi32(
                    _mm512_max_epi32(_mm512_and_si512(_mm512_castps_si512(s0), v7fff),
                                     _mm512_and_si512(_mm512_castps_si512(s1), v7fff)),
                    _mm512_max_epi32(_mm512_and_si512(_mm512_castps_si512(s2), v7fff),
                                     _mm512_and_si512(_mm512_castps_si512(s3), v7fff)));
                __mmask16 nm = _mm512_cmpgt_epi32_mask(mx, vinf);
#endif
                if (__builtin_expect(nm != 0, 0)) { nan_a = a; nan_i = i; goto f32_avx512_nan_fb; }
                __asm__("" : "+v"(s0), "+v"(s1), "+v"(s2), "+v"(s3));
                __m512 d0 = _mm512_loadu_ps(dst + i), d1 = _mm512_loadu_ps(dst + i + 16);
                __m512 d2 = _mm512_loadu_ps(dst + i + 32), d3 = _mm512_loadu_ps(dst + i + 48);
                _mm512_storeu_si512((void *)(dst + i),
                    _mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(d0, s0)),
                                     _mm512_castps_si512(_mm512_max_ps(s0, d0))));
                _mm512_storeu_si512((void *)(dst + i + 16),
                    _mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(d1, s1)),
                                     _mm512_castps_si512(_mm512_max_ps(s1, d1))));
                _mm512_storeu_si512((void *)(dst + i + 32),
                    _mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(d2, s2)),
                                     _mm512_castps_si512(_mm512_max_ps(s2, d2))));
                _mm512_storeu_si512((void *)(dst + i + 48),
                    _mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(d3, s3)),
                                     _mm512_castps_si512(_mm512_max_ps(s3, d3))));
            }
            for (; i < full; i += 16) {
                __m512 s0 = _mm512_loadu_ps(src + i);
                if (__builtin_expect(rt_ops_nan_mask_ps512(s0, v7fff, vinf) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_avx512_nan_fb;
                }
                __asm__("" : "+v"(s0));
                __m512 d0 = _mm512_loadu_ps(dst + i);
                _mm512_storeu_si512((void *)(dst + i),
                    _mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(d0, s0)),
                                     _mm512_castps_si512(_mm512_max_ps(s0, d0))));
            }
            if (has_tail) {
                __m512 st = _mm512_maskz_loadu_ps(kmt, src + full);
                if (__builtin_expect(rt_ops_nan_mask_ps512(st, v7fff, vinf) != 0, 0)) {
                    nan_a = a; nan_i = full; goto f32_avx512_nan_fb;
                }
                __asm__("" : "+v"(st));
                __m512 dt = _mm512_maskz_loadu_ps(kmt, dst + full);
                _mm512_mask_storeu_epi32(dst + full, kmt,
                    _mm512_and_si512(_mm512_castps_si512(_mm512_max_ps(dt, st)),
                                     _mm512_castps_si512(_mm512_max_ps(st, dt))));
            }
        }
        return;
    }
f32_avx512_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; i += 16) {
        _mm512_storeu_si512((void *)(dst + i), rt_ops_f32_key512(_mm512_loadu_si512((const void *)(dst + i)), v7fff));
    }
    if (nan_a > 0 && has_tail) {
        __m512i kdt = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, kmt, dst + full), v7fff);
        _mm512_mask_storeu_epi32(dst + full, kmt, kdt);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; i += 16) {
            __m512i k = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(base + i)), v7fff);
            __mmask16 nm = _mm512_cmpgt_epi32_mask(k, vinf) | _mm512_cmplt_epi32_mask(k, vninf_k);
            _mm512_storeu_si512((void *)(dst + i), _mm512_mask_mov_epi32(k, nm, v7fff));
        }
        if (has_tail) {
            __m512i k = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, kmt, base + full), v7fff);
            __mmask16 nm = _mm512_cmpgt_epi32_mask(k, vinf) | _mm512_cmplt_epi32_mask(k, vninf_k);
            _mm512_mask_storeu_epi32(dst + full, kmt, _mm512_mask_mov_epi32(k, nm, v7fff));
        }
        nan_a = 1;
    } else {
        const float *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; i += 16) {
            __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
            __m512i ks = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(src + i)), v7fff);
            __mmask16 nm = _mm512_cmpgt_epi32_mask(ks, vinf) | _mm512_cmplt_epi32_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi32(ks, nm, v7fff);
            _mm512_storeu_si512((void *)(dst + i), _mm512_max_epi32(kd, ks));
        }
        if (has_tail) {
            __m512i kd = _mm512_mask_loadu_epi32(vninf_k, kmt, dst + full);
            __m512i ks = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, kmt, src + full), v7fff);
            __mmask16 nm = _mm512_cmpgt_epi32_mask(ks, vinf) | _mm512_cmplt_epi32_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi32(ks, nm, v7fff);
            _mm512_mask_storeu_epi32(dst + full, kmt, _mm512_max_epi32(kd, ks));
        }
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const float *src = base + a * inner;
        for (int64_t i = 0; i < full; i += 16) {
            __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
            __m512i ks = rt_ops_f32_key512(_mm512_loadu_si512((const void *)(src + i)), v7fff);
            __mmask16 nm = _mm512_cmpgt_epi32_mask(ks, vinf) | _mm512_cmplt_epi32_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi32(ks, nm, v7fff);
            _mm512_storeu_si512((void *)(dst + i), _mm512_max_epi32(kd, ks));
        }
        if (has_tail) {
            __m512i kd = _mm512_mask_loadu_epi32(vninf_k, kmt, dst + full);
            __m512i ks = rt_ops_f32_key512(_mm512_mask_loadu_epi32(vninf_u, kmt, src + full), v7fff);
            __mmask16 nm = _mm512_cmpgt_epi32_mask(ks, vinf) | _mm512_cmplt_epi32_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi32(ks, nm, v7fff);
            _mm512_mask_storeu_epi32(dst + full, kmt, _mm512_max_epi32(kd, ks));
        }
    }
    for (int64_t i = 0; i < full; i += 16) {
        __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
        __mmask16 nm = _mm512_cmpgt_epi32_mask(kd, vinf);
        _mm512_storeu_si512((void *)(dst + i), _mm512_mask_mov_epi32(rt_ops_f32_key512(kd, v7fff), nm, vqnan));
    }
    if (has_tail) {
        __m512i kd = _mm512_mask_loadu_epi32(vninf_k, kmt, dst + full);
        __mmask16 nm = _mm512_cmpgt_epi32_mask(kd, vinf);
        _mm512_mask_storeu_epi32(dst + full, kmt, _mm512_mask_mov_epi32(rt_ops_f32_key512(kd, v7fff), nm, vqnan));
    }
}

/* Trap-free AVX-512F inner > 1 reduce max for f64: single-pass register-resident up to inner <= 32,
 * and 4x-unrolled two-phase NaN-screened vmaxpd + same-pass masked tail for inner > 32. */
static inline void rt_reduce_max_inner_f64(double * __restrict__ dst, const double * __restrict__ base,
                                           int64_t axis_len, int64_t inner) {
    if (axis_len == 1) {
        memcpy(dst, base, (size_t)inner * sizeof(double));
        return;
    }
    const __m512i v7fff = _mm512_set1_epi64(INT64_C(0x7fffffffffffffff));
    const __m512i vinf = _mm512_set1_epi64(INT64_C(0x7ff0000000000000));
    const __m512i vninf_k = _mm512_set1_epi64((int64_t)UINT64_C(0x800fffffffffffff));
    const __m512i vninf_u = _mm512_set1_epi64((int64_t)UINT64_C(0xfff0000000000000));
    const __m512i vqnan = _mm512_set1_epi64(INT64_C(0x7ff8000000000000));
    if (inner <= 8) {
        __mmask8 km = rt_ops_m8(inner);
        __m512i k0 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km, base), v7fff);
        __m512i kmax = k0, kmin = k0;
        for (int64_t a = 1; a < axis_len; ++a) {
            __m512i ks = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km, base + a * inner), v7fff);
            kmax = _mm512_max_epi64(kmax, ks);
            kmin = _mm512_min_epi64(kmin, ks);
        }
        __mmask8 nm = _mm512_cmpgt_epi64_mask(kmax, vinf) | _mm512_cmplt_epi64_mask(kmin, vninf_k);
        _mm512_mask_storeu_epi64(dst, km, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmax, v7fff), nm, vqnan));
        return;
    }
    if (inner <= 16) {
        __mmask8 km1 = rt_ops_m8(inner - 8);
        __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)base), v7fff);
        __m512i k1 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km1, base + 8), v7fff);
        __m512i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1;
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            __m512i s0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)src), v7fff);
            __m512i s1 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km1, src + 8), v7fff);
            kmx0 = _mm512_max_epi64(kmx0, s0); kmn0 = _mm512_min_epi64(kmn0, s0);
            kmx1 = _mm512_max_epi64(kmx1, s1); kmn1 = _mm512_min_epi64(kmn1, s1);
        }
        __mmask8 nm0 = _mm512_cmpgt_epi64_mask(kmx0, vinf) | _mm512_cmplt_epi64_mask(kmn0, vninf_k);
        __mmask8 nm1 = _mm512_cmpgt_epi64_mask(kmx1, vinf) | _mm512_cmplt_epi64_mask(kmn1, vninf_k);
        _mm512_storeu_si512((void *)dst, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx0, v7fff), nm0, vqnan));
        _mm512_mask_storeu_epi64(dst + 8, km1, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx1, v7fff), nm1, vqnan));
        return;
    }
    if (inner <= 24) {
        __mmask8 km2 = rt_ops_m8(inner - 16);
        __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)base), v7fff);
        __m512i k1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + 8)), v7fff);
        __m512i k2 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km2, base + 16), v7fff);
        __m512i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1, kmx2 = k2, kmn2 = k2;
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            __m512i s0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)src), v7fff);
            __m512i s1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(src + 8)), v7fff);
            __m512i s2 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km2, src + 16), v7fff);
            kmx0 = _mm512_max_epi64(kmx0, s0); kmn0 = _mm512_min_epi64(kmn0, s0);
            kmx1 = _mm512_max_epi64(kmx1, s1); kmn1 = _mm512_min_epi64(kmn1, s1);
            kmx2 = _mm512_max_epi64(kmx2, s2); kmn2 = _mm512_min_epi64(kmn2, s2);
        }
        __mmask8 nm0 = _mm512_cmpgt_epi64_mask(kmx0, vinf) | _mm512_cmplt_epi64_mask(kmn0, vninf_k);
        __mmask8 nm1 = _mm512_cmpgt_epi64_mask(kmx1, vinf) | _mm512_cmplt_epi64_mask(kmn1, vninf_k);
        __mmask8 nm2 = _mm512_cmpgt_epi64_mask(kmx2, vinf) | _mm512_cmplt_epi64_mask(kmn2, vninf_k);
        _mm512_storeu_si512((void *)dst, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx0, v7fff), nm0, vqnan));
        _mm512_storeu_si512((void *)(dst + 8), _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx1, v7fff), nm1, vqnan));
        _mm512_mask_storeu_epi64(dst + 16, km2, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx2, v7fff), nm2, vqnan));
        return;
    }
    if (inner <= 32) {
        __mmask8 km3 = rt_ops_m8(inner - 24);
        __m512i k0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)base), v7fff);
        __m512i k1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + 8)), v7fff);
        __m512i k2 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + 16)), v7fff);
        __m512i k3 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km3, base + 24), v7fff);
        __m512i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1, kmx2 = k2, kmn2 = k2, kmx3 = k3, kmn3 = k3;
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            __m512i s0 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)src), v7fff);
            __m512i s1 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(src + 8)), v7fff);
            __m512i s2 = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(src + 16)), v7fff);
            __m512i s3 = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, km3, src + 24), v7fff);
            kmx0 = _mm512_max_epi64(kmx0, s0); kmn0 = _mm512_min_epi64(kmn0, s0);
            kmx1 = _mm512_max_epi64(kmx1, s1); kmn1 = _mm512_min_epi64(kmn1, s1);
            kmx2 = _mm512_max_epi64(kmx2, s2); kmn2 = _mm512_min_epi64(kmn2, s2);
            kmx3 = _mm512_max_epi64(kmx3, s3); kmn3 = _mm512_min_epi64(kmn3, s3);
        }
        __mmask8 nm0 = _mm512_cmpgt_epi64_mask(kmx0, vinf) | _mm512_cmplt_epi64_mask(kmn0, vninf_k);
        __mmask8 nm1 = _mm512_cmpgt_epi64_mask(kmx1, vinf) | _mm512_cmplt_epi64_mask(kmn1, vninf_k);
        __mmask8 nm2 = _mm512_cmpgt_epi64_mask(kmx2, vinf) | _mm512_cmplt_epi64_mask(kmn2, vninf_k);
        __mmask8 nm3 = _mm512_cmpgt_epi64_mask(kmx3, vinf) | _mm512_cmplt_epi64_mask(kmn3, vninf_k);
        _mm512_storeu_si512((void *)dst, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx0, v7fff), nm0, vqnan));
        _mm512_storeu_si512((void *)(dst + 8), _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx1, v7fff), nm1, vqnan));
        _mm512_storeu_si512((void *)(dst + 16), _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx2, v7fff), nm2, vqnan));
        _mm512_mask_storeu_epi64(dst + 24, km3, _mm512_mask_mov_epi64(rt_ops_f64_key512(kmx3, v7fff), nm3, vqnan));
        return;
    }
    int64_t full = inner & ~INT64_C(7);
    bool has_tail = (full < inner);
    __mmask8 kmt = has_tail ? rt_ops_m8(inner - full) : (__mmask8)0;
    int64_t nan_a = -1, nan_i = 0;
    for (int64_t i = 0; i < full; i += 8) {
        __m512d v0 = _mm512_loadu_pd(base + i);
        if (__builtin_expect(rt_ops_nan_mask_pd512(v0, v7fff, vinf) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm512_storeu_pd(dst + i, v0);
    }
    if (__builtin_expect(nan_a < 0, 1) && has_tail) {
        __m512d vt = _mm512_maskz_loadu_pd(kmt, base + full);
        if (__builtin_expect(rt_ops_nan_mask_pd512(vt, v7fff, vinf) != 0, 0)) {
            nan_a = 0; nan_i = full;
        } else {
            _mm512_mask_storeu_pd(dst + full, kmt, vt);
        }
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            int64_t i = 0;
            for (; i + 32 <= full; i += 32) {
                __m512d s0 = _mm512_loadu_pd(src + i);
                __m512d s1 = _mm512_loadu_pd(src + i + 8);
                __m512d s2 = _mm512_loadu_pd(src + i + 16);
                __m512d s3 = _mm512_loadu_pd(src + i + 24);
#if defined(__AVX512DQ__)
                __mmask8 nm = (__mmask8)(_mm512_fpclass_pd_mask(s0, 0x81) |
                                         _mm512_fpclass_pd_mask(s1, 0x81) |
                                         _mm512_fpclass_pd_mask(s2, 0x81) |
                                         _mm512_fpclass_pd_mask(s3, 0x81));
#else
                __m512i mx = _mm512_max_epi64(
                    _mm512_max_epi64(_mm512_and_si512(_mm512_castpd_si512(s0), v7fff),
                                     _mm512_and_si512(_mm512_castpd_si512(s1), v7fff)),
                    _mm512_max_epi64(_mm512_and_si512(_mm512_castpd_si512(s2), v7fff),
                                     _mm512_and_si512(_mm512_castpd_si512(s3), v7fff)));
                __mmask8 nm = _mm512_cmpgt_epi64_mask(mx, vinf);
#endif
                if (__builtin_expect(nm != 0, 0)) { nan_a = a; nan_i = i; goto f64_avx512_nan_fb; }
                __asm__("" : "+v"(s0), "+v"(s1), "+v"(s2), "+v"(s3));
                __m512d d0 = _mm512_loadu_pd(dst + i), d1 = _mm512_loadu_pd(dst + i + 8);
                __m512d d2 = _mm512_loadu_pd(dst + i + 16), d3 = _mm512_loadu_pd(dst + i + 24);
                _mm512_storeu_si512((void *)(dst + i),
                    _mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(d0, s0)),
                                     _mm512_castpd_si512(_mm512_max_pd(s0, d0))));
                _mm512_storeu_si512((void *)(dst + i + 8),
                    _mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(d1, s1)),
                                     _mm512_castpd_si512(_mm512_max_pd(s1, d1))));
                _mm512_storeu_si512((void *)(dst + i + 16),
                    _mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(d2, s2)),
                                     _mm512_castpd_si512(_mm512_max_pd(s2, d2))));
                _mm512_storeu_si512((void *)(dst + i + 24),
                    _mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(d3, s3)),
                                     _mm512_castpd_si512(_mm512_max_pd(s3, d3))));
            }
            for (; i < full; i += 8) {
                __m512d s0 = _mm512_loadu_pd(src + i);
                if (__builtin_expect(rt_ops_nan_mask_pd512(s0, v7fff, vinf) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_avx512_nan_fb;
                }
                __asm__("" : "+v"(s0));
                __m512d d0 = _mm512_loadu_pd(dst + i);
                _mm512_storeu_si512((void *)(dst + i),
                    _mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(d0, s0)),
                                     _mm512_castpd_si512(_mm512_max_pd(s0, d0))));
            }
            if (has_tail) {
                __m512d st = _mm512_maskz_loadu_pd(kmt, src + full);
                if (__builtin_expect(rt_ops_nan_mask_pd512(st, v7fff, vinf) != 0, 0)) {
                    nan_a = a; nan_i = full; goto f64_avx512_nan_fb;
                }
                __asm__("" : "+v"(st));
                __m512d dt = _mm512_maskz_loadu_pd(kmt, dst + full);
                _mm512_mask_storeu_epi64(dst + full, kmt,
                    _mm512_and_si512(_mm512_castpd_si512(_mm512_max_pd(dt, st)),
                                     _mm512_castpd_si512(_mm512_max_pd(st, dt))));
            }
        }
        return;
    }
f64_avx512_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; i += 8) {
        _mm512_storeu_si512((void *)(dst + i), rt_ops_f64_key512(_mm512_loadu_si512((const void *)(dst + i)), v7fff));
    }
    if (nan_a > 0 && has_tail) {
        __m512i kdt = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, kmt, dst + full), v7fff);
        _mm512_mask_storeu_epi64(dst + full, kmt, kdt);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; i += 8) {
            __m512i k = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(base + i)), v7fff);
            __mmask8 nm = _mm512_cmpgt_epi64_mask(k, vinf) | _mm512_cmplt_epi64_mask(k, vninf_k);
            _mm512_storeu_si512((void *)(dst + i), _mm512_mask_mov_epi64(k, nm, v7fff));
        }
        if (has_tail) {
            __m512i k = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, kmt, base + full), v7fff);
            __mmask8 nm = _mm512_cmpgt_epi64_mask(k, vinf) | _mm512_cmplt_epi64_mask(k, vninf_k);
            _mm512_mask_storeu_epi64(dst + full, kmt, _mm512_mask_mov_epi64(k, nm, v7fff));
        }
        nan_a = 1;
    } else {
        const double *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; i += 8) {
            __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
            __m512i ks = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(src + i)), v7fff);
            __mmask8 nm = _mm512_cmpgt_epi64_mask(ks, vinf) | _mm512_cmplt_epi64_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi64(ks, nm, v7fff);
            _mm512_storeu_si512((void *)(dst + i), _mm512_max_epi64(kd, ks));
        }
        if (has_tail) {
            __m512i kd = _mm512_mask_loadu_epi64(vninf_k, kmt, dst + full);
            __m512i ks = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, kmt, src + full), v7fff);
            __mmask8 nm = _mm512_cmpgt_epi64_mask(ks, vinf) | _mm512_cmplt_epi64_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi64(ks, nm, v7fff);
            _mm512_mask_storeu_epi64(dst + full, kmt, _mm512_max_epi64(kd, ks));
        }
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const double *src = base + a * inner;
        for (int64_t i = 0; i < full; i += 8) {
            __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
            __m512i ks = rt_ops_f64_key512(_mm512_loadu_si512((const void *)(src + i)), v7fff);
            __mmask8 nm = _mm512_cmpgt_epi64_mask(ks, vinf) | _mm512_cmplt_epi64_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi64(ks, nm, v7fff);
            _mm512_storeu_si512((void *)(dst + i), _mm512_max_epi64(kd, ks));
        }
        if (has_tail) {
            __m512i kd = _mm512_mask_loadu_epi64(vninf_k, kmt, dst + full);
            __m512i ks = rt_ops_f64_key512(_mm512_mask_loadu_epi64(vninf_u, kmt, src + full), v7fff);
            __mmask8 nm = _mm512_cmpgt_epi64_mask(ks, vinf) | _mm512_cmplt_epi64_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi64(ks, nm, v7fff);
            _mm512_mask_storeu_epi64(dst + full, kmt, _mm512_max_epi64(kd, ks));
        }
    }
    for (int64_t i = 0; i < full; i += 8) {
        __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
        __mmask8 nm = _mm512_cmpgt_epi64_mask(kd, vinf);
        _mm512_storeu_si512((void *)(dst + i), _mm512_mask_mov_epi64(rt_ops_f64_key512(kd, v7fff), nm, vqnan));
    }
    if (has_tail) {
        __m512i kd = _mm512_mask_loadu_epi64(vninf_k, kmt, dst + full);
        __mmask8 nm = _mm512_cmpgt_epi64_mask(kd, vinf);
        _mm512_mask_storeu_epi64(dst + full, kmt, _mm512_mask_mov_epi64(rt_ops_f64_key512(kd, v7fff), nm, vqnan));
    }
}
#elif defined(__AVX2__)
static inline float rt_reduce_max_row_f32(const float * __restrict__ base, int64_t axis_len) {
    if (axis_len == 1) return base[0];
    const __m256i v7fff = _mm256_set1_epi32(0x7fffffff);
    const __m256i vinf = _mm256_set1_epi32(0x7f800000);
    const __m256i vninf = _mm256_set1_epi32((int)0x807fffffu);
    int64_t a = 0;
    int32_t skmax = (int32_t)0x807fffffu, skmin = 0x7f800000;
    if (axis_len >= 8) {
        __m256i kmx0 = vninf, kmx1 = vninf, kmn0 = vinf, kmn1 = vinf;
        for (; a + 16 <= axis_len; a += 16) {
            __m256i k0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a)), v7fff);
            __m256i k1 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a + 8)), v7fff);
            kmx0 = _mm256_max_epi32(kmx0, k0); kmn0 = _mm256_min_epi32(kmn0, k0);
            kmx1 = _mm256_max_epi32(kmx1, k1); kmn1 = _mm256_min_epi32(kmn1, k1);
        }
        __m256i kmax = _mm256_max_epi32(kmx0, kmx1);
        __m256i kmin = _mm256_min_epi32(kmn0, kmn1);
        if (a + 8 <= axis_len) {
            __m256i k0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a)), v7fff);
            kmax = _mm256_max_epi32(kmax, k0);
            kmin = _mm256_min_epi32(kmin, k0);
            a += 8;
        }
        __m256i bad = _mm256_or_si256(_mm256_cmpgt_epi32(kmax, vinf), _mm256_cmpgt_epi32(vninf, kmin));
        if (__builtin_expect(_mm256_movemask_epi8(bad) != 0, 0)) return (float)NAN;
        __m128i m4 = _mm_max_epi32(_mm256_castsi256_si128(kmax), _mm256_extracti128_si256(kmax, 1));
        m4 = _mm_max_epi32(m4, _mm_srli_si128(m4, 8));
        m4 = _mm_max_epi32(m4, _mm_srli_si128(m4, 4));
        skmax = _mm_cvtsi128_si32(m4);
    }
    for (; a < axis_len; ++a) {
        int32_t k = rt_f32_ord_key(rt_f32_bits(base[a]));
        if (k > skmax) skmax = k;
        if (k < skmin) skmin = k;
    }
    if (__builtin_expect(skmax > 0x7f800000 || skmin < (int32_t)0x807fffffu, 0)) return (float)NAN;
    return rt_f32_from_bits(rt_f32_unkey(skmax));
}

static inline double rt_reduce_max_row_f64(const double * __restrict__ base, int64_t axis_len) {
    if (axis_len == 1) return base[0];
    const __m256i v7fff = _mm256_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m256i vinf = _mm256_set1_epi64x(INT64_C(0x7ff0000000000000));
    const __m256i vninf = _mm256_set1_epi64x((int64_t)UINT64_C(0x800fffffffffffff));
    const __m256i vzero = _mm256_setzero_si256();
    int64_t a = 0;
    int64_t skmax = (int64_t)UINT64_C(0x800fffffffffffff), skmin = INT64_C(0x7ff0000000000000);
    if (axis_len >= 4) {
        __m256i kmx0 = vninf, kmx1 = vninf, kmn0 = vinf, kmn1 = vinf;
        for (; a + 8 <= axis_len; a += 8) {
            __m256i k0 = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a)), v7fff, vzero);
            __m256i k1 = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a + 4)), v7fff, vzero);
            kmx0 = rt_ops_max_epi64_256(kmx0, k0); kmn0 = rt_ops_min_epi64_256(kmn0, k0);
            kmx1 = rt_ops_max_epi64_256(kmx1, k1); kmn1 = rt_ops_min_epi64_256(kmn1, k1);
        }
        __m256i kmax = rt_ops_max_epi64_256(kmx0, kmx1);
        __m256i kmin = rt_ops_min_epi64_256(kmn0, kmn1);
        if (a + 4 <= axis_len) {
            __m256i k0 = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a)), v7fff, vzero);
            kmax = rt_ops_max_epi64_256(kmax, k0);
            kmin = rt_ops_min_epi64_256(kmin, k0);
            a += 4;
        }
        __m256i bad = _mm256_or_si256(_mm256_cmpgt_epi64(kmax, vinf), _mm256_cmpgt_epi64(vninf, kmin));
        if (__builtin_expect(_mm256_movemask_epi8(bad) != 0, 0)) return (double)NAN;
        int64_t tmp[4];
        _mm256_storeu_si256((__m256i *)(void *)tmp, kmax);
        skmax = tmp[0];
        if (tmp[1] > skmax) skmax = tmp[1];
        if (tmp[2] > skmax) skmax = tmp[2];
        if (tmp[3] > skmax) skmax = tmp[3];
    }
    for (; a < axis_len; ++a) {
        int64_t k = rt_f64_ord_key(rt_f64_bits(base[a]));
        if (k > skmax) skmax = k;
        if (k < skmin) skmin = k;
    }
    if (__builtin_expect(skmax > INT64_C(0x7ff0000000000000) || skmin < (int64_t)UINT64_C(0x800fffffffffffff), 0))
        return (double)NAN;
    return rt_f64_from_bits(rt_f64_unkey(skmax));
}

/* Register-resident AVX2 lane group (1 <= cnt <= 8): one masked store at the end, never re-loaded. */
static inline void rt_rmax_f32_lanes_avx2(float * __restrict__ dst, const float * __restrict__ base,
                                          int64_t axis_len, int64_t inner, int64_t c, int64_t cnt,
                                          bool merge_dst) {
    const __m256i v7fff = _mm256_set1_epi32(0x7fffffff);
    const __m256i vinf = _mm256_set1_epi32(0x7f800000);
    const __m256i vninf = _mm256_set1_epi32((int)0x807fffffu);
    const __m256i vqnan = _mm256_set1_epi32(0x7fc00000);
    const __m256i msk = _mm256_cmpgt_epi32(_mm256_set1_epi32((int)cnt), _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7));
    const float *init = merge_dst ? dst : base;
    __m256i k0 = rt_ops_f32_key256(_mm256_maskload_epi32((const int *)(const void *)(init + c), msk), v7fff);
    __m256i kmax = k0, kmin = k0;
    for (int64_t a = merge_dst ? 0 : 1; a < axis_len; ++a) {
        __m256i k = rt_ops_f32_key256(_mm256_maskload_epi32((const int *)(const void *)(base + a * inner + c), msk), v7fff);
        kmax = _mm256_max_epi32(kmax, k);
        kmin = _mm256_min_epi32(kmin, k);
    }
    __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi32(kmax, vinf), _mm256_cmpgt_epi32(vninf, kmin));
    _mm256_maskstore_epi32((int *)(void *)(dst + c), msk, _mm256_blendv_epi8(rt_ops_f32_key256(kmax, v7fff), vqnan, nm));
}

/* Register-resident AVX2 lane group (1 <= cnt <= 4): one masked store at the end, never re-loaded. */
static inline void rt_rmax_f64_lanes_avx2(double * __restrict__ dst, const double * __restrict__ base,
                                          int64_t axis_len, int64_t inner, int64_t c, int64_t cnt,
                                          bool merge_dst) {
    const __m256i v7fff = _mm256_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m256i vinf = _mm256_set1_epi64x(INT64_C(0x7ff0000000000000));
    const __m256i vninf = _mm256_set1_epi64x((int64_t)UINT64_C(0x800fffffffffffff));
    const __m256i vqnan = _mm256_set1_epi64x(INT64_C(0x7ff8000000000000));
    const __m256i vzero = _mm256_setzero_si256();
    const __m256i msk = _mm256_cmpgt_epi64(_mm256_set1_epi64x(cnt), _mm256_setr_epi64x(0, 1, 2, 3));
    const double *init = merge_dst ? dst : base;
    __m256i k0 = rt_ops_f64_key256(_mm256_maskload_epi64((const long long *)(const void *)(init + c), msk), v7fff, vzero);
    __m256i kmax = k0, kmin = k0;
    for (int64_t a = merge_dst ? 0 : 1; a < axis_len; ++a) {
        __m256i k = rt_ops_f64_key256(_mm256_maskload_epi64((const long long *)(const void *)(base + a * inner + c), msk), v7fff, vzero);
        kmax = rt_ops_max_epi64_256(kmax, k);
        kmin = rt_ops_min_epi64_256(kmin, k);
    }
    __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi64(kmax, vinf), _mm256_cmpgt_epi64(vninf, kmin));
    _mm256_maskstore_epi64((long long *)(void *)(dst + c), msk, _mm256_blendv_epi8(rt_ops_f64_key256(kmax, v7fff, vzero), vqnan, nm));
}

static inline void rt_reduce_max_inner_f32(float * __restrict__ dst, const float * __restrict__ base,
                                           int64_t axis_len, int64_t inner) {
    if (axis_len == 1) {
        memcpy(dst, base, (size_t)inner * sizeof(float));
        return;
    }
    if (inner <= 8) {
        rt_rmax_f32_lanes_avx2(dst, base, axis_len, inner, 0, inner, false);
        return;
    }
    const __m256i v7fff = _mm256_set1_epi32(0x7fffffff);
    const __m256i vinf = _mm256_set1_epi32(0x7f800000);
    const __m256i vninf = _mm256_set1_epi32((int)0x807fffffu);
    const __m256i vqnan = _mm256_set1_epi32(0x7fc00000);
    if (inner <= 16) {
        const __m256i msk = _mm256_cmpgt_epi32(_mm256_set1_epi32((int)(inner - 8)), _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7));
        __m256i k0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)base), v7fff);
        __m256i k1 = rt_ops_f32_key256(_mm256_maskload_epi32((const int *)(const void *)(base + 8), msk), v7fff);
        __m256i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1;
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m256i s0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff);
            __m256i s1 = rt_ops_f32_key256(_mm256_maskload_epi32((const int *)(const void *)(src + 8), msk), v7fff);
            kmx0 = _mm256_max_epi32(kmx0, s0); kmn0 = _mm256_min_epi32(kmn0, s0);
            kmx1 = _mm256_max_epi32(kmx1, s1); kmn1 = _mm256_min_epi32(kmn1, s1);
        }
        __m256i nm0 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx0, vinf), _mm256_cmpgt_epi32(vninf, kmn0));
        __m256i nm1 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx1, vinf), _mm256_cmpgt_epi32(vninf, kmn1));
        _mm256_storeu_si256((__m256i *)(void *)dst, _mm256_blendv_epi8(rt_ops_f32_key256(kmx0, v7fff), vqnan, nm0));
        _mm256_maskstore_epi32((int *)(void *)(dst + 8), msk, _mm256_blendv_epi8(rt_ops_f32_key256(kmx1, v7fff), vqnan, nm1));
        return;
    }
    if (inner <= 24) {
        const __m256i msk = _mm256_cmpgt_epi32(_mm256_set1_epi32((int)(inner - 16)), _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7));
        __m256i k0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)base), v7fff);
        __m256i k1 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + 8)), v7fff);
        __m256i k2 = rt_ops_f32_key256(_mm256_maskload_epi32((const int *)(const void *)(base + 16), msk), v7fff);
        __m256i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1, kmx2 = k2, kmn2 = k2;
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m256i s0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff);
            __m256i s1 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 8)), v7fff);
            __m256i s2 = rt_ops_f32_key256(_mm256_maskload_epi32((const int *)(const void *)(src + 16), msk), v7fff);
            kmx0 = _mm256_max_epi32(kmx0, s0); kmn0 = _mm256_min_epi32(kmn0, s0);
            kmx1 = _mm256_max_epi32(kmx1, s1); kmn1 = _mm256_min_epi32(kmn1, s1);
            kmx2 = _mm256_max_epi32(kmx2, s2); kmn2 = _mm256_min_epi32(kmn2, s2);
        }
        __m256i nm0 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx0, vinf), _mm256_cmpgt_epi32(vninf, kmn0));
        __m256i nm1 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx1, vinf), _mm256_cmpgt_epi32(vninf, kmn1));
        __m256i nm2 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx2, vinf), _mm256_cmpgt_epi32(vninf, kmn2));
        _mm256_storeu_si256((__m256i *)(void *)dst, _mm256_blendv_epi8(rt_ops_f32_key256(kmx0, v7fff), vqnan, nm0));
        _mm256_storeu_si256((__m256i *)(void *)(dst + 8), _mm256_blendv_epi8(rt_ops_f32_key256(kmx1, v7fff), vqnan, nm1));
        _mm256_maskstore_epi32((int *)(void *)(dst + 16), msk, _mm256_blendv_epi8(rt_ops_f32_key256(kmx2, v7fff), vqnan, nm2));
        return;
    }
    int64_t full = inner & ~INT64_C(7);
    int64_t nan_a = -1, nan_i = 0;
    if (inner <= 48) {
        /* Single-pass register-resident overlapping YMM accumulators (4..6 YMMs): zero DRAM multi-pass
         * and zero 1 MiB cliff across every axis_len, with exact f32 NaN screen (0 false positives on +-Inf). */
        const int64_t off_last = inner - 8;
        if (inner <= 32) {
            __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
            __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 8));
            __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 16));
            __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
            __m256i mx0 = _mm256_max_epi32(
                _mm256_max_epi32(_mm256_and_si256(r0, v7fff), _mm256_and_si256(r1, v7fff)),
                _mm256_max_epi32(_mm256_and_si256(r2, v7fff), _mm256_and_si256(r3, v7fff)));
            if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx0, vinf)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f32_avx2_nan_fb;
            }
            __m256 m0 = _mm256_castsi256_ps(r0), m1 = _mm256_castsi256_ps(r1);
            __m256 m2 = _mm256_castsi256_ps(r2), m3 = _mm256_castsi256_ps(r3);
            for (int64_t a = 1; a < axis_len; ++a) {
                const float *src = base + a * inner;
                __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)src);
                __m256i s1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 8));
                __m256i s2 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 16));
                __m256i s3 = _mm256_loadu_si256((const __m256i *)(const void *)(src + off_last));
                __m256i mx = _mm256_max_epi32(
                    _mm256_max_epi32(_mm256_and_si256(s0, v7fff), _mm256_and_si256(s1, v7fff)),
                    _mm256_max_epi32(_mm256_and_si256(s2, v7fff), _mm256_and_si256(s3, v7fff)));
                if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx, vinf)) != 0, 0)) {
                    _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1);
                    _mm256_storeu_ps(dst + 16, m2); _mm256_storeu_ps(dst + off_last, m3);
                    nan_a = a; nan_i = 0; goto f32_avx2_nan_fb;
                }
                __m256 f0 = _mm256_castsi256_ps(s0), f1 = _mm256_castsi256_ps(s1);
                __m256 f2 = _mm256_castsi256_ps(s2), f3 = _mm256_castsi256_ps(s3);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
                m0 = _mm256_and_ps(_mm256_max_ps(m0, f0), _mm256_max_ps(f0, m0));
                m1 = _mm256_and_ps(_mm256_max_ps(m1, f1), _mm256_max_ps(f1, m1));
                m2 = _mm256_and_ps(_mm256_max_ps(m2, f2), _mm256_max_ps(f2, m2));
                m3 = _mm256_and_ps(_mm256_max_ps(m3, f3), _mm256_max_ps(f3, m3));
            }
            _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1);
            _mm256_storeu_ps(dst + 16, m2); _mm256_storeu_ps(dst + off_last, m3);
            return;
        }
        if (inner <= 40) {
            __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
            __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 8));
            __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 16));
            __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 24));
            __m256i r4 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
            __m256i mx0 = _mm256_max_epi32(
                _mm256_max_epi32(_mm256_and_si256(r0, v7fff), _mm256_and_si256(r1, v7fff)),
                _mm256_max_epi32(_mm256_and_si256(r2, v7fff),
                                 _mm256_max_epi32(_mm256_and_si256(r3, v7fff), _mm256_and_si256(r4, v7fff))));
            if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx0, vinf)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f32_avx2_nan_fb;
            }
            __m256 m0 = _mm256_castsi256_ps(r0), m1 = _mm256_castsi256_ps(r1), m2 = _mm256_castsi256_ps(r2);
            __m256 m3 = _mm256_castsi256_ps(r3), m4 = _mm256_castsi256_ps(r4);
            for (int64_t a = 1; a < axis_len; ++a) {
                const float *src = base + a * inner;
                __m256i mx = _mm256_max_epi32(
                    _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff),
                    _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 8)), v7fff));
                mx = _mm256_max_epi32(mx, _mm256_max_epi32(
                    _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 16)), v7fff),
                    _mm256_max_epi32(
                        _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 24)), v7fff),
                        _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + off_last)), v7fff))));
                if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx, vinf)) != 0, 0)) {
                    _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
                    _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + off_last, m4);
                    nan_a = a; nan_i = 0; goto f32_avx2_nan_fb;
                }
                __asm__("" : "+r"(src));
                __m256 f = _mm256_loadu_ps(src);      m0 = _mm256_and_ps(_mm256_max_ps(m0, f), _mm256_max_ps(f, m0));
                f = _mm256_loadu_ps(src + 8);         m1 = _mm256_and_ps(_mm256_max_ps(m1, f), _mm256_max_ps(f, m1));
                f = _mm256_loadu_ps(src + 16);        m2 = _mm256_and_ps(_mm256_max_ps(m2, f), _mm256_max_ps(f, m2));
                f = _mm256_loadu_ps(src + 24);        m3 = _mm256_and_ps(_mm256_max_ps(m3, f), _mm256_max_ps(f, m3));
                f = _mm256_loadu_ps(src + off_last);  m4 = _mm256_and_ps(_mm256_max_ps(m4, f), _mm256_max_ps(f, m4));
            }
            _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
            _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + off_last, m4);
            return;
        }
        __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
        __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 8));
        __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 16));
        __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 24));
        __m256i r4 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 32));
        __m256i r5 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
        __m256i mx0 = _mm256_max_epi32(
            _mm256_max_epi32(_mm256_max_epi32(_mm256_and_si256(r0, v7fff), _mm256_and_si256(r1, v7fff)),
                             _mm256_max_epi32(_mm256_and_si256(r2, v7fff), _mm256_and_si256(r3, v7fff))),
            _mm256_max_epi32(_mm256_and_si256(r4, v7fff), _mm256_and_si256(r5, v7fff)));
        if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx0, vinf)) != 0, 0)) {
            nan_a = 0; nan_i = 0; goto f32_avx2_nan_fb;
        }
        __m256 m0 = _mm256_castsi256_ps(r0), m1 = _mm256_castsi256_ps(r1), m2 = _mm256_castsi256_ps(r2);
        __m256 m3 = _mm256_castsi256_ps(r3), m4 = _mm256_castsi256_ps(r4), m5 = _mm256_castsi256_ps(r5);
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m256i mx = _mm256_max_epi32(
                _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff),
                _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 8)), v7fff));
            mx = _mm256_max_epi32(mx, _mm256_max_epi32(
                _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 16)), v7fff),
                _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 24)), v7fff)));
            mx = _mm256_max_epi32(mx, _mm256_max_epi32(
                _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 32)), v7fff),
                _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + off_last)), v7fff)));
            if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx, vinf)) != 0, 0)) {
                _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
                _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + 32, m4); _mm256_storeu_ps(dst + off_last, m5);
                nan_a = a; nan_i = 0; goto f32_avx2_nan_fb;
            }
            __asm__("" : "+r"(src));
            __m256 f = _mm256_loadu_ps(src);      m0 = _mm256_and_ps(_mm256_max_ps(m0, f), _mm256_max_ps(f, m0));
            f = _mm256_loadu_ps(src + 8);         m1 = _mm256_and_ps(_mm256_max_ps(m1, f), _mm256_max_ps(f, m1));
            f = _mm256_loadu_ps(src + 16);        m2 = _mm256_and_ps(_mm256_max_ps(m2, f), _mm256_max_ps(f, m2));
            f = _mm256_loadu_ps(src + 24);        m3 = _mm256_and_ps(_mm256_max_ps(m3, f), _mm256_max_ps(f, m3));
            f = _mm256_loadu_ps(src + 32);        m4 = _mm256_and_ps(_mm256_max_ps(m4, f), _mm256_max_ps(f, m4));
            f = _mm256_loadu_ps(src + off_last);  m5 = _mm256_and_ps(_mm256_max_ps(m5, f), _mm256_max_ps(f, m5));
        }
        _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
        _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + 32, m4); _mm256_storeu_ps(dst + off_last, m5);
        return;
    }
    if (inner <= 96 && (uint64_t)axis_len * (uint64_t)inner * 4u <= RT_RMAX_MEDIUM_MAX_BYTES) {
        int64_t a_blk = (int64_t)(RT_RMAX_STRIP_CHUNK_BYTES / ((uint64_t)inner * 4u));
        if (a_blk < 16) a_blk = 16;
        for (int64_t a0 = 0; a0 < axis_len; a0 += a_blk) {
            const float *cb = base + a0 * inner;
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            bool merge = (a0 > 0);
            const float *init = merge ? dst : cb;
            int64_t a_st = merge ? 0 : 1;
            int64_t c = 0;
            for (; c + 16 <= inner; c += 16) {
                __m256i k0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(init + c)), v7fff);
                __m256i k1 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(init + c + 8)), v7fff);
                __m256i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1;
                for (int64_t a = a_st; a < alen; ++a) {
                    const float *src = cb + a * inner + c;
                    __m256i s0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff);
                    __m256i s1 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 8)), v7fff);
                    kmx0 = _mm256_max_epi32(kmx0, s0); kmn0 = _mm256_min_epi32(kmn0, s0);
                    kmx1 = _mm256_max_epi32(kmx1, s1); kmn1 = _mm256_min_epi32(kmn1, s1);
                }
                __m256i nm0 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx0, vinf), _mm256_cmpgt_epi32(vninf, kmn0));
                __m256i nm1 = _mm256_or_si256(_mm256_cmpgt_epi32(kmx1, vinf), _mm256_cmpgt_epi32(vninf, kmn1));
                _mm256_storeu_si256((__m256i *)(void *)(dst + c), _mm256_blendv_epi8(rt_ops_f32_key256(kmx0, v7fff), vqnan, nm0));
                _mm256_storeu_si256((__m256i *)(void *)(dst + c + 8), _mm256_blendv_epi8(rt_ops_f32_key256(kmx1, v7fff), vqnan, nm1));
            }
            if (c + 8 <= inner) {
                __m256i k0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(init + c)), v7fff);
                __m256i kmax = k0, kmin = k0;
                for (int64_t a = a_st; a < alen; ++a) {
                    __m256i s0 = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(cb + a * inner + c)), v7fff);
                    kmax = _mm256_max_epi32(kmax, s0);
                    kmin = _mm256_min_epi32(kmin, s0);
                }
                __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi32(kmax, vinf), _mm256_cmpgt_epi32(vninf, kmin));
                _mm256_storeu_si256((__m256i *)(void *)(dst + c), _mm256_blendv_epi8(rt_ops_f32_key256(kmax, v7fff), vqnan, nm));
                c += 8;
            }
            if (c < inner) rt_rmax_f32_lanes_avx2(dst, cb, alen, inner, c, inner - c, merge);
        }
        return;
    }
    for (int64_t i = 0; i < full; i += 8) {
        __m256i v0 = _mm256_loadu_si256((const __m256i *)(const void *)(base + i));
        if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(_mm256_and_si256(v0, v7fff), vinf)) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), v0);
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            int64_t i = 0;
            for (; i + 32 <= full; i += 32) {
                __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i));
                __m256i s1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i + 8));
                __m256i s2 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i + 16));
                __m256i s3 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i + 24));
                __m256i mx = _mm256_max_epi32(
                    _mm256_max_epi32(_mm256_and_si256(s0, v7fff), _mm256_and_si256(s1, v7fff)),
                    _mm256_max_epi32(_mm256_and_si256(s2, v7fff), _mm256_and_si256(s3, v7fff)));
                if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(mx, vinf)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_avx2_nan_fb;
                }
                __m256 f0 = _mm256_castsi256_ps(s0), f1 = _mm256_castsi256_ps(s1);
                __m256 f2 = _mm256_castsi256_ps(s2), f3 = _mm256_castsi256_ps(s3);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
                __m256 d0 = _mm256_loadu_ps(dst + i), d1 = _mm256_loadu_ps(dst + i + 8);
                __m256 d2 = _mm256_loadu_ps(dst + i + 16), d3 = _mm256_loadu_ps(dst + i + 24);
                _mm256_storeu_ps(dst + i, _mm256_and_ps(_mm256_max_ps(d0, f0), _mm256_max_ps(f0, d0)));
                _mm256_storeu_ps(dst + i + 8, _mm256_and_ps(_mm256_max_ps(d1, f1), _mm256_max_ps(f1, d1)));
                _mm256_storeu_ps(dst + i + 16, _mm256_and_ps(_mm256_max_ps(d2, f2), _mm256_max_ps(f2, d2)));
                _mm256_storeu_ps(dst + i + 24, _mm256_and_ps(_mm256_max_ps(d3, f3), _mm256_max_ps(f3, d3)));
            }
            for (; i < full; i += 8) {
                __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i));
                if (__builtin_expect(_mm256_movemask_epi8(_mm256_cmpgt_epi32(_mm256_and_si256(s0, v7fff), vinf)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_avx2_nan_fb;
                }
                __m256 f0 = _mm256_castsi256_ps(s0);
                __asm__("" : "+x"(f0));
                __m256 d0 = _mm256_loadu_ps(dst + i);
                _mm256_storeu_ps(dst + i, _mm256_and_ps(_mm256_max_ps(d0, f0), _mm256_max_ps(f0, d0)));
            }
            for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
        }
        return;
    }
f32_avx2_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; i += 8) {
        __m256i k = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(dst + i)), v7fff);
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; i += 8) {
            __m256i k = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + i)), v7fff);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi32(k, vinf), _mm256_cmpgt_epi32(vninf, k));
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_blendv_epi8(k, v7fff, nm));
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        nan_a = 1;
    } else {
        const float *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; i += 8) {
            __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
            __m256i ks = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + i)), v7fff);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi32(ks, vinf), _mm256_cmpgt_epi32(vninf, ks));
            ks = _mm256_blendv_epi8(ks, v7fff, nm);
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_max_epi32(kd, ks));
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const float *src = base + a * inner;
        for (int64_t i = 0; i < full; i += 8) {
            __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
            __m256i ks = rt_ops_f32_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + i)), v7fff);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi32(ks, vinf), _mm256_cmpgt_epi32(vninf, ks));
            ks = _mm256_blendv_epi8(ks, v7fff, nm);
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_max_epi32(kd, ks));
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
    }
    for (int64_t i = 0; i < full; i += 8) {
        __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
        __m256i nm = _mm256_cmpgt_epi32(kd, vinf);
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_blendv_epi8(rt_ops_f32_key256(kd, v7fff), vqnan, nm));
    }
}

static inline void rt_reduce_max_inner_f64(double * __restrict__ dst, const double * __restrict__ base,
                                           int64_t axis_len, int64_t inner) {
    if (axis_len == 1) {
        memcpy(dst, base, (size_t)inner * sizeof(double));
        return;
    }
    if (inner <= 4) {
        rt_rmax_f64_lanes_avx2(dst, base, axis_len, inner, 0, inner, false);
        return;
    }
    const __m256i v7fff = _mm256_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m256i vinf = _mm256_set1_epi64x(INT64_C(0x7ff0000000000000));
    const __m256i vninf = _mm256_set1_epi64x((int64_t)UINT64_C(0x800fffffffffffff));
    const __m256i vqnan = _mm256_set1_epi64x(INT64_C(0x7ff8000000000000));
    const __m256i vzero = _mm256_setzero_si256();
    const __m256i vbias = _mm256_set1_epi64x(INT64_C(0x000fffffffffffff));
    if (inner <= 8) {
        const __m256i msk = _mm256_cmpgt_epi64(_mm256_set1_epi64x(inner - 4), _mm256_setr_epi64x(0, 1, 2, 3));
        __m256i k0 = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)base), v7fff, vzero);
        __m256i k1 = rt_ops_f64_key256(_mm256_maskload_epi64((const long long *)(const void *)(base + 4), msk), v7fff, vzero);
        __m256i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1;
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            __m256i s0 = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff, vzero);
            __m256i s1 = rt_ops_f64_key256(_mm256_maskload_epi64((const long long *)(const void *)(src + 4), msk), v7fff, vzero);
            kmx0 = rt_ops_max_epi64_256(kmx0, s0); kmn0 = rt_ops_min_epi64_256(kmn0, s0);
            kmx1 = rt_ops_max_epi64_256(kmx1, s1); kmn1 = rt_ops_min_epi64_256(kmn1, s1);
        }
        __m256i nm0 = _mm256_or_si256(_mm256_cmpgt_epi64(kmx0, vinf), _mm256_cmpgt_epi64(vninf, kmn0));
        __m256i nm1 = _mm256_or_si256(_mm256_cmpgt_epi64(kmx1, vinf), _mm256_cmpgt_epi64(vninf, kmn1));
        _mm256_storeu_si256((__m256i *)(void *)dst, _mm256_blendv_epi8(rt_ops_f64_key256(kmx0, v7fff, vzero), vqnan, nm0));
        _mm256_maskstore_epi64((long long *)(void *)(dst + 4), msk, _mm256_blendv_epi8(rt_ops_f64_key256(kmx1, v7fff, vzero), vqnan, nm1));
        return;
    }
    int64_t full = inner & ~INT64_C(3);
    int64_t nan_a = -1, nan_i = 0;
    if (inner <= 24) {
        /* Single-pass register-resident overlapping YMM accumulators (3..6 YMMs) with exact 64-bit PADDQ
         * NaN screen: zero DRAM multi-pass, zero 1 MiB cliff, zero false positives on +-Inf. */
        const int64_t off_last = inner - 4;
        if (inner <= 12) {
            __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
            __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 4));
            __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
            __m256i s0 = _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r0, v7fff), vbias),
                                         _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r1, v7fff), vbias),
                                                         _mm256_add_epi64(_mm256_and_si256(r2, v7fff), vbias)));
            if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(s0)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx2_nan_fb;
            }
            __m256d m0 = _mm256_castsi256_pd(r0), m1 = _mm256_castsi256_pd(r1), m2 = _mm256_castsi256_pd(r2);
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                __m256i u0 = _mm256_loadu_si256((const __m256i *)(const void *)src);
                __m256i u1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 4));
                __m256i u2 = _mm256_loadu_si256((const __m256i *)(const void *)(src + off_last));
                __m256i any = _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(u0, v7fff), vbias),
                                              _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(u1, v7fff), vbias),
                                                              _mm256_add_epi64(_mm256_and_si256(u2, v7fff), vbias)));
                if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(any)) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + off_last, m2);
                    nan_a = a; nan_i = 0; goto f64_avx2_nan_fb;
                }
                __m256d f0 = _mm256_castsi256_pd(u0), f1 = _mm256_castsi256_pd(u1), f2 = _mm256_castsi256_pd(u2);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2));
                m0 = _mm256_and_pd(_mm256_max_pd(m0, f0), _mm256_max_pd(f0, m0));
                m1 = _mm256_and_pd(_mm256_max_pd(m1, f1), _mm256_max_pd(f1, m1));
                m2 = _mm256_and_pd(_mm256_max_pd(m2, f2), _mm256_max_pd(f2, m2));
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + off_last, m2);
            return;
        }
        if (inner <= 16) {
            __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
            __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 4));
            __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 8));
            __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
            __m256i s0 = _mm256_or_si256(
                _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r0, v7fff), vbias),
                                _mm256_add_epi64(_mm256_and_si256(r1, v7fff), vbias)),
                _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r2, v7fff), vbias),
                                _mm256_add_epi64(_mm256_and_si256(r3, v7fff), vbias)));
            if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(s0)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx2_nan_fb;
            }
            __m256d m0 = _mm256_castsi256_pd(r0), m1 = _mm256_castsi256_pd(r1);
            __m256d m2 = _mm256_castsi256_pd(r2), m3 = _mm256_castsi256_pd(r3);
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                __m256i u0 = _mm256_loadu_si256((const __m256i *)(const void *)src);
                __m256i u1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 4));
                __m256i u2 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 8));
                __m256i u3 = _mm256_loadu_si256((const __m256i *)(const void *)(src + off_last));
                __m256i any = _mm256_or_si256(
                    _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(u0, v7fff), vbias),
                                    _mm256_add_epi64(_mm256_and_si256(u1, v7fff), vbias)),
                    _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(u2, v7fff), vbias),
                                    _mm256_add_epi64(_mm256_and_si256(u3, v7fff), vbias)));
                if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(any)) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1);
                    _mm256_storeu_pd(dst + 8, m2); _mm256_storeu_pd(dst + off_last, m3);
                    nan_a = a; nan_i = 0; goto f64_avx2_nan_fb;
                }
                __m256d f0 = _mm256_castsi256_pd(u0), f1 = _mm256_castsi256_pd(u1);
                __m256d f2 = _mm256_castsi256_pd(u2), f3 = _mm256_castsi256_pd(u3);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
                m0 = _mm256_and_pd(_mm256_max_pd(m0, f0), _mm256_max_pd(f0, m0));
                m1 = _mm256_and_pd(_mm256_max_pd(m1, f1), _mm256_max_pd(f1, m1));
                m2 = _mm256_and_pd(_mm256_max_pd(m2, f2), _mm256_max_pd(f2, m2));
                m3 = _mm256_and_pd(_mm256_max_pd(m3, f3), _mm256_max_pd(f3, m3));
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1);
            _mm256_storeu_pd(dst + 8, m2); _mm256_storeu_pd(dst + off_last, m3);
            return;
        }
        if (inner <= 20) {
            __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
            __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 4));
            __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 8));
            __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 12));
            __m256i r4 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
            __m256i s0 = _mm256_or_si256(
                _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r0, v7fff), vbias),
                                _mm256_add_epi64(_mm256_and_si256(r1, v7fff), vbias)),
                _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r2, v7fff), vbias),
                                _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r3, v7fff), vbias),
                                                _mm256_add_epi64(_mm256_and_si256(r4, v7fff), vbias))));
            if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(s0)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx2_nan_fb;
            }
            __m256d m0 = _mm256_castsi256_pd(r0), m1 = _mm256_castsi256_pd(r1), m2 = _mm256_castsi256_pd(r2);
            __m256d m3 = _mm256_castsi256_pd(r3), m4 = _mm256_castsi256_pd(r4);
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                __m256i any = _mm256_or_si256(
                    _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff), vbias),
                    _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 4)), v7fff), vbias));
                any = _mm256_or_si256(any, _mm256_or_si256(
                    _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 8)), v7fff), vbias),
                    _mm256_or_si256(
                        _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 12)), v7fff), vbias),
                        _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + off_last)), v7fff), vbias))));
                if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(any)) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
                    _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + off_last, m4);
                    nan_a = a; nan_i = 0; goto f64_avx2_nan_fb;
                }
                __asm__("" : "+r"(src));
                __m256d f = _mm256_loadu_pd(src);     m0 = _mm256_and_pd(_mm256_max_pd(m0, f), _mm256_max_pd(f, m0));
                f = _mm256_loadu_pd(src + 4);         m1 = _mm256_and_pd(_mm256_max_pd(m1, f), _mm256_max_pd(f, m1));
                f = _mm256_loadu_pd(src + 8);         m2 = _mm256_and_pd(_mm256_max_pd(m2, f), _mm256_max_pd(f, m2));
                f = _mm256_loadu_pd(src + 12);        m3 = _mm256_and_pd(_mm256_max_pd(m3, f), _mm256_max_pd(f, m3));
                f = _mm256_loadu_pd(src + off_last);  m4 = _mm256_and_pd(_mm256_max_pd(m4, f), _mm256_max_pd(f, m4));
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
            _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + off_last, m4);
            return;
        }
        __m256i r0 = _mm256_loadu_si256((const __m256i *)(const void *)base);
        __m256i r1 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 4));
        __m256i r2 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 8));
        __m256i r3 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 12));
        __m256i r4 = _mm256_loadu_si256((const __m256i *)(const void *)(base + 16));
        __m256i r5 = _mm256_loadu_si256((const __m256i *)(const void *)(base + off_last));
        __m256i s0 = _mm256_or_si256(
            _mm256_or_si256(_mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r0, v7fff), vbias),
                                            _mm256_add_epi64(_mm256_and_si256(r1, v7fff), vbias)),
                            _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r2, v7fff), vbias),
                                            _mm256_add_epi64(_mm256_and_si256(r3, v7fff), vbias))),
            _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(r4, v7fff), vbias),
                            _mm256_add_epi64(_mm256_and_si256(r5, v7fff), vbias)));
        if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(s0)) != 0, 0)) {
            nan_a = 0; nan_i = 0; goto f64_avx2_nan_fb;
        }
        __m256d m0 = _mm256_castsi256_pd(r0), m1 = _mm256_castsi256_pd(r1), m2 = _mm256_castsi256_pd(r2);
        __m256d m3 = _mm256_castsi256_pd(r3), m4 = _mm256_castsi256_pd(r4), m5 = _mm256_castsi256_pd(r5);
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            __m256i any = _mm256_or_si256(
                _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff), vbias),
                _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 4)), v7fff), vbias));
            any = _mm256_or_si256(any, _mm256_or_si256(
                _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 8)), v7fff), vbias),
                _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 12)), v7fff), vbias)));
            any = _mm256_or_si256(any, _mm256_or_si256(
                _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + 16)), v7fff), vbias),
                _mm256_add_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(src + off_last)), v7fff), vbias)));
            if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(any)) != 0, 0)) {
                _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
                _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + 16, m4); _mm256_storeu_pd(dst + off_last, m5);
                nan_a = a; nan_i = 0; goto f64_avx2_nan_fb;
            }
            __asm__("" : "+r"(src));
            __m256d f = _mm256_loadu_pd(src);     m0 = _mm256_and_pd(_mm256_max_pd(m0, f), _mm256_max_pd(f, m0));
            f = _mm256_loadu_pd(src + 4);         m1 = _mm256_and_pd(_mm256_max_pd(m1, f), _mm256_max_pd(f, m1));
            f = _mm256_loadu_pd(src + 8);         m2 = _mm256_and_pd(_mm256_max_pd(m2, f), _mm256_max_pd(f, m2));
            f = _mm256_loadu_pd(src + 12);        m3 = _mm256_and_pd(_mm256_max_pd(m3, f), _mm256_max_pd(f, m3));
            f = _mm256_loadu_pd(src + 16);        m4 = _mm256_and_pd(_mm256_max_pd(m4, f), _mm256_max_pd(f, m4));
            f = _mm256_loadu_pd(src + off_last);  m5 = _mm256_and_pd(_mm256_max_pd(m5, f), _mm256_max_pd(f, m5));
        }
        _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
        _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + 16, m4); _mm256_storeu_pd(dst + off_last, m5);
        return;
    }
    if (inner <= 48 && (uint64_t)axis_len * (uint64_t)inner * 8u <= RT_RMAX_MEDIUM_MAX_BYTES) {
        const __m256d vqnan_pd = _mm256_castsi256_pd(vqnan);
        int64_t a_blk = (int64_t)(RT_RMAX_STRIP_CHUNK_BYTES / ((uint64_t)inner * 8u));
        if (a_blk < 16) a_blk = 16;
        for (int64_t a0 = 0; a0 < axis_len; a0 += a_blk) {
            const double *cb = base + a0 * inner;
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            bool merge = (a0 > 0);
            const double *init = merge ? dst : cb;
            int64_t a_st = merge ? 0 : 1;
            int64_t c = 0;
            for (; c + 8 <= inner; c += 8) {
                __m256d iv0 = _mm256_loadu_pd(init + c), iv1 = _mm256_loadu_pd(init + c + 4);
                __m256i any0 = _mm256_cmpgt_epi64(_mm256_and_si256(_mm256_castpd_si256(iv0), v7fff), vinf);
                __m256i any1 = _mm256_cmpgt_epi64(_mm256_and_si256(_mm256_castpd_si256(iv1), v7fff), vinf);
                int any_nan = _mm256_movemask_epi8(_mm256_or_si256(any0, any1)) != 0;
                __m256d m0 = _mm256_andnot_pd(_mm256_castsi256_pd(any0), iv0);
                __m256d m1 = _mm256_andnot_pd(_mm256_castsi256_pd(any1), iv1);
                int64_t a = a_st;
                for (; a + 1 < alen; a += 2) {
                    const double *src0 = cb + a * inner + c;
                    const double *src1 = src0 + inner;
                    __m256i u0 = _mm256_loadu_si256((const __m256i *)(const void *)src0);
                    __m256i u1 = _mm256_loadu_si256((const __m256i *)(const void *)(src0 + 4));
                    __m256i w0 = _mm256_loadu_si256((const __m256i *)(const void *)src1);
                    __m256i w1 = _mm256_loadu_si256((const __m256i *)(const void *)(src1 + 4));
                    __m256i sn = _mm256_or_si256(
                        _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(u0, v7fff), vbias),
                                        _mm256_add_epi64(_mm256_and_si256(u1, v7fff), vbias)),
                        _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(w0, v7fff), vbias),
                                        _mm256_add_epi64(_mm256_and_si256(w1, v7fff), vbias)));
                    if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(sn)) == 0, 1)) {
                        __m256d fu0 = _mm256_castsi256_pd(u0), fu1 = _mm256_castsi256_pd(u1);
                        __m256d fw0 = _mm256_castsi256_pd(w0), fw1 = _mm256_castsi256_pd(w1);
                        __asm__("" : "+x"(fu0), "+x"(fu1), "+x"(fw0), "+x"(fw1));
                        __m256d p0 = _mm256_and_pd(_mm256_max_pd(fu0, fw0), _mm256_max_pd(fw0, fu0));
                        __m256d p1 = _mm256_and_pd(_mm256_max_pd(fu1, fw1), _mm256_max_pd(fw1, fu1));
                        m0 = _mm256_and_pd(_mm256_max_pd(m0, p0), _mm256_max_pd(p0, m0));
                        m1 = _mm256_and_pd(_mm256_max_pd(m1, p1), _mm256_max_pd(p1, m1));
                    } else {
                        __m256i nu0 = _mm256_cmpgt_epi64(_mm256_and_si256(u0, v7fff), vinf);
                        __m256i nu1 = _mm256_cmpgt_epi64(_mm256_and_si256(u1, v7fff), vinf);
                        __m256i nw0 = _mm256_cmpgt_epi64(_mm256_and_si256(w0, v7fff), vinf);
                        __m256i nw1 = _mm256_cmpgt_epi64(_mm256_and_si256(w1, v7fff), vinf);
                        any_nan = 1;
                        any0 = _mm256_or_si256(any0, _mm256_or_si256(nu0, nw0));
                        any1 = _mm256_or_si256(any1, _mm256_or_si256(nu1, nw1));
                        __m256d cu0 = _mm256_andnot_pd(_mm256_castsi256_pd(nu0), _mm256_castsi256_pd(u0));
                        __m256d cu1 = _mm256_andnot_pd(_mm256_castsi256_pd(nu1), _mm256_castsi256_pd(u1));
                        __m256d cw0 = _mm256_andnot_pd(_mm256_castsi256_pd(nw0), _mm256_castsi256_pd(w0));
                        __m256d cw1 = _mm256_andnot_pd(_mm256_castsi256_pd(nw1), _mm256_castsi256_pd(w1));
                        __m256d p0 = _mm256_and_pd(_mm256_max_pd(cu0, cw0), _mm256_max_pd(cw0, cu0));
                        __m256d p1 = _mm256_and_pd(_mm256_max_pd(cu1, cw1), _mm256_max_pd(cw1, cu1));
                        m0 = _mm256_and_pd(_mm256_max_pd(m0, p0), _mm256_max_pd(p0, m0));
                        m1 = _mm256_and_pd(_mm256_max_pd(m1, p1), _mm256_max_pd(p1, m1));
                    }
                }
                if (a < alen) {
                    const double *src = cb + a * inner + c;
                    __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)src);
                    __m256i s1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + 4));
                    __m256i n0 = _mm256_cmpgt_epi64(_mm256_and_si256(s0, v7fff), vinf);
                    __m256i n1 = _mm256_cmpgt_epi64(_mm256_and_si256(s1, v7fff), vinf);
                    if (_mm256_movemask_epi8(_mm256_or_si256(n0, n1)) != 0) any_nan = 1;
                    any0 = _mm256_or_si256(any0, n0);
                    any1 = _mm256_or_si256(any1, n1);
                    __m256d c0 = _mm256_andnot_pd(_mm256_castsi256_pd(n0), _mm256_castsi256_pd(s0));
                    __m256d c1 = _mm256_andnot_pd(_mm256_castsi256_pd(n1), _mm256_castsi256_pd(s1));
                    m0 = _mm256_and_pd(_mm256_max_pd(m0, c0), _mm256_max_pd(c0, m0));
                    m1 = _mm256_and_pd(_mm256_max_pd(m1, c1), _mm256_max_pd(c1, m1));
                }
                if (__builtin_expect(any_nan, 0)) {
                    __m256d a0p = _mm256_castsi256_pd(any0), a1p = _mm256_castsi256_pd(any1);
                    m0 = _mm256_or_pd(_mm256_andnot_pd(a0p, m0), _mm256_and_pd(a0p, vqnan_pd));
                    m1 = _mm256_or_pd(_mm256_andnot_pd(a1p, m1), _mm256_and_pd(a1p, vqnan_pd));
                }
                _mm256_storeu_pd(dst + c, m0);
                _mm256_storeu_pd(dst + c + 4, m1);
            }
            if (c + 4 <= inner) {
                __m256d iv0 = _mm256_loadu_pd(init + c);
                __m256i any0 = _mm256_cmpgt_epi64(_mm256_and_si256(_mm256_castpd_si256(iv0), v7fff), vinf);
                int any_nan = _mm256_movemask_epi8(any0) != 0;
                __m256d m0 = _mm256_andnot_pd(_mm256_castsi256_pd(any0), iv0);
                int64_t a = a_st;
                for (; a + 1 < alen; a += 2) {
                    const double *src0 = cb + a * inner + c;
                    __m256i u0 = _mm256_loadu_si256((const __m256i *)(const void *)src0);
                    __m256i w0 = _mm256_loadu_si256((const __m256i *)(const void *)(src0 + inner));
                    __m256i sn = _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(u0, v7fff), vbias),
                                                 _mm256_add_epi64(_mm256_and_si256(w0, v7fff), vbias));
                    if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(sn)) == 0, 1)) {
                        __m256d fu0 = _mm256_castsi256_pd(u0), fw0 = _mm256_castsi256_pd(w0);
                        __asm__("" : "+x"(fu0), "+x"(fw0));
                        __m256d p0 = _mm256_and_pd(_mm256_max_pd(fu0, fw0), _mm256_max_pd(fw0, fu0));
                        m0 = _mm256_and_pd(_mm256_max_pd(m0, p0), _mm256_max_pd(p0, m0));
                    } else {
                        __m256i nu0 = _mm256_cmpgt_epi64(_mm256_and_si256(u0, v7fff), vinf);
                        __m256i nw0 = _mm256_cmpgt_epi64(_mm256_and_si256(w0, v7fff), vinf);
                        any_nan = 1;
                        any0 = _mm256_or_si256(any0, _mm256_or_si256(nu0, nw0));
                        __m256d cu0 = _mm256_andnot_pd(_mm256_castsi256_pd(nu0), _mm256_castsi256_pd(u0));
                        __m256d cw0 = _mm256_andnot_pd(_mm256_castsi256_pd(nw0), _mm256_castsi256_pd(w0));
                        __m256d p0 = _mm256_and_pd(_mm256_max_pd(cu0, cw0), _mm256_max_pd(cw0, cu0));
                        m0 = _mm256_and_pd(_mm256_max_pd(m0, p0), _mm256_max_pd(p0, m0));
                    }
                }
                if (a < alen) {
                    __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)(cb + a * inner + c));
                    __m256i n0 = _mm256_cmpgt_epi64(_mm256_and_si256(s0, v7fff), vinf);
                    if (_mm256_movemask_epi8(n0) != 0) any_nan = 1;
                    any0 = _mm256_or_si256(any0, n0);
                    __m256d c0 = _mm256_andnot_pd(_mm256_castsi256_pd(n0), _mm256_castsi256_pd(s0));
                    m0 = _mm256_and_pd(_mm256_max_pd(m0, c0), _mm256_max_pd(c0, m0));
                }
                if (__builtin_expect(any_nan, 0)) {
                    __m256d a0p = _mm256_castsi256_pd(any0);
                    m0 = _mm256_or_pd(_mm256_andnot_pd(a0p, m0), _mm256_and_pd(a0p, vqnan_pd));
                }
                _mm256_storeu_pd(dst + c, m0);
                c += 4;
            }
            if (c < inner) rt_rmax_f64_lanes_avx2(dst, cb, alen, inner, c, inner - c, merge);
        }
        return;
    }
    for (int64_t i = 0; i < full; i += 4) {
        __m256i v0 = _mm256_loadu_si256((const __m256i *)(const void *)(base + i));
        __m256i s0 = _mm256_add_epi64(_mm256_and_si256(v0, v7fff), vbias);
        if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(s0)) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), v0);
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            int64_t i = 0;
            for (; i + 16 <= full; i += 16) {
                __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i));
                __m256i s1 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i + 4));
                __m256i s2 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i + 8));
                __m256i s3 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i + 12));
                __m256i any = _mm256_or_si256(
                    _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(s0, v7fff), vbias),
                                    _mm256_add_epi64(_mm256_and_si256(s1, v7fff), vbias)),
                    _mm256_or_si256(_mm256_add_epi64(_mm256_and_si256(s2, v7fff), vbias),
                                    _mm256_add_epi64(_mm256_and_si256(s3, v7fff), vbias)));
                if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(any)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_avx2_nan_fb;
                }
                __m256d f0 = _mm256_castsi256_pd(s0), f1 = _mm256_castsi256_pd(s1);
                __m256d f2 = _mm256_castsi256_pd(s2), f3 = _mm256_castsi256_pd(s3);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
                __m256d d0 = _mm256_loadu_pd(dst + i), d1 = _mm256_loadu_pd(dst + i + 4);
                __m256d d2 = _mm256_loadu_pd(dst + i + 8), d3 = _mm256_loadu_pd(dst + i + 12);
                _mm256_storeu_pd(dst + i, _mm256_and_pd(_mm256_max_pd(d0, f0), _mm256_max_pd(f0, d0)));
                _mm256_storeu_pd(dst + i + 4, _mm256_and_pd(_mm256_max_pd(d1, f1), _mm256_max_pd(f1, d1)));
                _mm256_storeu_pd(dst + i + 8, _mm256_and_pd(_mm256_max_pd(d2, f2), _mm256_max_pd(f2, d2)));
                _mm256_storeu_pd(dst + i + 12, _mm256_and_pd(_mm256_max_pd(d3, f3), _mm256_max_pd(f3, d3)));
            }
            for (; i < full; i += 4) {
                __m256i s0 = _mm256_loadu_si256((const __m256i *)(const void *)(src + i));
                __m256i sn = _mm256_add_epi64(_mm256_and_si256(s0, v7fff), vbias);
                if (__builtin_expect(_mm256_movemask_pd(_mm256_castsi256_pd(sn)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_avx2_nan_fb;
                }
                __m256d f0 = _mm256_castsi256_pd(s0);
                __asm__("" : "+x"(f0));
                __m256d d0 = _mm256_loadu_pd(dst + i);
                _mm256_storeu_pd(dst + i, _mm256_and_pd(_mm256_max_pd(d0, f0), _mm256_max_pd(f0, d0)));
            }
            for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
        }
        return;
    }
f64_avx2_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; i += 4) {
        __m256i k = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(dst + i)), v7fff, vzero);
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; i += 4) {
            __m256i k = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + i)), v7fff, vzero);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi64(k, vinf), _mm256_cmpgt_epi64(vninf, k));
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_blendv_epi8(k, v7fff, nm));
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        nan_a = 1;
    } else {
        const double *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; i += 4) {
            __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
            __m256i ks = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + i)), v7fff, vzero);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi64(ks, vinf), _mm256_cmpgt_epi64(vninf, ks));
            ks = _mm256_blendv_epi8(ks, v7fff, nm);
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), rt_ops_max_epi64_256(kd, ks));
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const double *src = base + a * inner;
        for (int64_t i = 0; i < full; i += 4) {
            __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
            __m256i ks = rt_ops_f64_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + i)), v7fff, vzero);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi64(ks, vinf), _mm256_cmpgt_epi64(vninf, ks));
            ks = _mm256_blendv_epi8(ks, v7fff, nm);
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), rt_ops_max_epi64_256(kd, ks));
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
    }
    for (int64_t i = 0; i < full; i += 4) {
        __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
        __m256i nm = _mm256_cmpgt_epi64(kd, vinf);
        _mm256_storeu_si256((__m256i *)(void *)(dst + i),
                            _mm256_blendv_epi8(rt_ops_f64_key256(kd, v7fff, vzero), vqnan, nm));
    }
}
#else
static inline float rt_reduce_max_row_f32(const float * __restrict__ base, int64_t axis_len) {
    if (axis_len == 1) return base[0];
#if defined(__AVX__)
    if (axis_len >= 8) {
        const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
        const __m128i vinf = _mm_set1_epi32(0x7f800000);
        const __m128i vz = _mm_setzero_si128();
        __m256 vm0 = _mm256_set1_ps(-INFINITY), vm1 = vm0;
        __m128i pz_lo = _mm_set1_epi32(-1), pz_hi = pz_lo;
        int64_t a = 0;
        for (; a + 16 <= axis_len; a += 16) {
            __m256 v0 = _mm256_loadu_ps(base + a), v1 = _mm256_loadu_ps(base + a + 8);
            __m128i v0l = _mm_castps_si128(_mm256_castps256_ps128(v0));
            __m128i v0h = _mm_castps_si128(_mm256_extractf128_ps(v0, 1));
            __m128i v1l = _mm_castps_si128(_mm256_castps256_ps128(v1));
            __m128i v1h = _mm_castps_si128(_mm256_extractf128_ps(v1, 1));
            __m128i ml = _mm_max_epi32(_mm_and_si128(v0l, v7fff), _mm_and_si128(v1l, v7fff));
            __m128i mh = _mm_max_epi32(_mm_and_si128(v0h, v7fff), _mm_and_si128(v1h, v7fff));
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0))
                return (float)NAN;
            pz_lo = _mm_min_epu32(pz_lo, _mm_min_epu32(v0l, v1l));
            pz_hi = _mm_min_epu32(pz_hi, _mm_min_epu32(v0h, v1h));
            __asm__("" : "+x"(v0), "+x"(v1));
            vm0 = _mm256_max_ps(vm0, v0);
            vm1 = _mm256_max_ps(vm1, v1);
        }
        if (a < axis_len) {
            __m256 v0 = _mm256_loadu_ps(base + axis_len - 8);
            __m256 v1 = (axis_len - a > 8) ? _mm256_loadu_ps(base + a) : v0;
            __m128i v0l = _mm_castps_si128(_mm256_castps256_ps128(v0));
            __m128i v0h = _mm_castps_si128(_mm256_extractf128_ps(v0, 1));
            __m128i v1l = _mm_castps_si128(_mm256_castps256_ps128(v1));
            __m128i v1h = _mm_castps_si128(_mm256_extractf128_ps(v1, 1));
            __m128i ml = _mm_max_epi32(_mm_and_si128(v0l, v7fff), _mm_and_si128(v1l, v7fff));
            __m128i mh = _mm_max_epi32(_mm_and_si128(v0h, v7fff), _mm_and_si128(v1h, v7fff));
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0))
                return (float)NAN;
            pz_lo = _mm_min_epu32(pz_lo, _mm_min_epu32(v0l, v1l));
            pz_hi = _mm_min_epu32(pz_hi, _mm_min_epu32(v0h, v1h));
            __asm__("" : "+x"(v0), "+x"(v1));
            vm0 = _mm256_max_ps(vm0, v0);
            vm1 = _mm256_max_ps(vm1, v1);
        }
        __m256 vm = _mm256_max_ps(vm0, vm1);
        __m128 m4 = _mm_max_ps(_mm256_castps256_ps128(vm), _mm256_extractf128_ps(vm, 1));
        m4 = _mm_max_ps(m4, _mm_movehl_ps(m4, m4));
        m4 = _mm_max_ss(m4, _mm_shuffle_ps(m4, m4, 1));
        float m = _mm_cvtss_f32(m4);
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) &&
            _mm_movemask_epi8(_mm_cmpeq_epi32(_mm_min_epu32(pz_lo, pz_hi), vz)) != 0)
            return 0.0f;
        return m;
    }
#elif defined(__SSE2__)
    if (axis_len >= 4) {
        const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
        const __m128i vinf = _mm_set1_epi32(0x7f800000);
        const __m128i vz = _mm_setzero_si128();
        __m128 vm0 = _mm_set1_ps(-INFINITY), vm1 = vm0;
        __m128i pz = vz;
        int64_t a = 0;
        for (; a + 8 <= axis_len; a += 8) {
            __m128 v0 = _mm_loadu_ps(base + a), v1 = _mm_loadu_ps(base + a + 4);
            __m128i v0i = _mm_castps_si128(v0), v1i = _mm_castps_si128(v1);
            __m128i nm = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(v0i, v7fff), vinf),
                                      _mm_cmpgt_epi32(_mm_and_si128(v1i, v7fff), vinf));
            if (__builtin_expect(_mm_movemask_epi8(nm) != 0, 0)) return (float)NAN;
            pz = _mm_or_si128(pz, _mm_or_si128(_mm_cmpeq_epi32(v0i, vz), _mm_cmpeq_epi32(v1i, vz)));
            __asm__("" : "+x"(v0), "+x"(v1));
            vm0 = _mm_max_ps(vm0, v0);
            vm1 = _mm_max_ps(vm1, v1);
        }
        if (a < axis_len) {
            __m128 v0 = _mm_loadu_ps(base + axis_len - 4);
            __m128 v1 = (axis_len - a > 4) ? _mm_loadu_ps(base + a) : v0;
            __m128i v0i = _mm_castps_si128(v0), v1i = _mm_castps_si128(v1);
            __m128i nm = _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(v0i, v7fff), vinf),
                                      _mm_cmpgt_epi32(_mm_and_si128(v1i, v7fff), vinf));
            if (__builtin_expect(_mm_movemask_epi8(nm) != 0, 0)) return (float)NAN;
            pz = _mm_or_si128(pz, _mm_or_si128(_mm_cmpeq_epi32(v0i, vz), _mm_cmpeq_epi32(v1i, vz)));
            __asm__("" : "+x"(v0), "+x"(v1));
            vm0 = _mm_max_ps(vm0, v0);
            vm1 = _mm_max_ps(vm1, v1);
        }
        __m128 vm = _mm_max_ps(vm0, vm1);
        vm = _mm_max_ps(vm, _mm_movehl_ps(vm, vm));
        vm = _mm_max_ss(vm, _mm_shuffle_ps(vm, vm, 1));
        float m = _mm_cvtss_f32(vm);
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) && _mm_movemask_epi8(pz) != 0)
            return 0.0f;
        return m;
    }
#endif
    if (axis_len < 8) {
#if defined(__GNUC__) || defined(__clang__)
        uint32_t u0 = rt_f32_bits(base[0]);
        if (__builtin_expect((u0 & 0x7fffffffu) > 0x7f800000u, 0)) return (float)NAN;
        uint32_t has_pz = (u0 == 0u);
        float m = base[0];
        for (int64_t a = 1; a < axis_len; ++a) {
            uint32_t u = rt_f32_bits(base[a]);
            if (__builtin_expect((u & 0x7fffffffu) > 0x7f800000u, 0)) return (float)NAN;
            has_pz |= (uint32_t)(u == 0u);
            float v = base[a];
#if defined(__aarch64__)
            __asm__("" : "+w"(v));
#elif defined(__x86_64__) || defined(__SSE__)
            __asm__("" : "+x"(v));
#else
            __asm__("" : "+g"(v));
#endif
            if (v > m) m = v;
        }
        if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) && has_pz) return 0.0f;
        return m;
#else
        int32_t kmx = rt_f32_ord_key(rt_f32_bits(base[0])), kmn = kmx;
        for (int64_t a = 1; a < axis_len; ++a) {
            int32_t k = rt_f32_ord_key(rt_f32_bits(base[a]));
            if (k > kmx) kmx = k;
            if (k < kmn) kmn = k;
        }
        if (__builtin_expect(kmx > 0x7f800000 || kmn < (int32_t)0x807fffffu, 0)) return (float)NAN;
        return rt_f32_from_bits(rt_f32_unkey(kmx));
#endif
    }
#if defined(__GNUC__) || defined(__clang__)
    float m = -INFINITY;
    uint32_t has_pz = 0;
    for (int64_t a = 0; a < axis_len; ) {
        int64_t chunk = (axis_len - a > 256) ? 256 : (axis_len - a);
        uint32_t bad = 0;
        for (int64_t j = 0; j < chunk; ++j) {
            uint32_t u = rt_f32_bits(base[a + j]);
            bad |= (uint32_t)((u & 0x7fffffffu) > 0x7f800000u);
            has_pz |= (uint32_t)(u == 0u);
        }
        if (__builtin_expect(bad != 0, 0)) return (float)NAN;
        const float * __restrict__ pb = base + a;
        __asm__("" : "+r"(pb));
        float m0 = -INFINITY, m1 = -INFINITY, m2 = -INFINITY, m3 = -INFINITY;
        int64_t j = 0;
        for (; j + 4 <= chunk; j += 4) {
            float v0 = pb[j], v1 = pb[j + 1], v2 = pb[j + 2], v3 = pb[j + 3];
            if (v0 > m0) m0 = v0;
            if (v1 > m1) m1 = v1;
            if (v2 > m2) m2 = v2;
            if (v3 > m3) m3 = v3;
        }
        if (m1 > m0) m0 = m1;
        if (m3 > m2) m2 = m3;
        if (m2 > m0) m0 = m2;
        for (; j < chunk; ++j) {
            float v = pb[j];
            if (v > m0) m0 = v;
        }
        if (a == 0 || m0 > m) m = m0;
        a += chunk;
    }
    if (__builtin_expect(rt_f32_bits(m) == 0x80000000u, 0) && has_pz) return 0.0f;
    return m;
#else
    int32_t kmx0 = (int32_t)0x807fffffu, kmx1 = kmx0, kmx2 = kmx0, kmx3 = kmx0;
    int32_t kmn0 = 0x7f800000, kmn1 = kmn0, kmn2 = kmn0, kmn3 = kmn0;
    int64_t a = 0;
    for (; a + 4 <= axis_len; a += 4) {
        int32_t k0 = rt_f32_ord_key(rt_f32_bits(base[a]));
        int32_t k1 = rt_f32_ord_key(rt_f32_bits(base[a + 1]));
        int32_t k2 = rt_f32_ord_key(rt_f32_bits(base[a + 2]));
        int32_t k3 = rt_f32_ord_key(rt_f32_bits(base[a + 3]));
        kmx0 = k0 > kmx0 ? k0 : kmx0; kmn0 = k0 < kmn0 ? k0 : kmn0;
        kmx1 = k1 > kmx1 ? k1 : kmx1; kmn1 = k1 < kmn1 ? k1 : kmn1;
        kmx2 = k2 > kmx2 ? k2 : kmx2; kmn2 = k2 < kmn2 ? k2 : kmn2;
        kmx3 = k3 > kmx3 ? k3 : kmx3; kmn3 = k3 < kmn3 ? k3 : kmn3;
    }
    kmx0 = kmx1 > kmx0 ? kmx1 : kmx0; kmx2 = kmx3 > kmx2 ? kmx3 : kmx2; kmx0 = kmx2 > kmx0 ? kmx2 : kmx0;
    kmn0 = kmn1 < kmn0 ? kmn1 : kmn0; kmn2 = kmn3 < kmn2 ? kmn3 : kmn2; kmn0 = kmn2 < kmn0 ? kmn2 : kmn0;
    for (; a < axis_len; ++a) {
        int32_t k = rt_f32_ord_key(rt_f32_bits(base[a]));
        if (k > kmx0) kmx0 = k;
        if (k < kmn0) kmn0 = k;
    }
    if (__builtin_expect(kmx0 > 0x7f800000 || kmn0 < (int32_t)0x807fffffu, 0)) return (float)NAN;
    return rt_f32_from_bits(rt_f32_unkey(kmx0));
#endif
}

static inline double rt_reduce_max_row_f64(const double * __restrict__ base, int64_t axis_len) {
    if (axis_len == 1) return base[0];
#if defined(__AVX__)
    if (axis_len >= 4) {
        const __m128i vz = _mm_setzero_si128();
        __m256d vm0 = _mm256_set1_pd(-INFINITY), vm1 = vm0;
        __m128i pz = vz;
        int64_t a = 0;
        for (; a + 8 <= axis_len; a += 8) {
            __m256d v0 = _mm256_loadu_pd(base + a), v1 = _mm256_loadu_pd(base + a + 4);
            __m128i v0l = _mm_castpd_si128(_mm256_castpd256_pd128(v0));
            __m128i v0h = _mm_castpd_si128(_mm256_extractf128_pd(v0, 1));
            __m128i v1l = _mm_castpd_si128(_mm256_castpd256_pd128(v1));
            __m128i v1h = _mm_castpd_si128(_mm256_extractf128_pd(v1, 1));
            __m128i nm = _mm_or_si128(
                _mm_or_si128(rt_ops_f64_nan_128(v0l), rt_ops_f64_nan_128(v0h)),
                _mm_or_si128(rt_ops_f64_nan_128(v1l), rt_ops_f64_nan_128(v1h)));
            if (__builtin_expect(_mm_movemask_epi8(nm) != 0, 0)) return (double)NAN;
            pz = _mm_or_si128(pz, _mm_or_si128(
                _mm_or_si128(_mm_cmpeq_epi64(v0l, vz), _mm_cmpeq_epi64(v0h, vz)),
                _mm_or_si128(_mm_cmpeq_epi64(v1l, vz), _mm_cmpeq_epi64(v1h, vz))));
            __asm__("" : "+x"(v0), "+x"(v1));
            vm0 = _mm256_max_pd(vm0, v0);
            vm1 = _mm256_max_pd(vm1, v1);
        }
        if (a < axis_len) {
            __m256d v0 = _mm256_loadu_pd(base + axis_len - 4);
            __m256d v1 = (axis_len - a > 4) ? _mm256_loadu_pd(base + a) : v0;
            __m128i v0l = _mm_castpd_si128(_mm256_castpd256_pd128(v0));
            __m128i v0h = _mm_castpd_si128(_mm256_extractf128_pd(v0, 1));
            __m128i v1l = _mm_castpd_si128(_mm256_castpd256_pd128(v1));
            __m128i v1h = _mm_castpd_si128(_mm256_extractf128_pd(v1, 1));
            __m128i nm = _mm_or_si128(
                _mm_or_si128(rt_ops_f64_nan_128(v0l), rt_ops_f64_nan_128(v0h)),
                _mm_or_si128(rt_ops_f64_nan_128(v1l), rt_ops_f64_nan_128(v1h)));
            if (__builtin_expect(_mm_movemask_epi8(nm) != 0, 0)) return (double)NAN;
            pz = _mm_or_si128(pz, _mm_or_si128(
                _mm_or_si128(_mm_cmpeq_epi64(v0l, vz), _mm_cmpeq_epi64(v0h, vz)),
                _mm_or_si128(_mm_cmpeq_epi64(v1l, vz), _mm_cmpeq_epi64(v1h, vz))));
            __asm__("" : "+x"(v0), "+x"(v1));
            vm0 = _mm256_max_pd(vm0, v0);
            vm1 = _mm256_max_pd(vm1, v1);
        }
        __m256d vm = _mm256_max_pd(vm0, vm1);
        __m128d m2 = _mm_max_pd(_mm256_castpd256_pd128(vm), _mm256_extractf128_pd(vm, 1));
        m2 = _mm_max_sd(m2, _mm_unpackhi_pd(m2, m2));
        double m = _mm_cvtsd_f64(m2);
        if (__builtin_expect(rt_f64_bits(m) == UINT64_C(0x8000000000000000), 0) &&
            _mm_movemask_epi8(pz) != 0)
            return 0.0;
        return m;
    }
#elif defined(__SSE2__)
    if (axis_len >= 2) {
        const __m128i v7fff = _mm_set1_epi64x(INT64_C(0x7fffffffffffffff));
        const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
        __m128d vm0 = _mm_set1_pd(-INFINITY), vm1 = vm0, vm2 = vm0, vm3 = vm0;
        int64_t a = 0;
        for (; a + 8 <= axis_len; a += 8) {
            __m128d v0 = _mm_loadu_pd(base + a), v1 = _mm_loadu_pd(base + a + 2);
            __m128d v2 = _mm_loadu_pd(base + a + 4), v3 = _mm_loadu_pd(base + a + 6);
            __m128i v0i = _mm_castpd_si128(v0), v1i = _mm_castpd_si128(v1);
            __m128i v2i = _mm_castpd_si128(v2), v3i = _mm_castpd_si128(v3);
            __m128i nf = _mm_or_si128(
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(v0i, v7fff), vbias),
                             _mm_add_epi64(_mm_and_si128(v1i, v7fff), vbias)),
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(v2i, v7fff), vbias),
                             _mm_add_epi64(_mm_and_si128(v3i, v7fff), vbias)));
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(nf)) != 0, 0)) return (double)NAN;
            __asm__("" : "+x"(v0), "+x"(v1), "+x"(v2), "+x"(v3));
            vm0 = _mm_and_pd(_mm_max_pd(vm0, v0), _mm_max_pd(v0, vm0));
            vm1 = _mm_and_pd(_mm_max_pd(vm1, v1), _mm_max_pd(v1, vm1));
            vm2 = _mm_and_pd(_mm_max_pd(vm2, v2), _mm_max_pd(v2, vm2));
            vm3 = _mm_and_pd(_mm_max_pd(vm3, v3), _mm_max_pd(v3, vm3));
        }
        if (a < axis_len) {
            int64_t rem = axis_len - a;
            __m128d v0 = _mm_loadu_pd(base + axis_len - 2);
            __m128d v1 = (rem > 2) ? _mm_loadu_pd(base + a) : v0;
            __m128d v2 = (rem > 4) ? _mm_loadu_pd(base + a + 2) : v0;
            __m128d v3 = (rem > 6) ? _mm_loadu_pd(base + a + 4) : v0;
            __m128i v0i = _mm_castpd_si128(v0), v1i = _mm_castpd_si128(v1);
            __m128i v2i = _mm_castpd_si128(v2), v3i = _mm_castpd_si128(v3);
            __m128i nf = _mm_or_si128(
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(v0i, v7fff), vbias),
                             _mm_add_epi64(_mm_and_si128(v1i, v7fff), vbias)),
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(v2i, v7fff), vbias),
                             _mm_add_epi64(_mm_and_si128(v3i, v7fff), vbias)));
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(nf)) != 0, 0)) return (double)NAN;
            __asm__("" : "+x"(v0), "+x"(v1), "+x"(v2), "+x"(v3));
            vm0 = _mm_and_pd(_mm_max_pd(vm0, v0), _mm_max_pd(v0, vm0));
            vm1 = _mm_and_pd(_mm_max_pd(vm1, v1), _mm_max_pd(v1, vm1));
            vm2 = _mm_and_pd(_mm_max_pd(vm2, v2), _mm_max_pd(v2, vm2));
            vm3 = _mm_and_pd(_mm_max_pd(vm3, v3), _mm_max_pd(v3, vm3));
        }
        __m128d m01 = _mm_and_pd(_mm_max_pd(vm0, vm1), _mm_max_pd(vm1, vm0));
        __m128d m23 = _mm_and_pd(_mm_max_pd(vm2, vm3), _mm_max_pd(vm3, vm2));
        __m128d vm = _mm_and_pd(_mm_max_pd(m01, m23), _mm_max_pd(m23, m01));
        __m128d vh = _mm_unpackhi_pd(vm, vm);
        vm = _mm_and_pd(_mm_max_sd(vm, vh), _mm_max_sd(vh, vm));
        return _mm_cvtsd_f64(vm);
    }
#endif
    if (axis_len < 8) {
        int64_t kmx = rt_f64_ord_key(rt_f64_bits(base[0])), kmn = kmx;
        for (int64_t a = 1; a < axis_len; ++a) {
            int64_t k = rt_f64_ord_key(rt_f64_bits(base[a]));
            if (k > kmx) kmx = k;
            if (k < kmn) kmn = k;
        }
        if (__builtin_expect(kmx > INT64_C(0x7ff0000000000000) || kmn < (int64_t)UINT64_C(0x800fffffffffffff), 0))
            return (double)NAN;
        return rt_f64_from_bits(rt_f64_unkey(kmx));
    }
#if defined(__GNUC__) || defined(__clang__)
    double m = -INFINITY;
    uint64_t pz_acc = 0;
    for (int64_t a = 0; a < axis_len; ) {
        int64_t chunk = (axis_len - a > 256) ? 256 : (axis_len - a);
        uint64_t nan_acc = 0;
        for (int64_t j = 0; j < chunk; ++j) {
            uint64_t u;
            memcpy(&u, base + a + j, sizeof u);
            nan_acc |= (u & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff);
            pz_acc |= (u - UINT64_C(1)) & ~u;
        }
        if (__builtin_expect((nan_acc >> 63) != 0, 0)) return (double)NAN;
        const double * __restrict__ pb = base + a;
        __asm__("" : "+r"(pb));
        double m0 = -INFINITY, m1 = -INFINITY, m2 = -INFINITY, m3 = -INFINITY;
        int64_t j = 0;
        for (; j + 4 <= chunk; j += 4) {
            double v0 = pb[j], v1 = pb[j + 1], v2 = pb[j + 2], v3 = pb[j + 3];
            m0 = v0 > m0 ? v0 : m0;
            m1 = v1 > m1 ? v1 : m1;
            m2 = v2 > m2 ? v2 : m2;
            m3 = v3 > m3 ? v3 : m3;
        }
        m0 = m1 > m0 ? m1 : m0;
        m2 = m3 > m2 ? m3 : m2;
        m0 = m2 > m0 ? m2 : m0;
        for (; j < chunk; ++j) {
            double v = pb[j];
            m0 = v > m0 ? v : m0;
        }
        if (a == 0 || m0 > m) m = m0;
        a += chunk;
    }
    if (__builtin_expect(rt_f64_bits(m) == UINT64_C(0x8000000000000000), 0) && (pz_acc >> 63) != 0) return 0.0;
    return m;
#else
    int64_t kmx0 = (int64_t)UINT64_C(0x800fffffffffffff), kmx1 = kmx0, kmx2 = kmx0, kmx3 = kmx0;
    int64_t kmn0 = INT64_C(0x7ff0000000000000), kmn1 = kmn0, kmn2 = kmn0, kmn3 = kmn0;
    int64_t a = 0;
    for (; a + 4 <= axis_len; a += 4) {
        int64_t k0 = rt_f64_ord_key(rt_f64_bits(base[a]));
        int64_t k1 = rt_f64_ord_key(rt_f64_bits(base[a + 1]));
        int64_t k2 = rt_f64_ord_key(rt_f64_bits(base[a + 2]));
        int64_t k3 = rt_f64_ord_key(rt_f64_bits(base[a + 3]));
        kmx0 = k0 > kmx0 ? k0 : kmx0; kmn0 = k0 < kmn0 ? k0 : kmn0;
        kmx1 = k1 > kmx1 ? k1 : kmx1; kmn1 = k1 < kmn1 ? k1 : kmn1;
        kmx2 = k2 > kmx2 ? k2 : kmx2; kmn2 = k2 < kmn2 ? k2 : kmn2;
        kmx3 = k3 > kmx3 ? k3 : kmx3; kmn3 = k3 < kmn3 ? k3 : kmn3;
    }
    kmx0 = kmx1 > kmx0 ? kmx1 : kmx0; kmx2 = kmx3 > kmx2 ? kmx3 : kmx2; kmx0 = kmx2 > kmx0 ? kmx2 : kmx0;
    kmn0 = kmn1 < kmn0 ? kmn1 : kmn0; kmn2 = kmn3 < kmn2 ? kmn3 : kmn2; kmn0 = kmn2 < kmn0 ? kmn2 : kmn0;
    for (; a < axis_len; ++a) {
        int64_t k = rt_f64_ord_key(rt_f64_bits(base[a]));
        if (k > kmx0) kmx0 = k;
        if (k < kmn0) kmn0 = k;
    }
    if (__builtin_expect(kmx0 > INT64_C(0x7ff0000000000000) || kmn0 < (int64_t)UINT64_C(0x800fffffffffffff), 0))
        return (double)NAN;
    return rt_f64_from_bits(rt_f64_unkey(kmx0));
#endif
}

/* Register-resident scalar 1..4 column reduction for f32 (zero stack arrays, zero masked stores). */
static inline void rt_rmax_f32_cols_scalar(float * __restrict__ dst, const float * __restrict__ base,
                                           int64_t axis_len, int64_t inner, int64_t c, int64_t cnt,
                                           bool merge_dst) {
    const float *init = merge_dst ? dst : base;
    int64_t a_st = merge_dst ? 0 : 1;
#define RT_F32_FIN(MX, MN) ((MX) > 0x7f800000 || (MN) < (int32_t)0x807fffffu ? (float)NAN : rt_f32_from_bits(rt_f32_unkey(MX)))
    if (cnt == 4) {
        int32_t x0 = rt_f32_ord_key(rt_f32_bits(init[c])), n0 = x0;
        int32_t x1 = rt_f32_ord_key(rt_f32_bits(init[c + 1])), n1 = x1;
        int32_t x2 = rt_f32_ord_key(rt_f32_bits(init[c + 2])), n2 = x2;
        int32_t x3 = rt_f32_ord_key(rt_f32_bits(init[c + 3])), n3 = x3;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const float *s = base + a * inner + c;
            int32_t k0 = rt_f32_ord_key(rt_f32_bits(s[0])); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int32_t k1 = rt_f32_ord_key(rt_f32_bits(s[1])); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
            int32_t k2 = rt_f32_ord_key(rt_f32_bits(s[2])); x2 = k2 > x2 ? k2 : x2; n2 = k2 < n2 ? k2 : n2;
            int32_t k3 = rt_f32_ord_key(rt_f32_bits(s[3])); x3 = k3 > x3 ? k3 : x3; n3 = k3 < n3 ? k3 : n3;
        }
        dst[c] = RT_F32_FIN(x0, n0); dst[c + 1] = RT_F32_FIN(x1, n1);
        dst[c + 2] = RT_F32_FIN(x2, n2); dst[c + 3] = RT_F32_FIN(x3, n3);
    } else if (cnt == 3) {
        int32_t x0 = rt_f32_ord_key(rt_f32_bits(init[c])), n0 = x0;
        int32_t x1 = rt_f32_ord_key(rt_f32_bits(init[c + 1])), n1 = x1;
        int32_t x2 = rt_f32_ord_key(rt_f32_bits(init[c + 2])), n2 = x2;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const float *s = base + a * inner + c;
            int32_t k0 = rt_f32_ord_key(rt_f32_bits(s[0])); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int32_t k1 = rt_f32_ord_key(rt_f32_bits(s[1])); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
            int32_t k2 = rt_f32_ord_key(rt_f32_bits(s[2])); x2 = k2 > x2 ? k2 : x2; n2 = k2 < n2 ? k2 : n2;
        }
        dst[c] = RT_F32_FIN(x0, n0); dst[c + 1] = RT_F32_FIN(x1, n1); dst[c + 2] = RT_F32_FIN(x2, n2);
    } else if (cnt == 2) {
        int32_t x0 = rt_f32_ord_key(rt_f32_bits(init[c])), n0 = x0;
        int32_t x1 = rt_f32_ord_key(rt_f32_bits(init[c + 1])), n1 = x1;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const float *s = base + a * inner + c;
            int32_t k0 = rt_f32_ord_key(rt_f32_bits(s[0])); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int32_t k1 = rt_f32_ord_key(rt_f32_bits(s[1])); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
        }
        dst[c] = RT_F32_FIN(x0, n0); dst[c + 1] = RT_F32_FIN(x1, n1);
    } else if (cnt == 1) {
        int32_t x0 = rt_f32_ord_key(rt_f32_bits(init[c])), n0 = x0;
        for (int64_t a = a_st; a < axis_len; ++a) {
            int32_t k0 = rt_f32_ord_key(rt_f32_bits(base[a * inner + c]));
            x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
        }
        dst[c] = RT_F32_FIN(x0, n0);
    }
#undef RT_F32_FIN
}

/* Register-resident scalar 1..4 column reduction for f64 (zero stack arrays, zero masked stores). */
static inline void rt_rmax_f64_cols_scalar(double * __restrict__ dst, const double * __restrict__ base,
                                           int64_t axis_len, int64_t inner, int64_t c, int64_t cnt,
                                           bool merge_dst) {
    const double *init = merge_dst ? dst : base;
    int64_t a_st = merge_dst ? 0 : 1;
#define RT_F64_FIN(MX, MN) ((MX) > INT64_C(0x7ff0000000000000) || (MN) < (int64_t)UINT64_C(0x800fffffffffffff) ? (double)NAN : rt_f64_from_bits(rt_f64_unkey(MX)))
    if (cnt == 4) {
        int64_t x0 = rt_f64_ord_key(rt_f64_bits(init[c])), n0 = x0;
        int64_t x1 = rt_f64_ord_key(rt_f64_bits(init[c + 1])), n1 = x1;
        int64_t x2 = rt_f64_ord_key(rt_f64_bits(init[c + 2])), n2 = x2;
        int64_t x3 = rt_f64_ord_key(rt_f64_bits(init[c + 3])), n3 = x3;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const double *s = base + a * inner + c;
            int64_t k0 = rt_f64_ord_key(rt_f64_bits(s[0])); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int64_t k1 = rt_f64_ord_key(rt_f64_bits(s[1])); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
            int64_t k2 = rt_f64_ord_key(rt_f64_bits(s[2])); x2 = k2 > x2 ? k2 : x2; n2 = k2 < n2 ? k2 : n2;
            int64_t k3 = rt_f64_ord_key(rt_f64_bits(s[3])); x3 = k3 > x3 ? k3 : x3; n3 = k3 < n3 ? k3 : n3;
        }
        dst[c] = RT_F64_FIN(x0, n0); dst[c + 1] = RT_F64_FIN(x1, n1);
        dst[c + 2] = RT_F64_FIN(x2, n2); dst[c + 3] = RT_F64_FIN(x3, n3);
    } else if (cnt == 3) {
        int64_t x0 = rt_f64_ord_key(rt_f64_bits(init[c])), n0 = x0;
        int64_t x1 = rt_f64_ord_key(rt_f64_bits(init[c + 1])), n1 = x1;
        int64_t x2 = rt_f64_ord_key(rt_f64_bits(init[c + 2])), n2 = x2;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const double *s = base + a * inner + c;
            int64_t k0 = rt_f64_ord_key(rt_f64_bits(s[0])); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int64_t k1 = rt_f64_ord_key(rt_f64_bits(s[1])); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
            int64_t k2 = rt_f64_ord_key(rt_f64_bits(s[2])); x2 = k2 > x2 ? k2 : x2; n2 = k2 < n2 ? k2 : n2;
        }
        dst[c] = RT_F64_FIN(x0, n0); dst[c + 1] = RT_F64_FIN(x1, n1); dst[c + 2] = RT_F64_FIN(x2, n2);
    } else if (cnt == 2) {
        int64_t x0 = rt_f64_ord_key(rt_f64_bits(init[c])), n0 = x0;
        int64_t x1 = rt_f64_ord_key(rt_f64_bits(init[c + 1])), n1 = x1;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const double *s = base + a * inner + c;
            int64_t k0 = rt_f64_ord_key(rt_f64_bits(s[0])); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int64_t k1 = rt_f64_ord_key(rt_f64_bits(s[1])); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
        }
        dst[c] = RT_F64_FIN(x0, n0); dst[c + 1] = RT_F64_FIN(x1, n1);
    } else if (cnt == 1) {
        int64_t x0 = rt_f64_ord_key(rt_f64_bits(init[c])), n0 = x0;
        for (int64_t a = a_st; a < axis_len; ++a) {
            int64_t k0 = rt_f64_ord_key(rt_f64_bits(base[a * inner + c]));
            x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
        }
        dst[c] = RT_F64_FIN(x0, n0);
    }
#undef RT_F64_FIN
}

#if defined(__AVX__)
/* AVX1 16-float register-resident strip: row 0 outside loop, 2-row pairwise unroll (halves critical
 * path latency and NaN-screen branches), exact +0.0 > -0.0 via and(max,max) with zero spills. */
static inline void rt_rmax_f32_avx1_strip16(float * __restrict__ dst, const float * __restrict__ base,
                                            int64_t axis_len, int64_t inner, int64_t c, bool merge_dst) {
    const __m256 v7fff_ps = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fffffff));
    const __m128i vinf = _mm_set1_epi32(0x7f800000);
    const float *init = merge_dst ? dst : base;
    __m256 i0 = _mm256_loadu_ps(init + c), i1 = _mm256_loadu_ps(init + c + 8);
    __m256 ia0 = _mm256_and_ps(i0, v7fff_ps), ia1 = _mm256_and_ps(i1, v7fff_ps);
    __m128i n0l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(ia0)), vinf);
    __m128i n0h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(ia0, 1)), vinf);
    __m128i n1l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(ia1)), vinf);
    __m128i n1h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(ia1, 1)), vinf);
    int any_nan = _mm_movemask_epi8(_mm_or_si128(_mm_or_si128(n0l, n0h), _mm_or_si128(n1l, n1h))) != 0;
    __m256 any0 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(n0l), n0h, 1));
    __m256 any1 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(n1l), n1h, 1));
    __m256 m0 = _mm256_andnot_ps(any0, i0), m1 = _mm256_andnot_ps(any1, i1);
    int64_t a = merge_dst ? 0 : 1;
    for (; a + 1 < axis_len; a += 2) {
        const float *src0 = base + a * inner + c;
        const float *src1 = src0 + inner;
        __m256 u0 = _mm256_loadu_ps(src0), u1 = _mm256_loadu_ps(src0 + 8);
        __m256 w0 = _mm256_loadu_ps(src1), w1 = _mm256_loadu_ps(src1 + 8);
        __m256 au0 = _mm256_and_ps(u0, v7fff_ps), au1 = _mm256_and_ps(u1, v7fff_ps);
        __m256 aw0 = _mm256_and_ps(w0, v7fff_ps), aw1 = _mm256_and_ps(w1, v7fff_ps);
        __m128i ml = _mm_max_epi32(
            _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(au0)), _mm_castps_si128(_mm256_castps256_ps128(au1))),
            _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(aw0)), _mm_castps_si128(_mm256_castps256_ps128(aw1))));
        __m128i mh = _mm_max_epi32(
            _mm_max_epi32(_mm_castps_si128(_mm256_extractf128_ps(au0, 1)), _mm_castps_si128(_mm256_extractf128_ps(au1, 1))),
            _mm_max_epi32(_mm_castps_si128(_mm256_extractf128_ps(aw0, 1)), _mm_castps_si128(_mm256_extractf128_ps(aw1, 1))));
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) == 0, 1)) {
            __asm__("" : "+x"(u0), "+x"(u1), "+x"(w0), "+x"(w1));
            __m256 p0 = _mm256_and_ps(_mm256_max_ps(u0, w0), _mm256_max_ps(w0, u0));
            __m256 p1 = _mm256_and_ps(_mm256_max_ps(u1, w1), _mm256_max_ps(w1, u1));
            m0 = _mm256_and_ps(_mm256_max_ps(m0, p0), _mm256_max_ps(p0, m0));
            m1 = _mm256_and_ps(_mm256_max_ps(m1, p1), _mm256_max_ps(p1, m1));
        } else {
            __asm__("" : "+x"(u0), "+x"(u1), "+x"(w0), "+x"(w1));
            __m256 bu0 = _mm256_and_ps(u0, v7fff_ps), bu1 = _mm256_and_ps(u1, v7fff_ps);
            __m256 bw0 = _mm256_and_ps(w0, v7fff_ps), bw1 = _mm256_and_ps(w1, v7fff_ps);
            __m128i eu0l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(bu0)), vinf);
            __m128i eu0h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(bu0, 1)), vinf);
            __m128i eu1l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(bu1)), vinf);
            __m128i eu1h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(bu1, 1)), vinf);
            __m128i ew0l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(bw0)), vinf);
            __m128i ew0h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(bw0, 1)), vinf);
            __m128i ew1l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(bw1)), vinf);
            __m128i ew1h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(bw1, 1)), vinf);
            __m256 eu0 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(eu0l), eu0h, 1));
            __m256 eu1 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(eu1l), eu1h, 1));
            __m256 ew0 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(ew0l), ew0h, 1));
            __m256 ew1 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(ew1l), ew1h, 1));
            any0 = _mm256_or_ps(any0, _mm256_or_ps(eu0, ew0));
            any1 = _mm256_or_ps(any1, _mm256_or_ps(eu1, ew1));
            any_nan = 1;
            __m256 cu0 = _mm256_andnot_ps(eu0, u0), cu1 = _mm256_andnot_ps(eu1, u1);
            __m256 cw0 = _mm256_andnot_ps(ew0, w0), cw1 = _mm256_andnot_ps(ew1, w1);
            __m256 p0 = _mm256_and_ps(_mm256_max_ps(cu0, cw0), _mm256_max_ps(cw0, cu0));
            __m256 p1 = _mm256_and_ps(_mm256_max_ps(cu1, cw1), _mm256_max_ps(cw1, cu1));
            m0 = _mm256_and_ps(_mm256_max_ps(m0, p0), _mm256_max_ps(p0, m0));
            m1 = _mm256_and_ps(_mm256_max_ps(m1, p1), _mm256_max_ps(p1, m1));
        }
    }
    if (a < axis_len) {
        const float *src = base + a * inner + c;
        __m256 v0 = _mm256_loadu_ps(src), v1 = _mm256_loadu_ps(src + 8);
        __m256 a0 = _mm256_and_ps(v0, v7fff_ps), a1 = _mm256_and_ps(v1, v7fff_ps);
        __m128i e0l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(a0)), vinf);
        __m128i e0h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(a0, 1)), vinf);
        __m128i e1l = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(a1)), vinf);
        __m128i e1h = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(a1, 1)), vinf);
        if (_mm_movemask_epi8(_mm_or_si128(_mm_or_si128(e0l, e0h), _mm_or_si128(e1l, e1h))) != 0) any_nan = 1;
        __m256 e0 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(e0l), e0h, 1));
        __m256 e1 = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(e1l), e1h, 1));
        any0 = _mm256_or_ps(any0, e0);
        any1 = _mm256_or_ps(any1, e1);
        __m256 c0 = _mm256_andnot_ps(e0, v0), c1 = _mm256_andnot_ps(e1, v1);
        m0 = _mm256_and_ps(_mm256_max_ps(m0, c0), _mm256_max_ps(c0, m0));
        m1 = _mm256_and_ps(_mm256_max_ps(m1, c1), _mm256_max_ps(c1, m1));
    }
    if (__builtin_expect(any_nan, 0)) {
        const __m256 vqnan = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000));
        m0 = _mm256_or_ps(_mm256_andnot_ps(any0, m0), _mm256_and_ps(any0, vqnan));
        m1 = _mm256_or_ps(_mm256_andnot_ps(any1, m1), _mm256_and_ps(any1, vqnan));
    }
    _mm256_storeu_ps(dst + c, m0);
    _mm256_storeu_ps(dst + c + 8, m1);
}

/* AVX1 8-float register-resident strip: row 0 outside loop, fast NaN screen, two-order max+AND. */
static inline void rt_rmax_f32_avx1_strip8(float * __restrict__ dst, const float * __restrict__ base,
                                           int64_t axis_len, int64_t inner, int64_t c, bool merge_dst) {
    const __m256 v7fff_ps = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fffffff));
    const __m128i vinf = _mm_set1_epi32(0x7f800000);
    const float *init = merge_dst ? dst : base;
    __m256 i0 = _mm256_loadu_ps(init + c);
    __m256 ia0 = _mm256_and_ps(i0, v7fff_ps);
    __m128i nlo = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(ia0)), vinf);
    __m128i nhi = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(ia0, 1)), vinf);
    int any_nan = _mm_movemask_epi8(_mm_or_si128(nlo, nhi)) != 0;
    __m256 any = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(nlo), nhi, 1));
    __m256 m = _mm256_andnot_ps(any, i0);
    int64_t a = merge_dst ? 0 : 1;
    for (; a + 1 < axis_len; a += 2) {
        const float *src0 = base + a * inner + c;
        __m256 u = _mm256_loadu_ps(src0), w = _mm256_loadu_ps(src0 + inner);
        __m256 au = _mm256_and_ps(u, v7fff_ps), aw = _mm256_and_ps(w, v7fff_ps);
        __m128i ml = _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(au)),
                                   _mm_castps_si128(_mm256_castps256_ps128(aw)));
        __m128i mh = _mm_max_epi32(_mm_castps_si128(_mm256_extractf128_ps(au, 1)),
                                   _mm_castps_si128(_mm256_extractf128_ps(aw, 1)));
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) == 0, 1)) {
            __asm__("" : "+x"(u), "+x"(w));
            __m256 p = _mm256_and_ps(_mm256_max_ps(u, w), _mm256_max_ps(w, u));
            m = _mm256_and_ps(_mm256_max_ps(m, p), _mm256_max_ps(p, m));
        } else {
            __asm__("" : "+x"(u), "+x"(w));
            __m256 bu = _mm256_and_ps(u, v7fff_ps), bw = _mm256_and_ps(w, v7fff_ps);
            __m128i eul = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(bu)), vinf);
            __m128i euh = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(bu, 1)), vinf);
            __m128i ewl = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(bw)), vinf);
            __m128i ewh = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(bw, 1)), vinf);
            __m256 eu = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(eul), euh, 1));
            __m256 ew = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(ewl), ewh, 1));
            any = _mm256_or_ps(any, _mm256_or_ps(eu, ew));
            any_nan = 1;
            __m256 cu = _mm256_andnot_ps(eu, u), cw = _mm256_andnot_ps(ew, w);
            __m256 p = _mm256_and_ps(_mm256_max_ps(cu, cw), _mm256_max_ps(cw, cu));
            m = _mm256_and_ps(_mm256_max_ps(m, p), _mm256_max_ps(p, m));
        }
    }
    if (a < axis_len) {
        __m256 v = _mm256_loadu_ps(base + a * inner + c);
        __m256 av = _mm256_and_ps(v, v7fff_ps);
        __m128i el = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_castps256_ps128(av)), vinf);
        __m128i eh = _mm_cmpgt_epi32(_mm_castps_si128(_mm256_extractf128_ps(av, 1)), vinf);
        if (_mm_movemask_epi8(_mm_or_si128(el, eh)) != 0) any_nan = 1;
        __m256 nm = _mm256_castsi256_ps(_mm256_insertf128_si256(_mm256_castsi128_si256(el), eh, 1));
        any = _mm256_or_ps(any, nm);
        __m256 cv = _mm256_andnot_ps(nm, v);
        m = _mm256_and_ps(_mm256_max_ps(m, cv), _mm256_max_ps(cv, m));
    }
    if (__builtin_expect(any_nan, 0)) {
        const __m256 vqnan = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fc00000));
        m = _mm256_or_ps(_mm256_andnot_ps(any, m), _mm256_and_ps(any, vqnan));
    }
    _mm256_storeu_ps(dst + c, m);
}

/* AVX1 8-double register-resident strip: row 0 outside loop, 2-row pairwise unroll, exact 64-bit
 * PADDQ NaN screen (0 false positives on +-Inf), two-order and(max,max) with zero spills. */
static inline void rt_rmax_f64_avx1_strip8(double * __restrict__ dst, const double * __restrict__ base,
                                           int64_t axis_len, int64_t inner, int64_t c, bool merge_dst) {
    const __m256d v7fff_256 = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7fffffffffffffff)));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    const double *init = merge_dst ? dst : base;
    __m256d i0 = _mm256_loadu_pd(init + c), i1 = _mm256_loadu_pd(init + c + 4);
    __m128i n0l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(i0)));
    __m128i n0h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(i0, 1)));
    __m128i n1l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(i1)));
    __m128i n1h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(i1, 1)));
    int any_nan = _mm_movemask_epi8(_mm_or_si128(_mm_or_si128(n0l, n0h), _mm_or_si128(n1l, n1h))) != 0;
    __m256d any0 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(n0l), n0h, 1));
    __m256d any1 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(n1l), n1h, 1));
    __m256d m0 = _mm256_andnot_pd(any0, i0), m1 = _mm256_andnot_pd(any1, i1);
    int64_t a = merge_dst ? 0 : 1;
    for (; a + 1 < axis_len; a += 2) {
        const double *src0 = base + a * inner + c;
        const double *src1 = src0 + inner;
        __m256d u0 = _mm256_loadu_pd(src0), u1 = _mm256_loadu_pd(src0 + 4);
        __m256d w0 = _mm256_loadu_pd(src1), w1 = _mm256_loadu_pd(src1 + 4);
        __m256d au0 = _mm256_and_pd(u0, v7fff_256), au1 = _mm256_and_pd(u1, v7fff_256);
        __m256d aw0 = _mm256_and_pd(w0, v7fff_256), aw1 = _mm256_and_pd(w1, v7fff_256);
        __m128i sl = _mm_or_si128(
            _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(au0)), vbias),
                         _mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(au1)), vbias)),
            _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(aw0)), vbias),
                         _mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(aw1)), vbias)));
        __m128i sh = _mm_or_si128(
            _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(au0, 1)), vbias),
                         _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(au1, 1)), vbias)),
            _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(aw0, 1)), vbias),
                         _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(aw1, 1)), vbias)));
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) == 0, 1)) {
            __asm__("" : "+x"(u0), "+x"(u1), "+x"(w0), "+x"(w1));
            __m256d p0 = _mm256_and_pd(_mm256_max_pd(u0, w0), _mm256_max_pd(w0, u0));
            __m256d p1 = _mm256_and_pd(_mm256_max_pd(u1, w1), _mm256_max_pd(w1, u1));
            m0 = _mm256_and_pd(_mm256_max_pd(m0, p0), _mm256_max_pd(p0, m0));
            m1 = _mm256_and_pd(_mm256_max_pd(m1, p1), _mm256_max_pd(p1, m1));
        } else {
            __m128i eu0l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(u0)));
            __m128i eu0h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(u0, 1)));
            __m128i eu1l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(u1)));
            __m128i eu1h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(u1, 1)));
            __m128i ew0l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(w0)));
            __m128i ew0h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(w0, 1)));
            __m128i ew1l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(w1)));
            __m128i ew1h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(w1, 1)));
            any_nan = 1;
            __m256d eu0 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(eu0l), eu0h, 1));
            __m256d eu1 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(eu1l), eu1h, 1));
            __m256d ew0 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(ew0l), ew0h, 1));
            __m256d ew1 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(ew1l), ew1h, 1));
            any0 = _mm256_or_pd(any0, _mm256_or_pd(eu0, ew0));
            any1 = _mm256_or_pd(any1, _mm256_or_pd(eu1, ew1));
            __m256d cu0 = _mm256_andnot_pd(eu0, u0), cu1 = _mm256_andnot_pd(eu1, u1);
            __m256d cw0 = _mm256_andnot_pd(ew0, w0), cw1 = _mm256_andnot_pd(ew1, w1);
            __m256d p0 = _mm256_and_pd(_mm256_max_pd(cu0, cw0), _mm256_max_pd(cw0, cu0));
            __m256d p1 = _mm256_and_pd(_mm256_max_pd(cu1, cw1), _mm256_max_pd(cw1, cu1));
            m0 = _mm256_and_pd(_mm256_max_pd(m0, p0), _mm256_max_pd(p0, m0));
            m1 = _mm256_and_pd(_mm256_max_pd(m1, p1), _mm256_max_pd(p1, m1));
        }
    }
    if (a < axis_len) {
        const double *src = base + a * inner + c;
        __m256d v0 = _mm256_loadu_pd(src), v1 = _mm256_loadu_pd(src + 4);
        __m128i e0l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(v0)));
        __m128i e0h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(v0, 1)));
        __m128i e1l = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(v1)));
        __m128i e1h = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(v1, 1)));
        if (_mm_movemask_epi8(_mm_or_si128(_mm_or_si128(e0l, e0h), _mm_or_si128(e1l, e1h))) != 0) any_nan = 1;
        __m256d e0 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(e0l), e0h, 1));
        __m256d e1 = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(e1l), e1h, 1));
        any0 = _mm256_or_pd(any0, e0);
        any1 = _mm256_or_pd(any1, e1);
        __m256d c0 = _mm256_andnot_pd(e0, v0), c1 = _mm256_andnot_pd(e1, v1);
        m0 = _mm256_and_pd(_mm256_max_pd(m0, c0), _mm256_max_pd(c0, m0));
        m1 = _mm256_and_pd(_mm256_max_pd(m1, c1), _mm256_max_pd(c1, m1));
    }
    if (__builtin_expect(any_nan, 0)) {
        const __m256d vqnan = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7ff8000000000000)));
        m0 = _mm256_or_pd(_mm256_andnot_pd(any0, m0), _mm256_and_pd(any0, vqnan));
        m1 = _mm256_or_pd(_mm256_andnot_pd(any1, m1), _mm256_and_pd(any1, vqnan));
    }
    _mm256_storeu_pd(dst + c, m0);
    _mm256_storeu_pd(dst + c + 4, m1);
}

/* AVX1 4-double register-resident strip: row 0 outside loop, 2-row pairwise unroll, exact 64-bit PADDQ screen. */
static inline void rt_rmax_f64_avx1_strip4(double * __restrict__ dst, const double * __restrict__ base,
                                           int64_t axis_len, int64_t inner, int64_t c, bool merge_dst) {
    const __m256d v7fff_256 = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7fffffffffffffff)));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    const double *init = merge_dst ? dst : base;
    __m256d i0 = _mm256_loadu_pd(init + c);
    __m128i nlo = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(i0)));
    __m128i nhi = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(i0, 1)));
    int any_nan = _mm_movemask_epi8(_mm_or_si128(nlo, nhi)) != 0;
    __m256d any = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(nlo), nhi, 1));
    __m256d m = _mm256_andnot_pd(any, i0);
    int64_t a = merge_dst ? 0 : 1;
    for (; a + 1 < axis_len; a += 2) {
        const double *src0 = base + a * inner + c;
        __m256d u = _mm256_loadu_pd(src0), w = _mm256_loadu_pd(src0 + inner);
        __m256d au = _mm256_and_pd(u, v7fff_256), aw = _mm256_and_pd(w, v7fff_256);
        __m128i sl = _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(au)), vbias),
                                  _mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(aw)), vbias));
        __m128i sh = _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(au, 1)), vbias),
                                  _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(aw, 1)), vbias));
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) == 0, 1)) {
            __asm__("" : "+x"(u), "+x"(w));
            __m256d p = _mm256_and_pd(_mm256_max_pd(u, w), _mm256_max_pd(w, u));
            m = _mm256_and_pd(_mm256_max_pd(m, p), _mm256_max_pd(p, m));
        } else {
            __m128i eul = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(u)));
            __m128i euh = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(u, 1)));
            __m128i ewl = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(w)));
            __m128i ewh = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(w, 1)));
            any_nan = 1;
            __m256d eu = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(eul), euh, 1));
            __m256d ew = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(ewl), ewh, 1));
            any = _mm256_or_pd(any, _mm256_or_pd(eu, ew));
            __m256d cu = _mm256_andnot_pd(eu, u), cw = _mm256_andnot_pd(ew, w);
            __m256d p = _mm256_and_pd(_mm256_max_pd(cu, cw), _mm256_max_pd(cw, cu));
            m = _mm256_and_pd(_mm256_max_pd(m, p), _mm256_max_pd(p, m));
        }
    }
    if (a < axis_len) {
        __m256d v = _mm256_loadu_pd(base + a * inner + c);
        __m128i el = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_castpd256_pd128(v)));
        __m128i eh = rt_ops_f64_nan_128(_mm_castpd_si128(_mm256_extractf128_pd(v, 1)));
        if (_mm_movemask_epi8(_mm_or_si128(el, eh)) != 0) any_nan = 1;
        __m256d nm = _mm256_castsi256_pd(_mm256_insertf128_si256(_mm256_castsi128_si256(el), eh, 1));
        any = _mm256_or_pd(any, nm);
        __m256d cv = _mm256_andnot_pd(nm, v);
        m = _mm256_and_pd(_mm256_max_pd(m, cv), _mm256_max_pd(cv, m));
    }
    if (__builtin_expect(any_nan, 0)) {
        const __m256d vqnan = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7ff8000000000000)));
        m = _mm256_or_pd(_mm256_andnot_pd(any, m), _mm256_and_pd(any, vqnan));
    }
    _mm256_storeu_pd(dst + c, m);
}
#endif

static inline void rt_reduce_max_inner_f32(float * __restrict__ dst, const float * __restrict__ base,
                                           int64_t axis_len, int64_t inner) {
    if (axis_len == 1) {
        memcpy(dst, base, (size_t)inner * sizeof(float));
        return;
    }
#if defined(__AVX__)
    if (inner <= 4) {
        rt_rmax_f32_cols_scalar(dst, base, axis_len, inner, 0, inner, false);
        return;
    }
    if (inner == 8) {
        rt_rmax_f32_avx1_strip8(dst, base, axis_len, 8, 0, false);
        return;
    }
    if (inner == 16) {
        rt_rmax_f32_avx1_strip16(dst, base, axis_len, 16, 0, false);
        return;
    }
    const __m128i vinf = _mm_set1_epi32(0x7f800000);
    const __m256 v7fff_ps = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fffffff));
    int64_t full = inner & ~INT64_C(7);
    int64_t nan_a = -1, nan_i = 0;
    if (inner < 8) {
        /* Single-pass 2 overlapping XMM accumulators for inner = 5..7. */
        const __m128i v7fff_128 = _mm_set1_epi32(0x7fffffff);
        const int64_t off1 = inner - 4;
        __m128i r0 = _mm_loadu_si128((const __m128i *)(const void *)base);
        __m128i r1 = _mm_loadu_si128((const __m128i *)(const void *)(base + off1));
        __m128i mx0 = _mm_max_epi32(_mm_and_si128(r0, v7fff_128), _mm_and_si128(r1, v7fff_128));
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(mx0, vinf)) != 0, 0)) {
            nan_a = 0; nan_i = 0; goto f32_avx1_nan_fb;
        }
        __m128 m0 = _mm_castsi128_ps(r0), m1 = _mm_castsi128_ps(r1);
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            __m128i s0 = _mm_loadu_si128((const __m128i *)(const void *)src);
            __m128i s1 = _mm_loadu_si128((const __m128i *)(const void *)(src + off1));
            __m128i mx = _mm_max_epi32(_mm_and_si128(s0, v7fff_128), _mm_and_si128(s1, v7fff_128));
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(mx, vinf)) != 0, 0)) {
                _mm_storeu_ps(dst, m0); _mm_storeu_ps(dst + off1, m1);
                nan_a = a; nan_i = 0; goto f32_avx1_nan_fb;
            }
            __m128 f0 = _mm_castsi128_ps(s0), f1 = _mm_castsi128_ps(s1);
            __asm__("" : "+x"(f0), "+x"(f1));
            m0 = _mm_and_ps(_mm_max_ps(m0, f0), _mm_max_ps(f0, m0));
            m1 = _mm_and_ps(_mm_max_ps(m1, f1), _mm_max_ps(f1, m1));
        }
        _mm_storeu_ps(dst, m0); _mm_storeu_ps(dst + off1, m1);
        return;
    }
    if (inner <= 48) {
        /* Single-pass register-resident overlapping YMM accumulators (2..6 YMMs): zero DRAM multi-pass
         * and zero 1 MiB cliff, with exact f32 NaN screen (0 false positives on +-Inf). */
        const int64_t off_last = inner - 8;
#define RT_AVX1_F32_SCR_INIT(V, ML, MH)                                                         \
        do {                                                                                    \
            __m256 a_ = _mm256_and_ps((V), v7fff_ps);                                           \
            (ML) = _mm_castps_si128(_mm256_castps256_ps128(a_));                                \
            (MH) = _mm_castps_si128(_mm256_extractf128_ps(a_, 1));                              \
        } while (0)
#define RT_AVX1_F32_SCR_ADD(V, ML, MH)                                                          \
        do {                                                                                    \
            __m256 a_ = _mm256_and_ps((V), v7fff_ps);                                           \
            (ML) = _mm_max_epi32((ML), _mm_castps_si128(_mm256_castps256_ps128(a_)));           \
            (MH) = _mm_max_epi32((MH), _mm_castps_si128(_mm256_extractf128_ps(a_, 1)));         \
        } while (0)
#define RT_AVX1_F32_UPD(M, P)                                                                   \
        do { __m256 f_ = _mm256_loadu_ps(P); (M) = _mm256_and_ps(_mm256_max_ps((M), f_), _mm256_max_ps(f_, (M))); } while (0)
        if (inner <= 16) {
            __m256 m0 = _mm256_loadu_ps(base), m1 = _mm256_loadu_ps(base + off_last);
            __m128i ml, mh;
            RT_AVX1_F32_SCR_INIT(m0, ml, mh); RT_AVX1_F32_SCR_ADD(m1, ml, mh);
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f32_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const float *src = base + a * inner;
                __m256 s0 = _mm256_loadu_ps(src), s1 = _mm256_loadu_ps(src + off_last);
                RT_AVX1_F32_SCR_INIT(s0, ml, mh); RT_AVX1_F32_SCR_ADD(s1, ml, mh);
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                    _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + off_last, m1);
                    nan_a = a; nan_i = 0; goto f32_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0), "+x"(s1));
                m0 = _mm256_and_ps(_mm256_max_ps(m0, s0), _mm256_max_ps(s0, m0));
                m1 = _mm256_and_ps(_mm256_max_ps(m1, s1), _mm256_max_ps(s1, m1));
            }
            _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + off_last, m1);
            return;
        }
        if (inner <= 24) {
            __m256 m0 = _mm256_loadu_ps(base), m1 = _mm256_loadu_ps(base + 8), m2 = _mm256_loadu_ps(base + off_last);
            __m128i ml, mh;
            RT_AVX1_F32_SCR_INIT(m0, ml, mh); RT_AVX1_F32_SCR_ADD(m1, ml, mh); RT_AVX1_F32_SCR_ADD(m2, ml, mh);
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f32_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const float *src = base + a * inner;
                __m256 s0 = _mm256_loadu_ps(src), s1 = _mm256_loadu_ps(src + 8), s2 = _mm256_loadu_ps(src + off_last);
                RT_AVX1_F32_SCR_INIT(s0, ml, mh); RT_AVX1_F32_SCR_ADD(s1, ml, mh); RT_AVX1_F32_SCR_ADD(s2, ml, mh);
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                    _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + off_last, m2);
                    nan_a = a; nan_i = 0; goto f32_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0), "+x"(s1), "+x"(s2));
                m0 = _mm256_and_ps(_mm256_max_ps(m0, s0), _mm256_max_ps(s0, m0));
                m1 = _mm256_and_ps(_mm256_max_ps(m1, s1), _mm256_max_ps(s1, m1));
                m2 = _mm256_and_ps(_mm256_max_ps(m2, s2), _mm256_max_ps(s2, m2));
            }
            _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + off_last, m2);
            return;
        }
        if (inner <= 32) {
            __m256 m0 = _mm256_loadu_ps(base), m1 = _mm256_loadu_ps(base + 8);
            __m256 m2 = _mm256_loadu_ps(base + 16), m3 = _mm256_loadu_ps(base + off_last);
            __m128i ml, mh;
            RT_AVX1_F32_SCR_INIT(m0, ml, mh); RT_AVX1_F32_SCR_ADD(m1, ml, mh);
            RT_AVX1_F32_SCR_ADD(m2, ml, mh); RT_AVX1_F32_SCR_ADD(m3, ml, mh);
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f32_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const float *src = base + a * inner;
                RT_AVX1_F32_SCR_INIT(_mm256_loadu_ps(src), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 8), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 16), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + off_last), ml, mh);
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                    _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1);
                    _mm256_storeu_ps(dst + 16, m2); _mm256_storeu_ps(dst + off_last, m3);
                    nan_a = a; nan_i = 0; goto f32_avx1_nan_fb;
                }
                __asm__("" : "+r"(src));
                RT_AVX1_F32_UPD(m0, src); RT_AVX1_F32_UPD(m1, src + 8);
                RT_AVX1_F32_UPD(m2, src + 16); RT_AVX1_F32_UPD(m3, src + off_last);
            }
            _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1);
            _mm256_storeu_ps(dst + 16, m2); _mm256_storeu_ps(dst + off_last, m3);
            return;
        }
        if (inner <= 40) {
            __m256 m0 = _mm256_loadu_ps(base), m1 = _mm256_loadu_ps(base + 8), m2 = _mm256_loadu_ps(base + 16);
            __m256 m3 = _mm256_loadu_ps(base + 24), m4 = _mm256_loadu_ps(base + off_last);
            __m128i ml, mh;
            RT_AVX1_F32_SCR_INIT(m0, ml, mh); RT_AVX1_F32_SCR_ADD(m1, ml, mh);
            RT_AVX1_F32_SCR_ADD(m2, ml, mh); RT_AVX1_F32_SCR_ADD(m3, ml, mh); RT_AVX1_F32_SCR_ADD(m4, ml, mh);
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f32_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const float *src = base + a * inner;
                RT_AVX1_F32_SCR_INIT(_mm256_loadu_ps(src), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 8), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 16), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 24), ml, mh);
                RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + off_last), ml, mh);
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                    _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
                    _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + off_last, m4);
                    nan_a = a; nan_i = 0; goto f32_avx1_nan_fb;
                }
                __asm__("" : "+r"(src));
                RT_AVX1_F32_UPD(m0, src); RT_AVX1_F32_UPD(m1, src + 8); RT_AVX1_F32_UPD(m2, src + 16);
                RT_AVX1_F32_UPD(m3, src + 24); RT_AVX1_F32_UPD(m4, src + off_last);
            }
            _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
            _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + off_last, m4);
            return;
        }
        __m256 m0 = _mm256_loadu_ps(base), m1 = _mm256_loadu_ps(base + 8), m2 = _mm256_loadu_ps(base + 16);
        __m256 m3 = _mm256_loadu_ps(base + 24), m4 = _mm256_loadu_ps(base + 32), m5 = _mm256_loadu_ps(base + off_last);
        __m128i ml, mh;
        RT_AVX1_F32_SCR_INIT(m0, ml, mh); RT_AVX1_F32_SCR_ADD(m1, ml, mh); RT_AVX1_F32_SCR_ADD(m2, ml, mh);
        RT_AVX1_F32_SCR_ADD(m3, ml, mh); RT_AVX1_F32_SCR_ADD(m4, ml, mh); RT_AVX1_F32_SCR_ADD(m5, ml, mh);
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
            nan_a = 0; nan_i = 0; goto f32_avx1_nan_fb;
        }
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            RT_AVX1_F32_SCR_INIT(_mm256_loadu_ps(src), ml, mh);
            RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 8), ml, mh);
            RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 16), ml, mh);
            RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 24), ml, mh);
            RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + 32), ml, mh);
            RT_AVX1_F32_SCR_ADD(_mm256_loadu_ps(src + off_last), ml, mh);
            if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
                _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + 32, m4); _mm256_storeu_ps(dst + off_last, m5);
                nan_a = a; nan_i = 0; goto f32_avx1_nan_fb;
            }
            __asm__("" : "+r"(src));
            RT_AVX1_F32_UPD(m0, src); RT_AVX1_F32_UPD(m1, src + 8); RT_AVX1_F32_UPD(m2, src + 16);
            RT_AVX1_F32_UPD(m3, src + 24); RT_AVX1_F32_UPD(m4, src + 32); RT_AVX1_F32_UPD(m5, src + off_last);
        }
        _mm256_storeu_ps(dst, m0); _mm256_storeu_ps(dst + 8, m1); _mm256_storeu_ps(dst + 16, m2);
        _mm256_storeu_ps(dst + 24, m3); _mm256_storeu_ps(dst + 32, m4); _mm256_storeu_ps(dst + off_last, m5);
#undef RT_AVX1_F32_SCR_INIT
#undef RT_AVX1_F32_SCR_ADD
#undef RT_AVX1_F32_UPD
        return;
    }
    if (inner <= 96 && (uint64_t)axis_len * (uint64_t)inner * 4u <= RT_RMAX_MEDIUM_MAX_BYTES) {
        int64_t a_blk = (int64_t)(RT_RMAX_STRIP_CHUNK_BYTES / ((uint64_t)inner * 4u));
        if (a_blk < 16) a_blk = 16;
        for (int64_t a0 = 0; a0 < axis_len; a0 += a_blk) {
            const float *cb = base + a0 * inner;
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            bool merge = (a0 > 0);
            int64_t c = 0;
            for (; c + 16 <= inner; c += 16) rt_rmax_f32_avx1_strip16(dst, cb, alen, inner, c, merge);
            if (c + 8 <= inner) { rt_rmax_f32_avx1_strip8(dst, cb, alen, inner, c, merge); c += 8; }
            if (c + 4 <= inner) {
                const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
                const __m128i vninf = _mm_set1_epi32((int)0x807fffffu);
                const __m128i vqnan = _mm_set1_epi32(0x7fc00000);
                const float *init = merge ? dst : cb;
                __m128i v0 = _mm_loadu_si128((const __m128i *)(const void *)(init + c));
                __m128i k0 = _mm_xor_si128(v0, _mm_and_si128(_mm_srai_epi32(v0, 31), v7fff));
                __m128i kmax = k0, kmin = k0;
                for (int64_t a = merge ? 0 : 1; a < alen; ++a) {
                    __m128i v = _mm_loadu_si128((const __m128i *)(const void *)(cb + a * inner + c));
                    __m128i k = _mm_xor_si128(v, _mm_and_si128(_mm_srai_epi32(v, 31), v7fff));
                    kmax = _mm_max_epi32(kmax, k);
                    kmin = _mm_min_epi32(kmin, k);
                }
                __m128i nm = _mm_or_si128(_mm_cmpgt_epi32(kmax, vinf), _mm_cmpgt_epi32(vninf, kmin));
                __m128i uk = _mm_xor_si128(kmax, _mm_and_si128(_mm_srai_epi32(kmax, 31), v7fff));
                _mm_storeu_si128((__m128i *)(void *)(dst + c), _mm_blendv_epi8(uk, vqnan, nm));
                c += 4;
            }
            if (c < inner) rt_rmax_f32_cols_scalar(dst, cb, alen, inner, c, inner - c, merge);
        }
        return;
    }
    for (int64_t i = 0; i < full; i += 8) {
        __m256 v0 = _mm256_loadu_ps(base + i);
        __m256 a0 = _mm256_and_ps(v0, v7fff_ps);
        __m128i mx = _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(a0)),
                                   _mm_castps_si128(_mm256_extractf128_ps(a0, 1)));
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(mx, vinf)) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm256_storeu_ps(dst + i, v0);
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            int64_t i = 0;
            for (; i + 16 <= full; i += 16) {
                __m256 s0 = _mm256_loadu_ps(src + i), s1 = _mm256_loadu_ps(src + i + 8);
                __m256 a0 = _mm256_and_ps(s0, v7fff_ps), a1 = _mm256_and_ps(s1, v7fff_ps);
                __m128i ml = _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(a0)),
                                           _mm_castps_si128(_mm256_castps256_ps128(a1)));
                __m128i mh = _mm_max_epi32(_mm_castps_si128(_mm256_extractf128_ps(a0, 1)),
                                           _mm_castps_si128(_mm256_extractf128_ps(a1, 1)));
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_max_epi32(ml, mh), vinf)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0), "+x"(s1));
                __m256 d0 = _mm256_loadu_ps(dst + i), d1 = _mm256_loadu_ps(dst + i + 8);
                _mm256_storeu_ps(dst + i, _mm256_and_ps(_mm256_max_ps(d0, s0), _mm256_max_ps(s0, d0)));
                _mm256_storeu_ps(dst + i + 8, _mm256_and_ps(_mm256_max_ps(d1, s1), _mm256_max_ps(s1, d1)));
            }
            for (; i < full; i += 8) {
                __m256 s0 = _mm256_loadu_ps(src + i);
                __m256 a0 = _mm256_and_ps(s0, v7fff_ps);
                __m128i mx = _mm_max_epi32(_mm_castps_si128(_mm256_castps256_ps128(a0)),
                                           _mm_castps_si128(_mm256_extractf128_ps(a0, 1)));
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(mx, vinf)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0));
                __m256 d0 = _mm256_loadu_ps(dst + i);
                _mm256_storeu_ps(dst + i, _mm256_and_ps(_mm256_max_ps(d0, s0), _mm256_max_ps(s0, d0)));
            }
            for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
        }
        return;
    }
f32_avx1_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; ++i) {
        int32_t k = rt_f32_ord_key(rt_f32_bits(dst[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; ++i) {
            int32_t k = rt_f32_ord_key_nanmax(rt_f32_bits(base[i]));
            memcpy(dst + i, &k, sizeof k);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        nan_a = 1;
    } else {
        const float *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; ++i) {
            int32_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int32_t ks = rt_f32_ord_key_nanmax(rt_f32_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const float *src = base + a * inner;
        for (int64_t i = 0; i < full; ++i) {
            int32_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int32_t ks = rt_f32_ord_key_nanmax(rt_f32_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
    }
    for (int64_t i = 0; i < full; ++i) {
        int32_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > 0x7f800000 ? (float)NAN : rt_f32_from_bits(rt_f32_unkey(kd));
    }
    return;
#elif defined(__SSE2__)
    if (inner <= 4 || (inner <= 16 && (uint64_t)axis_len * (uint64_t)inner * 4u <= RT_RMAX_MEDIUM_MAX_BYTES)) {
        int64_t c = 0;
        for (; c + 4 <= inner; c += 4) rt_rmax_f32_cols_scalar(dst, base, axis_len, inner, c, 4, false);
        if (c < inner) rt_rmax_f32_cols_scalar(dst, base, axis_len, inner, c, inner - c, false);
        return;
    }
    const __m128i v7fff = _mm_set1_epi32(0x7fffffff);
    const __m128i vinf = _mm_set1_epi32(0x7f800000);
    int64_t full = inner & ~INT64_C(3);
    int64_t nan_a = -1, nan_i = 0;
    for (int64_t i = 0; i < full; i += 4) {
        __m128i v0 = _mm_loadu_si128((const __m128i *)(const void *)(base + i));
        if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_and_si128(v0, v7fff), vinf)) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm_storeu_si128((__m128i *)(void *)(dst + i), v0);
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        for (int64_t a = 1; a < axis_len; ++a) {
            const float *src = base + a * inner;
            int64_t i = 0;
            for (; i + 16 <= full; i += 16) {
                __m128i s0 = _mm_loadu_si128((const __m128i *)(const void *)(src + i));
                __m128i s1 = _mm_loadu_si128((const __m128i *)(const void *)(src + i + 4));
                __m128i s2 = _mm_loadu_si128((const __m128i *)(const void *)(src + i + 8));
                __m128i s3 = _mm_loadu_si128((const __m128i *)(const void *)(src + i + 12));
                __m128i na = _mm_or_si128(
                    _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(s0, v7fff), vinf),
                                 _mm_cmpgt_epi32(_mm_and_si128(s1, v7fff), vinf)),
                    _mm_or_si128(_mm_cmpgt_epi32(_mm_and_si128(s2, v7fff), vinf),
                                 _mm_cmpgt_epi32(_mm_and_si128(s3, v7fff), vinf)));
                if (__builtin_expect(_mm_movemask_epi8(na) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_sse2_nan_fb;
                }
                __m128 f0 = _mm_castsi128_ps(s0), f1 = _mm_castsi128_ps(s1);
                __m128 f2 = _mm_castsi128_ps(s2), f3 = _mm_castsi128_ps(s3);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
                __m128 d0 = _mm_loadu_ps(dst + i), d1 = _mm_loadu_ps(dst + i + 4);
                __m128 d2 = _mm_loadu_ps(dst + i + 8), d3 = _mm_loadu_ps(dst + i + 12);
                _mm_storeu_ps(dst + i, _mm_and_ps(_mm_max_ps(d0, f0), _mm_max_ps(f0, d0)));
                _mm_storeu_ps(dst + i + 4, _mm_and_ps(_mm_max_ps(d1, f1), _mm_max_ps(f1, d1)));
                _mm_storeu_ps(dst + i + 8, _mm_and_ps(_mm_max_ps(d2, f2), _mm_max_ps(f2, d2)));
                _mm_storeu_ps(dst + i + 12, _mm_and_ps(_mm_max_ps(d3, f3), _mm_max_ps(f3, d3)));
            }
            for (; i < full; i += 4) {
                __m128i s0 = _mm_loadu_si128((const __m128i *)(const void *)(src + i));
                if (__builtin_expect(_mm_movemask_epi8(_mm_cmpgt_epi32(_mm_and_si128(s0, v7fff), vinf)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f32_sse2_nan_fb;
                }
                __m128 f0 = _mm_castsi128_ps(s0);
                __asm__("" : "+x"(f0));
                __m128 d0 = _mm_loadu_ps(dst + i);
                _mm_storeu_ps(dst + i, _mm_and_ps(_mm_max_ps(d0, f0), _mm_max_ps(f0, d0)));
            }
            for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
        }
        return;
    }
f32_sse2_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; ++i) {
        int32_t k = rt_f32_ord_key(rt_f32_bits(dst[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; ++i) {
            int32_t k = rt_f32_ord_key_nanmax(rt_f32_bits(base[i]));
            memcpy(dst + i, &k, sizeof k);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        nan_a = 1;
    } else {
        const float *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; ++i) {
            int32_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int32_t ks = rt_f32_ord_key_nanmax(rt_f32_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const float *src = base + a * inner;
        for (int64_t i = 0; i < full; ++i) {
            int32_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int32_t ks = rt_f32_ord_key_nanmax(rt_f32_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f32(dst[t], src[t]);
    }
    for (int64_t i = 0; i < full; ++i) {
        int32_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > 0x7f800000 ? (float)NAN : rt_f32_from_bits(rt_f32_unkey(kd));
    }
    return;
#else
    if (inner <= 4 || (inner <= 16 && (uint64_t)axis_len * (uint64_t)inner * 4u <= RT_RMAX_MEDIUM_MAX_BYTES)) {
        int64_t c = 0;
        for (; c + 4 <= inner; c += 4) rt_rmax_f32_cols_scalar(dst, base, axis_len, inner, c, 4, false);
        if (c < inner) rt_rmax_f32_cols_scalar(dst, base, axis_len, inner, c, inner - c, false);
        return;
    }
    for (int64_t i = 0; i < inner; ++i) {
        int32_t k = rt_f32_ord_key_nanmax(rt_f32_bits(base[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    for (int64_t a = 1; a < axis_len; ++a) {
        const float *src = base + a * inner;
        for (int64_t i = 0; i < inner; ++i) {
            int32_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int32_t ks = rt_f32_ord_key_nanmax(rt_f32_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
    }
    for (int64_t i = 0; i < inner; ++i) {
        int32_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > 0x7f800000 ? (float)NAN : rt_f32_from_bits(rt_f32_unkey(kd));
    }
#endif
}

static inline void rt_reduce_max_inner_f64(double * __restrict__ dst, const double * __restrict__ base,
                                           int64_t axis_len, int64_t inner) {
    if (axis_len == 1) {
        memcpy(dst, base, (size_t)inner * sizeof(double));
        return;
    }
#if defined(__AVX__)
    if (inner < 4) {
        rt_rmax_f64_cols_scalar(dst, base, axis_len, inner, 0, inner, false);
        return;
    }
    if (inner == 4) {
        rt_rmax_f64_avx1_strip4(dst, base, axis_len, 4, 0, false);
        return;
    }
    if (inner == 8) {
        rt_rmax_f64_avx1_strip8(dst, base, axis_len, 8, 0, false);
        return;
    }
    const __m256d v7fff_256 = _mm256_castsi256_pd(_mm256_set1_epi64x(INT64_C(0x7fffffffffffffff)));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    int64_t full = inner & ~INT64_C(3);
    int64_t nan_a = -1, nan_i = 0;
    if (inner <= 24) {
        /* Single-pass register-resident overlapping YMM accumulators (2..6 YMMs) with exact 64-bit
         * PADDQ NaN screen: zero DRAM multi-pass, zero 1 MiB cliff, zero false positives on +-Inf. */
        const int64_t off_last = inner - 4;
#define RT_AVX1_F64_SCR_INIT(V, SL, SH)                                                         \
        do {                                                                                    \
            __m256d a_ = _mm256_and_pd((V), v7fff_256);                                         \
            (SL) = _mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(a_)), vbias);          \
            (SH) = _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(a_, 1)), vbias);        \
        } while (0)
#define RT_AVX1_F64_SCR_ADD(V, SL, SH)                                                          \
        do {                                                                                    \
            __m256d a_ = _mm256_and_pd((V), v7fff_256);                                         \
            (SL) = _mm_or_si128((SL), _mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(a_)), vbias)); \
            (SH) = _mm_or_si128((SH), _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(a_, 1)), vbias)); \
        } while (0)
#define RT_AVX1_F64_UPD(M, P)                                                                   \
        do { __m256d f_ = _mm256_loadu_pd(P); (M) = _mm256_and_pd(_mm256_max_pd((M), f_), _mm256_max_pd(f_, (M))); } while (0)
        if (inner < 8) {
            __m256d m0 = _mm256_loadu_pd(base), m1 = _mm256_loadu_pd(base + off_last);
            __m128i sl, sh;
            RT_AVX1_F64_SCR_INIT(m0, sl, sh); RT_AVX1_F64_SCR_ADD(m1, sl, sh);
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                __m256d s0 = _mm256_loadu_pd(src), s1 = _mm256_loadu_pd(src + off_last);
                RT_AVX1_F64_SCR_INIT(s0, sl, sh); RT_AVX1_F64_SCR_ADD(s1, sl, sh);
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + off_last, m1);
                    nan_a = a; nan_i = 0; goto f64_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0), "+x"(s1));
                m0 = _mm256_and_pd(_mm256_max_pd(m0, s0), _mm256_max_pd(s0, m0));
                m1 = _mm256_and_pd(_mm256_max_pd(m1, s1), _mm256_max_pd(s1, m1));
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + off_last, m1);
            return;
        }
        if (inner <= 12) {
            __m256d m0 = _mm256_loadu_pd(base), m1 = _mm256_loadu_pd(base + 4), m2 = _mm256_loadu_pd(base + off_last);
            __m128i sl, sh;
            RT_AVX1_F64_SCR_INIT(m0, sl, sh); RT_AVX1_F64_SCR_ADD(m1, sl, sh); RT_AVX1_F64_SCR_ADD(m2, sl, sh);
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                __m256d s0 = _mm256_loadu_pd(src), s1 = _mm256_loadu_pd(src + 4), s2 = _mm256_loadu_pd(src + off_last);
                RT_AVX1_F64_SCR_INIT(s0, sl, sh); RT_AVX1_F64_SCR_ADD(s1, sl, sh); RT_AVX1_F64_SCR_ADD(s2, sl, sh);
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + off_last, m2);
                    nan_a = a; nan_i = 0; goto f64_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0), "+x"(s1), "+x"(s2));
                m0 = _mm256_and_pd(_mm256_max_pd(m0, s0), _mm256_max_pd(s0, m0));
                m1 = _mm256_and_pd(_mm256_max_pd(m1, s1), _mm256_max_pd(s1, m1));
                m2 = _mm256_and_pd(_mm256_max_pd(m2, s2), _mm256_max_pd(s2, m2));
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + off_last, m2);
            return;
        }
        if (inner <= 16) {
            __m256d m0 = _mm256_loadu_pd(base), m1 = _mm256_loadu_pd(base + 4);
            __m256d m2 = _mm256_loadu_pd(base + 8), m3 = _mm256_loadu_pd(base + off_last);
            __m128i sl, sh;
            RT_AVX1_F64_SCR_INIT(m0, sl, sh); RT_AVX1_F64_SCR_ADD(m1, sl, sh);
            RT_AVX1_F64_SCR_ADD(m2, sl, sh); RT_AVX1_F64_SCR_ADD(m3, sl, sh);
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                RT_AVX1_F64_SCR_INIT(_mm256_loadu_pd(src), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 4), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 8), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + off_last), sl, sh);
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1);
                    _mm256_storeu_pd(dst + 8, m2); _mm256_storeu_pd(dst + off_last, m3);
                    nan_a = a; nan_i = 0; goto f64_avx1_nan_fb;
                }
                __asm__("" : "+r"(src));
                RT_AVX1_F64_UPD(m0, src); RT_AVX1_F64_UPD(m1, src + 4);
                RT_AVX1_F64_UPD(m2, src + 8); RT_AVX1_F64_UPD(m3, src + off_last);
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1);
            _mm256_storeu_pd(dst + 8, m2); _mm256_storeu_pd(dst + off_last, m3);
            return;
        }
        if (inner <= 20) {
            __m256d m0 = _mm256_loadu_pd(base), m1 = _mm256_loadu_pd(base + 4), m2 = _mm256_loadu_pd(base + 8);
            __m256d m3 = _mm256_loadu_pd(base + 12), m4 = _mm256_loadu_pd(base + off_last);
            __m128i sl, sh;
            RT_AVX1_F64_SCR_INIT(m0, sl, sh); RT_AVX1_F64_SCR_ADD(m1, sl, sh);
            RT_AVX1_F64_SCR_ADD(m2, sl, sh); RT_AVX1_F64_SCR_ADD(m3, sl, sh); RT_AVX1_F64_SCR_ADD(m4, sl, sh);
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_avx1_nan_fb;
            }
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                RT_AVX1_F64_SCR_INIT(_mm256_loadu_pd(src), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 4), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 8), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 12), sl, sh);
                RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + off_last), sl, sh);
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                    _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
                    _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + off_last, m4);
                    nan_a = a; nan_i = 0; goto f64_avx1_nan_fb;
                }
                __asm__("" : "+r"(src));
                RT_AVX1_F64_UPD(m0, src); RT_AVX1_F64_UPD(m1, src + 4); RT_AVX1_F64_UPD(m2, src + 8);
                RT_AVX1_F64_UPD(m3, src + 12); RT_AVX1_F64_UPD(m4, src + off_last);
            }
            _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
            _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + off_last, m4);
            return;
        }
        __m256d m0 = _mm256_loadu_pd(base), m1 = _mm256_loadu_pd(base + 4), m2 = _mm256_loadu_pd(base + 8);
        __m256d m3 = _mm256_loadu_pd(base + 12), m4 = _mm256_loadu_pd(base + 16), m5 = _mm256_loadu_pd(base + off_last);
        __m128i sl, sh;
        RT_AVX1_F64_SCR_INIT(m0, sl, sh); RT_AVX1_F64_SCR_ADD(m1, sl, sh); RT_AVX1_F64_SCR_ADD(m2, sl, sh);
        RT_AVX1_F64_SCR_ADD(m3, sl, sh); RT_AVX1_F64_SCR_ADD(m4, sl, sh); RT_AVX1_F64_SCR_ADD(m5, sl, sh);
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
            nan_a = 0; nan_i = 0; goto f64_avx1_nan_fb;
        }
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            RT_AVX1_F64_SCR_INIT(_mm256_loadu_pd(src), sl, sh);
            RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 4), sl, sh);
            RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 8), sl, sh);
            RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 12), sl, sh);
            RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + 16), sl, sh);
            RT_AVX1_F64_SCR_ADD(_mm256_loadu_pd(src + off_last), sl, sh);
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
                _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + 16, m4); _mm256_storeu_pd(dst + off_last, m5);
                nan_a = a; nan_i = 0; goto f64_avx1_nan_fb;
            }
            __asm__("" : "+r"(src));
            RT_AVX1_F64_UPD(m0, src); RT_AVX1_F64_UPD(m1, src + 4); RT_AVX1_F64_UPD(m2, src + 8);
            RT_AVX1_F64_UPD(m3, src + 12); RT_AVX1_F64_UPD(m4, src + 16); RT_AVX1_F64_UPD(m5, src + off_last);
        }
        _mm256_storeu_pd(dst, m0); _mm256_storeu_pd(dst + 4, m1); _mm256_storeu_pd(dst + 8, m2);
        _mm256_storeu_pd(dst + 12, m3); _mm256_storeu_pd(dst + 16, m4); _mm256_storeu_pd(dst + off_last, m5);
#undef RT_AVX1_F64_SCR_INIT
#undef RT_AVX1_F64_SCR_ADD
#undef RT_AVX1_F64_UPD
        return;
    }
    if (inner <= 48 && (uint64_t)axis_len * (uint64_t)inner * 8u <= RT_RMAX_MEDIUM_MAX_BYTES) {
        int64_t a_blk = (int64_t)(RT_RMAX_STRIP_CHUNK_BYTES / ((uint64_t)inner * 8u));
        if (a_blk < 16) a_blk = 16;
        for (int64_t a0 = 0; a0 < axis_len; a0 += a_blk) {
            const double *cb = base + a0 * inner;
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            bool merge = (a0 > 0);
            int64_t c = 0;
            for (; c + 8 <= inner; c += 8) rt_rmax_f64_avx1_strip8(dst, cb, alen, inner, c, merge);
            if (c + 4 <= inner) { rt_rmax_f64_avx1_strip4(dst, cb, alen, inner, c, merge); c += 4; }
            if (c < inner) rt_rmax_f64_cols_scalar(dst, cb, alen, inner, c, inner - c, merge);
        }
        return;
    }
    for (int64_t i = 0; i < full; i += 4) {
        __m256d v0 = _mm256_loadu_pd(base + i);
        __m256d a0 = _mm256_and_pd(v0, v7fff_256);
        __m128i sn = _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(a0)), vbias),
                                  _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(a0, 1)), vbias));
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn)) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm256_storeu_pd(dst + i, v0);
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            int64_t i = 0;
            for (; i + 8 <= full; i += 8) {
                __m256d s0 = _mm256_loadu_pd(src + i), s1 = _mm256_loadu_pd(src + i + 4);
                __m256d a0 = _mm256_and_pd(s0, v7fff_256), a1 = _mm256_and_pd(s1, v7fff_256);
                __m128i sl = _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(a0)), vbias),
                                          _mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(a1)), vbias));
                __m128i sh = _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(a0, 1)), vbias),
                                          _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(a1, 1)), vbias));
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(_mm_or_si128(sl, sh))) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0), "+x"(s1));
                __m256d d0 = _mm256_loadu_pd(dst + i), d1 = _mm256_loadu_pd(dst + i + 4);
                _mm256_storeu_pd(dst + i, _mm256_and_pd(_mm256_max_pd(d0, s0), _mm256_max_pd(s0, d0)));
                _mm256_storeu_pd(dst + i + 4, _mm256_and_pd(_mm256_max_pd(d1, s1), _mm256_max_pd(s1, d1)));
            }
            for (; i < full; i += 4) {
                __m256d s0 = _mm256_loadu_pd(src + i);
                __m256d a0 = _mm256_and_pd(s0, v7fff_256);
                __m128i sn = _mm_or_si128(_mm_add_epi64(_mm_castpd_si128(_mm256_castpd256_pd128(a0)), vbias),
                                          _mm_add_epi64(_mm_castpd_si128(_mm256_extractf128_pd(a0, 1)), vbias));
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_avx1_nan_fb;
                }
                __asm__("" : "+x"(s0));
                __m256d d0 = _mm256_loadu_pd(dst + i);
                _mm256_storeu_pd(dst + i, _mm256_and_pd(_mm256_max_pd(d0, s0), _mm256_max_pd(s0, d0)));
            }
            for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
        }
        return;
    }
f64_avx1_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; ++i) {
        int64_t k = rt_f64_ord_key(rt_f64_bits(dst[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; ++i) {
            int64_t k = rt_f64_ord_key_nanmax(rt_f64_bits(base[i]));
            memcpy(dst + i, &k, sizeof k);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        nan_a = 1;
    } else {
        const double *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const double *src = base + a * inner;
        for (int64_t i = 0; i < full; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
    }
    for (int64_t i = 0; i < full; ++i) {
        int64_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > INT64_C(0x7ff0000000000000) ? (double)NAN : rt_f64_from_bits(rt_f64_unkey(kd));
    }
    return;
#elif defined(__SSE2__)
    if (inner <= 4) {
        rt_rmax_f64_cols_scalar(dst, base, axis_len, inner, 0, inner, false);
        return;
    }
    const __m128i v7fff = _mm_set1_epi64x(INT64_C(0x7fffffffffffffff));
    const __m128i vbias = _mm_set1_epi64x(INT64_C(0x000fffffffffffff));
    int64_t full = inner & ~INT64_C(1);
    int64_t nan_a = -1, nan_i = 0;
    if (inner <= 8) {
        /* Single-pass register-resident overlapping XMM accumulators (3..4 XMMs) for inner = 5..8. */
        const int64_t off_last = inner - 2;
        if (inner <= 6) {
            __m128i r0 = _mm_loadu_si128((const __m128i *)(const void *)base);
            __m128i r1 = _mm_loadu_si128((const __m128i *)(const void *)(base + 2));
            __m128i r2 = _mm_loadu_si128((const __m128i *)(const void *)(base + off_last));
            __m128i sn0 = _mm_or_si128(_mm_add_epi64(_mm_and_si128(r0, v7fff), vbias),
                                       _mm_or_si128(_mm_add_epi64(_mm_and_si128(r1, v7fff), vbias),
                                                    _mm_add_epi64(_mm_and_si128(r2, v7fff), vbias)));
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn0)) != 0, 0)) {
                nan_a = 0; nan_i = 0; goto f64_sse2_nan_fb;
            }
            __m128d m0 = _mm_castsi128_pd(r0), m1 = _mm_castsi128_pd(r1), m2 = _mm_castsi128_pd(r2);
            for (int64_t a = 1; a < axis_len; ++a) {
                const double *src = base + a * inner;
                __m128i u0 = _mm_loadu_si128((const __m128i *)(const void *)src);
                __m128i u1 = _mm_loadu_si128((const __m128i *)(const void *)(src + 2));
                __m128i u2 = _mm_loadu_si128((const __m128i *)(const void *)(src + off_last));
                __m128i sn = _mm_or_si128(_mm_add_epi64(_mm_and_si128(u0, v7fff), vbias),
                                          _mm_or_si128(_mm_add_epi64(_mm_and_si128(u1, v7fff), vbias),
                                                       _mm_add_epi64(_mm_and_si128(u2, v7fff), vbias)));
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn)) != 0, 0)) {
                    _mm_storeu_pd(dst, m0); _mm_storeu_pd(dst + 2, m1); _mm_storeu_pd(dst + off_last, m2);
                    nan_a = a; nan_i = 0; goto f64_sse2_nan_fb;
                }
                __m128d f0 = _mm_castsi128_pd(u0), f1 = _mm_castsi128_pd(u1), f2 = _mm_castsi128_pd(u2);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2));
                m0 = _mm_and_pd(_mm_max_pd(m0, f0), _mm_max_pd(f0, m0));
                m1 = _mm_and_pd(_mm_max_pd(m1, f1), _mm_max_pd(f1, m1));
                m2 = _mm_and_pd(_mm_max_pd(m2, f2), _mm_max_pd(f2, m2));
            }
            _mm_storeu_pd(dst, m0); _mm_storeu_pd(dst + 2, m1); _mm_storeu_pd(dst + off_last, m2);
            return;
        }
        __m128i r0 = _mm_loadu_si128((const __m128i *)(const void *)base);
        __m128i r1 = _mm_loadu_si128((const __m128i *)(const void *)(base + 2));
        __m128i r2 = _mm_loadu_si128((const __m128i *)(const void *)(base + 4));
        __m128i r3 = _mm_loadu_si128((const __m128i *)(const void *)(base + off_last));
        __m128i sn0 = _mm_or_si128(
            _mm_or_si128(_mm_add_epi64(_mm_and_si128(r0, v7fff), vbias),
                         _mm_add_epi64(_mm_and_si128(r1, v7fff), vbias)),
            _mm_or_si128(_mm_add_epi64(_mm_and_si128(r2, v7fff), vbias),
                         _mm_add_epi64(_mm_and_si128(r3, v7fff), vbias)));
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn0)) != 0, 0)) {
            nan_a = 0; nan_i = 0; goto f64_sse2_nan_fb;
        }
        __m128d m0 = _mm_castsi128_pd(r0), m1 = _mm_castsi128_pd(r1);
        __m128d m2 = _mm_castsi128_pd(r2), m3 = _mm_castsi128_pd(r3);
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            __m128i u0 = _mm_loadu_si128((const __m128i *)(const void *)src);
            __m128i u1 = _mm_loadu_si128((const __m128i *)(const void *)(src + 2));
            __m128i u2 = _mm_loadu_si128((const __m128i *)(const void *)(src + 4));
            __m128i u3 = _mm_loadu_si128((const __m128i *)(const void *)(src + off_last));
            __m128i sn = _mm_or_si128(
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(u0, v7fff), vbias),
                             _mm_add_epi64(_mm_and_si128(u1, v7fff), vbias)),
                _mm_or_si128(_mm_add_epi64(_mm_and_si128(u2, v7fff), vbias),
                             _mm_add_epi64(_mm_and_si128(u3, v7fff), vbias)));
            if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn)) != 0, 0)) {
                _mm_storeu_pd(dst, m0); _mm_storeu_pd(dst + 2, m1);
                _mm_storeu_pd(dst + 4, m2); _mm_storeu_pd(dst + off_last, m3);
                nan_a = a; nan_i = 0; goto f64_sse2_nan_fb;
            }
            __m128d f0 = _mm_castsi128_pd(u0), f1 = _mm_castsi128_pd(u1);
            __m128d f2 = _mm_castsi128_pd(u2), f3 = _mm_castsi128_pd(u3);
            __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
            m0 = _mm_and_pd(_mm_max_pd(m0, f0), _mm_max_pd(f0, m0));
            m1 = _mm_and_pd(_mm_max_pd(m1, f1), _mm_max_pd(f1, m1));
            m2 = _mm_and_pd(_mm_max_pd(m2, f2), _mm_max_pd(f2, m2));
            m3 = _mm_and_pd(_mm_max_pd(m3, f3), _mm_max_pd(f3, m3));
        }
        _mm_storeu_pd(dst, m0); _mm_storeu_pd(dst + 2, m1);
        _mm_storeu_pd(dst + 4, m2); _mm_storeu_pd(dst + off_last, m3);
        return;
    }
    for (int64_t i = 0; i < full; i += 2) {
        __m128i v0 = _mm_loadu_si128((const __m128i *)(const void *)(base + i));
        __m128i sn = _mm_add_epi64(_mm_and_si128(v0, v7fff), vbias);
        if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn)) != 0, 0)) {
            nan_a = 0; nan_i = i; break;
        }
        _mm_storeu_si128((__m128i *)(void *)(dst + i), v0);
    }
    if (__builtin_expect(nan_a < 0, 1)) {
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            int64_t i = 0;
            for (; i + 8 <= full; i += 8) {
                __m128i s0 = _mm_loadu_si128((const __m128i *)(const void *)(src + i));
                __m128i s1 = _mm_loadu_si128((const __m128i *)(const void *)(src + i + 2));
                __m128i s2 = _mm_loadu_si128((const __m128i *)(const void *)(src + i + 4));
                __m128i s3 = _mm_loadu_si128((const __m128i *)(const void *)(src + i + 6));
                __m128i nf = _mm_or_si128(
                    _mm_or_si128(_mm_add_epi64(_mm_and_si128(s0, v7fff), vbias),
                                 _mm_add_epi64(_mm_and_si128(s1, v7fff), vbias)),
                    _mm_or_si128(_mm_add_epi64(_mm_and_si128(s2, v7fff), vbias),
                                 _mm_add_epi64(_mm_and_si128(s3, v7fff), vbias)));
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(nf)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_sse2_nan_fb;
                }
                __m128d f0 = _mm_castsi128_pd(s0), f1 = _mm_castsi128_pd(s1);
                __m128d f2 = _mm_castsi128_pd(s2), f3 = _mm_castsi128_pd(s3);
                __asm__("" : "+x"(f0), "+x"(f1), "+x"(f2), "+x"(f3));
                __m128d d0 = _mm_loadu_pd(dst + i), d1 = _mm_loadu_pd(dst + i + 2);
                __m128d d2 = _mm_loadu_pd(dst + i + 4), d3 = _mm_loadu_pd(dst + i + 6);
                _mm_storeu_pd(dst + i, _mm_and_pd(_mm_max_pd(d0, f0), _mm_max_pd(f0, d0)));
                _mm_storeu_pd(dst + i + 2, _mm_and_pd(_mm_max_pd(d1, f1), _mm_max_pd(f1, d1)));
                _mm_storeu_pd(dst + i + 4, _mm_and_pd(_mm_max_pd(d2, f2), _mm_max_pd(f2, d2)));
                _mm_storeu_pd(dst + i + 6, _mm_and_pd(_mm_max_pd(d3, f3), _mm_max_pd(f3, d3)));
            }
            for (; i < full; i += 2) {
                __m128i s0 = _mm_loadu_si128((const __m128i *)(const void *)(src + i));
                __m128i sn = _mm_add_epi64(_mm_and_si128(s0, v7fff), vbias);
                if (__builtin_expect(_mm_movemask_pd(_mm_castsi128_pd(sn)) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_sse2_nan_fb;
                }
                __m128d f0 = _mm_castsi128_pd(s0);
                __asm__("" : "+x"(f0));
                __m128d d0 = _mm_loadu_pd(dst + i);
                _mm_storeu_pd(dst + i, _mm_and_pd(_mm_max_pd(d0, f0), _mm_max_pd(f0, d0)));
            }
            for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
        }
        return;
    }
f64_sse2_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : full;
    for (int64_t i = 0; i < conv_end; ++i) {
        int64_t k = rt_f64_ord_key(rt_f64_bits(dst[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < full; ++i) {
            int64_t k = rt_f64_ord_key_nanmax(rt_f64_bits(base[i]));
            memcpy(dst + i, &k, sizeof k);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = base[t];
        nan_a = 1;
    } else {
        const double *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < full; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const double *src = base + a * inner;
        for (int64_t i = 0; i < full; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        for (int64_t t = full; t < inner; ++t) dst[t] = rt_max_f64(dst[t], src[t]);
    }
    for (int64_t i = 0; i < full; ++i) {
        int64_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > INT64_C(0x7ff0000000000000) ? (double)NAN : rt_f64_from_bits(rt_f64_unkey(kd));
    }
    return;
#else
    if (inner <= 4) {
        rt_rmax_f64_cols_scalar(dst, base, axis_len, inner, 0, inner, false);
        return;
    }
#if defined(__GNUC__) || defined(__clang__)
    /* Exact 64-bit NaN screen (0 false positives on +-Inf or +-0.0) + fast 2-row-unrolled FP max,
     * with rare per-chunk -0.0 post-check (gated by pz_acc so all -0.0 and clean/Inf data pay 0 rescan). */
    int64_t nan_a = -1, nan_i = 0;
    uint64_t nan0 = 0;
    for (int64_t i = 0; i < inner; ++i) {
        uint64_t u;
        memcpy(&u, base + i, sizeof u);
        nan0 |= (u & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff);
        dst[i] = base[i];
    }
    if (__builtin_expect((nan0 >> 63) != 0, 0)) {
        nan_a = 0; nan_i = 0; goto f64_port_nan_fb;
    }
    if (inner <= 8) {
        double m0 = dst[0], m1 = dst[1], m2 = dst[2], m3 = dst[3], m4 = dst[4];
        double m5 = inner > 5 ? dst[5] : 0.0;
        double m6 = inner > 6 ? dst[6] : 0.0;
        double m7 = inner > 7 ? dst[7] : 0.0;
        int64_t a_blk = 2048 / inner;
        for (int64_t a0 = 1; a0 < axis_len; a0 += a_blk) {
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            const double *cb = base + a0 * inner;
            int64_t total = alen * inner;
            uint64_t nan_acc = 0;
            for (int64_t k = 0; k < total; ++k) {
                uint64_t u;
                memcpy(&u, cb + k, sizeof u);
                nan_acc |= (u & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff);
            }
            if (__builtin_expect((nan_acc >> 63) != 0, 0)) {
                dst[0] = m0; dst[1] = m1; dst[2] = m2; dst[3] = m3; dst[4] = m4;
                if (inner > 5) dst[5] = m5;
                if (inner > 6) dst[6] = m6;
                if (inner > 7) dst[7] = m7;
                nan_a = a0; nan_i = 0; goto f64_port_nan_fb;
            }
            const double * __restrict__ pb = cb;
            __asm__("" : "+r"(pb));
            int64_t a = 0;
#define RT_PORT64_R2_PAIR(K) \
            do { double v_ = p0[(K)] > p1[(K)] ? p0[(K)] : p1[(K)]; m##K = v_ > m##K ? v_ : m##K; } while (0)
#define RT_PORT64_R1(K) \
            do { m##K = p0[(K)] > m##K ? p0[(K)] : m##K; } while (0)
            if (inner == 5) {
                for (; a + 1 < alen; a += 2) {
                    const double *p0 = pb + a * 5, *p1 = p0 + 5;
                    RT_PORT64_R2_PAIR(0); RT_PORT64_R2_PAIR(1); RT_PORT64_R2_PAIR(2);
                    RT_PORT64_R2_PAIR(3); RT_PORT64_R2_PAIR(4);
                }
                if (a < alen) {
                    const double *p0 = pb + a * 5;
                    RT_PORT64_R1(0); RT_PORT64_R1(1); RT_PORT64_R1(2); RT_PORT64_R1(3); RT_PORT64_R1(4);
                }
            } else if (inner == 6) {
                for (; a + 1 < alen; a += 2) {
                    const double *p0 = pb + a * 6, *p1 = p0 + 6;
                    RT_PORT64_R2_PAIR(0); RT_PORT64_R2_PAIR(1); RT_PORT64_R2_PAIR(2);
                    RT_PORT64_R2_PAIR(3); RT_PORT64_R2_PAIR(4); RT_PORT64_R2_PAIR(5);
                }
                if (a < alen) {
                    const double *p0 = pb + a * 6;
                    RT_PORT64_R1(0); RT_PORT64_R1(1); RT_PORT64_R1(2);
                    RT_PORT64_R1(3); RT_PORT64_R1(4); RT_PORT64_R1(5);
                }
            } else if (inner == 7) {
                for (; a + 1 < alen; a += 2) {
                    const double *p0 = pb + a * 7, *p1 = p0 + 7;
                    RT_PORT64_R2_PAIR(0); RT_PORT64_R2_PAIR(1); RT_PORT64_R2_PAIR(2);
                    RT_PORT64_R2_PAIR(3); RT_PORT64_R2_PAIR(4); RT_PORT64_R2_PAIR(5); RT_PORT64_R2_PAIR(6);
                }
                if (a < alen) {
                    const double *p0 = pb + a * 7;
                    RT_PORT64_R1(0); RT_PORT64_R1(1); RT_PORT64_R1(2); RT_PORT64_R1(3);
                    RT_PORT64_R1(4); RT_PORT64_R1(5); RT_PORT64_R1(6);
                }
            } else {
                for (; a + 1 < alen; a += 2) {
                    const double *p0 = pb + a * 8, *p1 = p0 + 8;
                    RT_PORT64_R2_PAIR(0); RT_PORT64_R2_PAIR(1); RT_PORT64_R2_PAIR(2); RT_PORT64_R2_PAIR(3);
                    RT_PORT64_R2_PAIR(4); RT_PORT64_R2_PAIR(5); RT_PORT64_R2_PAIR(6); RT_PORT64_R2_PAIR(7);
                }
                if (a < alen) {
                    const double *p0 = pb + a * 8;
                    RT_PORT64_R1(0); RT_PORT64_R1(1); RT_PORT64_R1(2); RT_PORT64_R1(3);
                    RT_PORT64_R1(4); RT_PORT64_R1(5); RT_PORT64_R1(6); RT_PORT64_R1(7);
                }
            }
#undef RT_PORT64_R2_PAIR
#undef RT_PORT64_R1
            const uint64_t nz_bits = UINT64_C(0x8000000000000000);
            uint64_t has_nz = (uint64_t)(rt_f64_bits(m0) == nz_bits) | (uint64_t)(rt_f64_bits(m1) == nz_bits) |
                              (uint64_t)(rt_f64_bits(m2) == nz_bits) | (uint64_t)(rt_f64_bits(m3) == nz_bits) |
                              (uint64_t)(rt_f64_bits(m4) == nz_bits) |
                              (uint64_t)(inner > 5 && rt_f64_bits(m5) == nz_bits) |
                              (uint64_t)(inner > 6 && rt_f64_bits(m6) == nz_bits) |
                              (uint64_t)(inner > 7 && rt_f64_bits(m7) == nz_bits);
            if (__builtin_expect(has_nz != 0, 0)) {
                uint64_t pz_acc = 0;
                for (int64_t k = 0; k < total; ++k) {
                    uint64_t u;
                    memcpy(&u, cb + k, sizeof u);
                    pz_acc |= (u - UINT64_C(1)) & ~u;
                }
                if (__builtin_expect((pz_acc >> 63) != 0, 0)) {
                    double ms[8] = {m0, m1, m2, m3, m4, m5, m6, m7};
                    for (int64_t c = 0; c < inner; ++c) {
                        if (rt_f64_bits(ms[c]) == nz_bits) {
                            for (int64_t r = 0; r < alen; ++r) {
                                if (rt_f64_bits(pb[r * inner + c]) == UINT64_C(0)) { ms[c] = 0.0; break; }
                            }
                        }
                    }
                    m0 = ms[0]; m1 = ms[1]; m2 = ms[2]; m3 = ms[3];
                    m4 = ms[4]; m5 = ms[5]; m6 = ms[6]; m7 = ms[7];
                }
            }
        }
        dst[0] = m0; dst[1] = m1; dst[2] = m2; dst[3] = m3; dst[4] = m4;
        if (inner > 5) dst[5] = m5;
        if (inner > 6) dst[6] = m6;
        if (inner > 7) dst[7] = m7;
        return;
    }
    if (inner <= 2048) {
        int64_t a_blk = 2048 / inner;
        if (a_blk < 1) a_blk = 1;
        for (int64_t a0 = 1; a0 < axis_len; a0 += a_blk) {
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            const double *cb = base + a0 * inner;
            int64_t total = alen * inner;
            uint64_t nan_acc = 0;
            for (int64_t k = 0; k < total; ++k) {
                uint64_t u;
                memcpy(&u, cb + k, sizeof u);
                nan_acc |= (u & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff);
            }
            if (__builtin_expect((nan_acc >> 63) != 0, 0)) {
                nan_a = a0; nan_i = 0; goto f64_port_nan_fb;
            }
            const double * __restrict__ pb = cb;
            double * __restrict__ pd = dst;
            __asm__("" : "+r"(pb), "+r"(pd));
            int64_t a = 0;
            for (; a + 1 < alen; a += 2) {
                const double * __restrict__ p0 = pb + a * inner;
                const double * __restrict__ p1 = p0 + inner;
                for (int64_t i = 0; i < inner; ++i) {
                    double s0 = p0[i], s1 = p1[i], d = pd[i];
                    double s = s0 > s1 ? s0 : s1;
                    pd[i] = s > d ? s : d;
                }
            }
            if (a < alen) {
                const double * __restrict__ p0 = pb + a * inner;
                for (int64_t i = 0; i < inner; ++i) {
                    double s = p0[i], d = pd[i];
                    pd[i] = s > d ? s : d;
                }
            }
            uint64_t has_nz = 0;
            for (int64_t i = 0; i < inner; ++i)
                has_nz |= (uint64_t)(rt_f64_bits(pd[i]) == UINT64_C(0x8000000000000000));
            if (__builtin_expect(has_nz != 0, 0)) {
                uint64_t pz_acc = 0;
                for (int64_t k = 0; k < total; ++k) {
                    uint64_t u;
                    memcpy(&u, cb + k, sizeof u);
                    pz_acc |= (u - UINT64_C(1)) & ~u;
                }
                if (__builtin_expect((pz_acc >> 63) != 0, 0)) {
                    for (int64_t i = 0; i < inner; ++i) {
                        if (rt_f64_bits(pd[i]) == UINT64_C(0x8000000000000000)) {
                            for (int64_t r = 0; r < alen; ++r) {
                                if (rt_f64_bits(pb[r * inner + i]) == UINT64_C(0)) { pd[i] = 0.0; break; }
                            }
                        }
                    }
                }
            }
        }
    } else {
        for (int64_t a = 1; a < axis_len; ++a) {
            const double *src = base + a * inner;
            for (int64_t i = 0; i < inner; ) {
                int64_t chunk = (inner - i > 2048) ? 2048 : (inner - i);
                uint64_t nan_acc = 0, pz_acc = 0;
                for (int64_t j = 0; j < chunk; ++j) {
                    uint64_t u;
                    memcpy(&u, src + i + j, sizeof u);
                    nan_acc |= (u & UINT64_C(0x7fffffffffffffff)) + UINT64_C(0x000fffffffffffff);
                    pz_acc |= (u - UINT64_C(1)) & ~u;
                }
                if (__builtin_expect((nan_acc >> 63) != 0, 0)) {
                    nan_a = a; nan_i = i; goto f64_port_nan_fb;
                }
                const double * __restrict__ ps = src + i;
                double * __restrict__ pd = dst + i;
                __asm__("" : "+r"(ps), "+r"(pd));
                for (int64_t j = 0; j < chunk; ++j) {
                    double s = ps[j], d = pd[j];
                    pd[j] = s > d ? s : d;
                }
                if (__builtin_expect((pz_acc >> 63) != 0, 0)) {
                    for (int64_t j = 0; j < chunk; ++j) {
                        if (rt_f64_bits(pd[j]) == UINT64_C(0x8000000000000000) &&
                            rt_f64_bits(ps[j]) == UINT64_C(0))
                            pd[j] = 0.0;
                    }
                }
                i += chunk;
            }
        }
    }
    return;
f64_port_nan_fb:;
    int64_t conv_end = (nan_a == 0) ? nan_i : inner;
    for (int64_t i = 0; i < conv_end; ++i) {
        int64_t k = rt_f64_ord_key(rt_f64_bits(dst[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    if (nan_a == 0) {
        for (int64_t i = nan_i; i < inner; ++i) {
            int64_t k = rt_f64_ord_key_nanmax(rt_f64_bits(base[i]));
            memcpy(dst + i, &k, sizeof k);
        }
        nan_a = 1;
    } else {
        const double *src = base + nan_a * inner;
        for (int64_t i = nan_i; i < inner; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
        nan_a++;
    }
    for (int64_t a = nan_a; a < axis_len; ++a) {
        const double *src = base + a * inner;
        for (int64_t i = 0; i < inner; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
    }
    for (int64_t i = 0; i < inner; ++i) {
        int64_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > INT64_C(0x7ff0000000000000) ? (double)NAN : rt_f64_from_bits(rt_f64_unkey(kd));
    }
#else
    for (int64_t i = 0; i < inner; ++i) {
        int64_t k = rt_f64_ord_key_nanmax(rt_f64_bits(base[i]));
        memcpy(dst + i, &k, sizeof k);
    }
    for (int64_t a = 1; a < axis_len; ++a) {
        const double *src = base + a * inner;
        for (int64_t i = 0; i < inner; ++i) {
            int64_t kd;
            memcpy(&kd, dst + i, sizeof kd);
            int64_t ks = rt_f64_ord_key_nanmax(rt_f64_bits(src[i]));
            kd = ks > kd ? ks : kd;
            memcpy(dst + i, &kd, sizeof kd);
        }
    }
    for (int64_t i = 0; i < inner; ++i) {
        int64_t kd;
        memcpy(&kd, dst + i, sizeof kd);
        dst[i] = kd > INT64_C(0x7ff0000000000000) ? (double)NAN : rt_f64_from_bits(rt_f64_unkey(kd));
    }
#endif
#endif
}
#endif

/* Pure 16-bit integer-key REDUCE_AXIS max for f16 and bf16 (zero f32 conversion, zero FP traps,
 * bit-identical to f16/bf16->f32->rt_max_f32->f16/bf16 including +0 > -0 and NaN quieting). */
static inline int16_t rt_u16_ord_key_nanmax(uint16_t u, uint16_t inf_bits) {
    int16_t k = rt_u16_ord_key(u);
    return (u & 0x7fffu) > inf_bits ? INT16_MAX : k;
}

/* Register-resident scalar 1..4 column reduction for f16/bf16 (zero stack arrays, zero masked stores). */
static inline void rt_rmax_u16_cols_scalar(uint16_t * __restrict__ dst, const uint16_t * __restrict__ base,
                                           int64_t axis_len, int64_t inner, int64_t c, int64_t cnt,
                                           uint16_t inf_bits, uint16_t qnan_out, bool merge_dst) {
    const uint16_t *init = merge_dst ? dst : base;
    int64_t a_st = merge_dst ? 0 : 1;
    const int16_t hi = (int16_t)inf_bits, lo = (int16_t)(~inf_bits);
#define RT_U16_FIN(MX, MN) ((MX) > hi || (MN) < lo ? qnan_out : rt_u16_unkey(MX))
    if (cnt == 4) {
        int16_t x0 = rt_u16_ord_key(init[c]), n0 = x0;
        int16_t x1 = rt_u16_ord_key(init[c + 1]), n1 = x1;
        int16_t x2 = rt_u16_ord_key(init[c + 2]), n2 = x2;
        int16_t x3 = rt_u16_ord_key(init[c + 3]), n3 = x3;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const uint16_t *s = base + a * inner + c;
            int16_t k0 = rt_u16_ord_key(s[0]); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int16_t k1 = rt_u16_ord_key(s[1]); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
            int16_t k2 = rt_u16_ord_key(s[2]); x2 = k2 > x2 ? k2 : x2; n2 = k2 < n2 ? k2 : n2;
            int16_t k3 = rt_u16_ord_key(s[3]); x3 = k3 > x3 ? k3 : x3; n3 = k3 < n3 ? k3 : n3;
        }
        dst[c] = RT_U16_FIN(x0, n0); dst[c + 1] = RT_U16_FIN(x1, n1);
        dst[c + 2] = RT_U16_FIN(x2, n2); dst[c + 3] = RT_U16_FIN(x3, n3);
    } else if (cnt == 3) {
        int16_t x0 = rt_u16_ord_key(init[c]), n0 = x0;
        int16_t x1 = rt_u16_ord_key(init[c + 1]), n1 = x1;
        int16_t x2 = rt_u16_ord_key(init[c + 2]), n2 = x2;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const uint16_t *s = base + a * inner + c;
            int16_t k0 = rt_u16_ord_key(s[0]); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int16_t k1 = rt_u16_ord_key(s[1]); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
            int16_t k2 = rt_u16_ord_key(s[2]); x2 = k2 > x2 ? k2 : x2; n2 = k2 < n2 ? k2 : n2;
        }
        dst[c] = RT_U16_FIN(x0, n0); dst[c + 1] = RT_U16_FIN(x1, n1); dst[c + 2] = RT_U16_FIN(x2, n2);
    } else if (cnt == 2) {
        int16_t x0 = rt_u16_ord_key(init[c]), n0 = x0;
        int16_t x1 = rt_u16_ord_key(init[c + 1]), n1 = x1;
        for (int64_t a = a_st; a < axis_len; ++a) {
            const uint16_t *s = base + a * inner + c;
            int16_t k0 = rt_u16_ord_key(s[0]); x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
            int16_t k1 = rt_u16_ord_key(s[1]); x1 = k1 > x1 ? k1 : x1; n1 = k1 < n1 ? k1 : n1;
        }
        dst[c] = RT_U16_FIN(x0, n0); dst[c + 1] = RT_U16_FIN(x1, n1);
    } else if (cnt == 1) {
        int16_t x0 = rt_u16_ord_key(init[c]), n0 = x0;
        for (int64_t a = a_st; a < axis_len; ++a) {
            int16_t k0 = rt_u16_ord_key(base[a * inner + c]);
            x0 = k0 > x0 ? k0 : x0; n0 = k0 < n0 ? k0 : n0;
        }
        dst[c] = RT_U16_FIN(x0, n0);
    }
#undef RT_U16_FIN
}

#if defined(__AVX512BW__)
static inline __mmask32 rt_ops_m32(int64_t rem) {
    return rem >= 32 ? (__mmask32)0xFFFFFFFFu : (__mmask32)((1u << rem) - 1u);
}

static inline __m512i rt_ops_u16_key512(__m512i v, __m512i v7fff) {
    return _mm512_ternarylogic_epi32(v, _mm512_srai_epi16(v, 15), v7fff, 0x78);
}

static inline uint16_t rt_reduce_max_row_u16(const uint16_t * __restrict__ base, int64_t axis_len,
                                             uint16_t inf_bits, uint16_t qnan_out, uint16_t quiet_bit) {
    if (axis_len == 1) {
        uint16_t u = base[0];
        return (u & 0x7fffu) > inf_bits ? (uint16_t)(u | quiet_bit) : u;
    }
    const __m512i v7fff = _mm512_set1_epi16(0x7fff);
    const __m512i vinf = _mm512_set1_epi16((int16_t)inf_bits);
    const __m512i vninf_k = _mm512_set1_epi16((int16_t)(~inf_bits));
    const __m512i vninf_u = _mm512_set1_epi16((int16_t)(0x8000u | inf_bits));
    __m512i kmax, kmin;
    if (axis_len <= 32) {
        __m512i v = (axis_len == 32) ? _mm512_loadu_si512((const void *)base)
                                     : _mm512_mask_loadu_epi16(vninf_u, rt_ops_m32(axis_len), base);
        kmax = kmin = rt_ops_u16_key512(v, v7fff);
    } else {
        __m512i kmx0 = vninf_k, kmx1 = vninf_k, kmn0 = vinf, kmn1 = vinf;
        int64_t a = 0;
        for (; a + 64 <= axis_len; a += 64) {
            __m512i k0 = rt_ops_u16_key512(_mm512_loadu_si512((const void *)(base + a)), v7fff);
            __m512i k1 = rt_ops_u16_key512(_mm512_loadu_si512((const void *)(base + a + 32)), v7fff);
            kmx0 = _mm512_max_epi16(kmx0, k0); kmn0 = _mm512_min_epi16(kmn0, k0);
            kmx1 = _mm512_max_epi16(kmx1, k1); kmn1 = _mm512_min_epi16(kmn1, k1);
        }
        kmax = _mm512_max_epi16(kmx0, kmx1);
        kmin = _mm512_min_epi16(kmn0, kmn1);
        for (; a < axis_len; a += 32) {
            int64_t rem = axis_len - a;
            __m512i v = (rem >= 32) ? _mm512_loadu_si512((const void *)(base + a))
                                    : _mm512_mask_loadu_epi16(vninf_u, rt_ops_m32(rem), base + a);
            __m512i k = rt_ops_u16_key512(v, v7fff);
            kmax = _mm512_max_epi16(kmax, k);
            kmin = _mm512_min_epi16(kmin, k);
        }
    }
    if (__builtin_expect((_mm512_cmpgt_epi16_mask(kmax, vinf) |
                          _mm512_cmplt_epi16_mask(kmin, vninf_k)) != 0, 0))
        return qnan_out;
    __m256i m16 = _mm256_max_epi16(_mm512_castsi512_si256(kmax), _mm512_extracti64x4_epi64(kmax, 1));
    __m128i m8 = _mm_max_epi16(_mm256_castsi256_si128(m16), _mm256_extracti128_si256(m16, 1));
    m8 = _mm_max_epi16(m8, _mm_srli_si128(m8, 8));
    m8 = _mm_max_epi16(m8, _mm_srli_si128(m8, 4));
    m8 = _mm_max_epi16(m8, _mm_srli_si128(m8, 2));
    return rt_u16_unkey((int16_t)_mm_extract_epi16(m8, 0));
}

static inline void rt_reduce_max_inner_u16(uint16_t * __restrict__ dst, const uint16_t * __restrict__ base,
                                           int64_t axis_len, int64_t inner,
                                           uint16_t inf_bits, uint16_t qnan_out, uint16_t quiet_bit) {
    if (axis_len == 1) {
        for (int64_t i = 0; i < inner; ++i) {
            uint16_t u = base[i];
            dst[i] = (u & 0x7fffu) > inf_bits ? (uint16_t)(u | quiet_bit) : u;
        }
        return;
    }
    const __m512i v7fff = _mm512_set1_epi16(0x7fff);
    const __m512i vinf = _mm512_set1_epi16((int16_t)inf_bits);
    const __m512i vninf_k = _mm512_set1_epi16((int16_t)(~inf_bits));
    const __m512i vninf_u = _mm512_set1_epi16((int16_t)(0x8000u | inf_bits));
    const __m512i vqnan = _mm512_set1_epi16((int16_t)qnan_out);
    if (inner <= 32) {
        __mmask32 km = rt_ops_m32(inner);
        __m512i k0 = rt_ops_u16_key512(_mm512_mask_loadu_epi16(vninf_u, km, base), v7fff);
        __m512i kmax = k0, kmin = k0;
        for (int64_t a = 1; a < axis_len; ++a) {
            __m512i ks = rt_ops_u16_key512(_mm512_mask_loadu_epi16(vninf_u, km, base + a * inner), v7fff);
            kmax = _mm512_max_epi16(kmax, ks);
            kmin = _mm512_min_epi16(kmin, ks);
        }
        __mmask32 nm = _mm512_cmpgt_epi16_mask(kmax, vinf) | _mm512_cmplt_epi16_mask(kmin, vninf_k);
        _mm512_mask_storeu_epi16(dst, km, _mm512_mask_mov_epi16(rt_ops_u16_key512(kmax, v7fff), nm, vqnan));
        return;
    }
    int64_t full = inner & ~INT64_C(31);
    for (int64_t i = 0; i < full; i += 32) {
        __m512i k = rt_ops_u16_key512(_mm512_loadu_si512((const void *)(base + i)), v7fff);
        __mmask32 nm = _mm512_cmpgt_epi16_mask(k, vinf) | _mm512_cmplt_epi16_mask(k, vninf_k);
        _mm512_storeu_si512((void *)(dst + i), _mm512_mask_mov_epi16(k, nm, v7fff));
    }
    for (int64_t a = 1; a < axis_len; ++a) {
        const uint16_t *src = base + a * inner;
        for (int64_t i = 0; i < full; i += 32) {
            __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
            __m512i ks = rt_ops_u16_key512(_mm512_loadu_si512((const void *)(src + i)), v7fff);
            __mmask32 nm = _mm512_cmpgt_epi16_mask(ks, vinf) | _mm512_cmplt_epi16_mask(ks, vninf_k);
            ks = _mm512_mask_mov_epi16(ks, nm, v7fff);
            _mm512_storeu_si512((void *)(dst + i), _mm512_max_epi16(kd, ks));
        }
    }
    for (int64_t i = 0; i < full; i += 32) {
        __m512i kd = _mm512_loadu_si512((const void *)(dst + i));
        __mmask32 nm = _mm512_cmpgt_epi16_mask(kd, vinf);
        _mm512_storeu_si512((void *)(dst + i), _mm512_mask_mov_epi16(rt_ops_u16_key512(kd, v7fff), nm, vqnan));
    }
    if (full < inner) {
        __mmask32 km = rt_ops_m32(inner - full);
        __m512i k0 = rt_ops_u16_key512(_mm512_mask_loadu_epi16(vninf_u, km, base + full), v7fff);
        __m512i kmax = k0, kmin = k0;
        for (int64_t a = 1; a < axis_len; ++a) {
            __m512i ks = rt_ops_u16_key512(_mm512_mask_loadu_epi16(vninf_u, km, base + a * inner + full), v7fff);
            kmax = _mm512_max_epi16(kmax, ks);
            kmin = _mm512_min_epi16(kmin, ks);
        }
        __mmask32 nm = _mm512_cmpgt_epi16_mask(kmax, vinf) | _mm512_cmplt_epi16_mask(kmin, vninf_k);
        _mm512_mask_storeu_epi16(dst + full, km, _mm512_mask_mov_epi16(rt_ops_u16_key512(kmax, v7fff), nm, vqnan));
    }
}
#elif defined(__AVX2__)
static inline __m256i rt_ops_u16_key256(__m256i v, __m256i v7fff) {
    return _mm256_xor_si256(v, _mm256_and_si256(_mm256_srai_epi16(v, 15), v7fff));
}

static inline uint16_t rt_reduce_max_row_u16(const uint16_t * __restrict__ base, int64_t axis_len,
                                             uint16_t inf_bits, uint16_t qnan_out, uint16_t quiet_bit) {
    if (axis_len == 1) {
        uint16_t u = base[0];
        return (u & 0x7fffu) > inf_bits ? (uint16_t)(u | quiet_bit) : u;
    }
    const __m256i v7fff = _mm256_set1_epi16(0x7fff);
    const __m256i vinf = _mm256_set1_epi16((int16_t)inf_bits);
    const __m256i vninf = _mm256_set1_epi16((int16_t)(~inf_bits));
    int64_t a = 0;
    int16_t skmax = (int16_t)(~inf_bits), skmin = (int16_t)inf_bits;
    if (axis_len >= 16) {
        __m256i kmx0 = vninf, kmx1 = vninf, kmn0 = vinf, kmn1 = vinf;
        for (; a + 32 <= axis_len; a += 32) {
            __m256i k0 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a)), v7fff);
            __m256i k1 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a + 16)), v7fff);
            kmx0 = _mm256_max_epi16(kmx0, k0); kmn0 = _mm256_min_epi16(kmn0, k0);
            kmx1 = _mm256_max_epi16(kmx1, k1); kmn1 = _mm256_min_epi16(kmn1, k1);
        }
        __m256i kmax = _mm256_max_epi16(kmx0, kmx1);
        __m256i kmin = _mm256_min_epi16(kmn0, kmn1);
        if (a + 16 <= axis_len) {
            __m256i k0 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a)), v7fff);
            kmax = _mm256_max_epi16(kmax, k0);
            kmin = _mm256_min_epi16(kmin, k0);
            a += 16;
        }
        __m256i bad = _mm256_or_si256(_mm256_cmpgt_epi16(kmax, vinf), _mm256_cmpgt_epi16(vninf, kmin));
        if (__builtin_expect(_mm256_movemask_epi8(bad) != 0, 0)) return qnan_out;
        __m128i m8 = _mm_max_epi16(_mm256_castsi256_si128(kmax), _mm256_extracti128_si256(kmax, 1));
        m8 = _mm_max_epi16(m8, _mm_srli_si128(m8, 8));
        m8 = _mm_max_epi16(m8, _mm_srli_si128(m8, 4));
        m8 = _mm_max_epi16(m8, _mm_srli_si128(m8, 2));
        skmax = (int16_t)_mm_extract_epi16(m8, 0);
    }
    for (; a < axis_len; ++a) {
        int16_t k = rt_u16_ord_key(base[a]);
        if (k > skmax) skmax = k;
        if (k < skmin) skmin = k;
    }
    if (__builtin_expect(skmax > (int16_t)inf_bits || skmin < (int16_t)(~inf_bits), 0)) return qnan_out;
    return rt_u16_unkey(skmax);
}

static inline void rt_reduce_max_inner_u16(uint16_t * __restrict__ dst, const uint16_t * __restrict__ base,
                                           int64_t axis_len, int64_t inner,
                                           uint16_t inf_bits, uint16_t qnan_out, uint16_t quiet_bit) {
    if (axis_len == 1) {
        for (int64_t i = 0; i < inner; ++i) {
            uint16_t u = base[i];
            dst[i] = (u & 0x7fffu) > inf_bits ? (uint16_t)(u | quiet_bit) : u;
        }
        return;
    }
    if (inner < 16) {
        int64_t c = 0;
        for (; c + 4 <= inner; c += 4)
            rt_rmax_u16_cols_scalar(dst, base, axis_len, inner, c, 4, inf_bits, qnan_out, false);
        if (c < inner)
            rt_rmax_u16_cols_scalar(dst, base, axis_len, inner, c, inner - c, inf_bits, qnan_out, false);
        return;
    }
    const __m256i v7fff = _mm256_set1_epi16(0x7fff);
    const __m256i vinf = _mm256_set1_epi16((int16_t)inf_bits);
    const __m256i vninf = _mm256_set1_epi16((int16_t)(~inf_bits));
    const __m256i vqnan = _mm256_set1_epi16((int16_t)qnan_out);
    if (inner <= 32) {
        if (inner == 16) {
            __m256i k0 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)base), v7fff);
            __m256i kmax = k0, kmin = k0;
            for (int64_t a = 1; a < axis_len; ++a) {
                __m256i k = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + a * 16)), v7fff);
                kmax = _mm256_max_epi16(kmax, k);
                kmin = _mm256_min_epi16(kmin, k);
            }
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi16(kmax, vinf), _mm256_cmpgt_epi16(vninf, kmin));
            _mm256_storeu_si256((__m256i *)(void *)dst, _mm256_blendv_epi8(rt_ops_u16_key256(kmax, v7fff), vqnan, nm));
            return;
        }
        const int64_t off1 = inner - 16;
        __m256i k0 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)base), v7fff);
        __m256i k1 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + off1)), v7fff);
        __m256i kmx0 = k0, kmn0 = k0, kmx1 = k1, kmn1 = k1;
        for (int64_t a = 1; a < axis_len; ++a) {
            const uint16_t *src = base + a * inner;
            __m256i s0 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)src), v7fff);
            __m256i s1 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + off1)), v7fff);
            kmx0 = _mm256_max_epi16(kmx0, s0); kmn0 = _mm256_min_epi16(kmn0, s0);
            kmx1 = _mm256_max_epi16(kmx1, s1); kmn1 = _mm256_min_epi16(kmn1, s1);
        }
        __m256i nm0 = _mm256_or_si256(_mm256_cmpgt_epi16(kmx0, vinf), _mm256_cmpgt_epi16(vninf, kmn0));
        __m256i nm1 = _mm256_or_si256(_mm256_cmpgt_epi16(kmx1, vinf), _mm256_cmpgt_epi16(vninf, kmn1));
        _mm256_storeu_si256((__m256i *)(void *)dst, _mm256_blendv_epi8(rt_ops_u16_key256(kmx0, v7fff), vqnan, nm0));
        _mm256_storeu_si256((__m256i *)(void *)(dst + off1), _mm256_blendv_epi8(rt_ops_u16_key256(kmx1, v7fff), vqnan, nm1));
        return;
    }
    if (inner <= 128 && (uint64_t)axis_len * (uint64_t)inner * 2u <= RT_RMAX_MEDIUM_MAX_BYTES) {
        int64_t a_blk = (int64_t)(RT_RMAX_STRIP_CHUNK_BYTES / ((uint64_t)inner * 2u));
        if (a_blk < 16) a_blk = 16;
        for (int64_t a0 = 0; a0 < axis_len; a0 += a_blk) {
            const uint16_t *cb = base + a0 * inner;
            int64_t alen = (axis_len - a0 < a_blk) ? (axis_len - a0) : a_blk;
            bool merge = (a0 > 0);
            const uint16_t *init = merge ? dst : cb;
            int64_t a_st = merge ? 0 : 1;
            int64_t c = 0;
            for (; c + 16 <= inner; c += 16) {
                __m256i k0 = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(init + c)), v7fff);
                __m256i kmax = k0, kmin = k0;
                for (int64_t a = a_st; a < alen; ++a) {
                    __m256i k = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(cb + a * inner + c)), v7fff);
                    kmax = _mm256_max_epi16(kmax, k);
                    kmin = _mm256_min_epi16(kmin, k);
                }
                __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi16(kmax, vinf), _mm256_cmpgt_epi16(vninf, kmin));
                _mm256_storeu_si256((__m256i *)(void *)(dst + c), _mm256_blendv_epi8(rt_ops_u16_key256(kmax, v7fff), vqnan, nm));
            }
            for (; c + 4 <= inner; c += 4)
                rt_rmax_u16_cols_scalar(dst, cb, alen, inner, c, 4, inf_bits, qnan_out, merge);
            if (c < inner)
                rt_rmax_u16_cols_scalar(dst, cb, alen, inner, c, inner - c, inf_bits, qnan_out, merge);
        }
        return;
    }
    int64_t full = inner & ~INT64_C(15);
    int16_t *kd_tail = (int16_t *)(void *)dst;
    for (int64_t i = 0; i < full; i += 16) {
        __m256i k = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(base + i)), v7fff);
        __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi16(k, vinf), _mm256_cmpgt_epi16(vninf, k));
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_blendv_epi8(k, v7fff, nm));
    }
    for (int64_t t = full; t < inner; ++t) kd_tail[t] = rt_u16_ord_key_nanmax(base[t], inf_bits);
    for (int64_t a = 1; a < axis_len; ++a) {
        const uint16_t *src = base + a * inner;
        for (int64_t i = 0; i < full; i += 16) {
            __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
            __m256i ks = rt_ops_u16_key256(_mm256_loadu_si256((const __m256i *)(const void *)(src + i)), v7fff);
            __m256i nm = _mm256_or_si256(_mm256_cmpgt_epi16(ks, vinf), _mm256_cmpgt_epi16(vninf, ks));
            ks = _mm256_blendv_epi8(ks, v7fff, nm);
            _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_max_epi16(kd, ks));
        }
        for (int64_t t = full; t < inner; ++t) {
            int16_t ks = rt_u16_ord_key_nanmax(src[t], inf_bits);
            if (ks > kd_tail[t]) kd_tail[t] = ks;
        }
    }
    for (int64_t i = 0; i < full; i += 16) {
        __m256i kd = _mm256_loadu_si256((const __m256i *)(const void *)(dst + i));
        __m256i nm = _mm256_cmpgt_epi16(kd, vinf);
        _mm256_storeu_si256((__m256i *)(void *)(dst + i), _mm256_blendv_epi8(rt_ops_u16_key256(kd, v7fff), vqnan, nm));
    }
    for (int64_t t = full; t < inner; ++t)
        dst[t] = kd_tail[t] > (int16_t)inf_bits ? qnan_out : rt_u16_unkey(kd_tail[t]);
}
#else
static inline uint16_t rt_reduce_max_row_u16(const uint16_t * __restrict__ base, int64_t axis_len,
                                             uint16_t inf_bits, uint16_t qnan_out, uint16_t quiet_bit) {
    if (axis_len == 1) {
        uint16_t u = base[0];
        return (u & 0x7fffu) > inf_bits ? (uint16_t)(u | quiet_bit) : u;
    }
    int16_t kmx0 = (int16_t)(~inf_bits), kmx1 = kmx0, kmx2 = kmx0, kmx3 = kmx0;
    int16_t kmn0 = (int16_t)inf_bits, kmn1 = kmn0, kmn2 = kmn0, kmn3 = kmn0;
    int64_t a = 0;
    for (; a + 4 <= axis_len; a += 4) {
        int16_t k0 = rt_u16_ord_key(base[a]);
        int16_t k1 = rt_u16_ord_key(base[a + 1]);
        int16_t k2 = rt_u16_ord_key(base[a + 2]);
        int16_t k3 = rt_u16_ord_key(base[a + 3]);
        kmx0 = k0 > kmx0 ? k0 : kmx0; kmn0 = k0 < kmn0 ? k0 : kmn0;
        kmx1 = k1 > kmx1 ? k1 : kmx1; kmn1 = k1 < kmn1 ? k1 : kmn1;
        kmx2 = k2 > kmx2 ? k2 : kmx2; kmn2 = k2 < kmn2 ? k2 : kmn2;
        kmx3 = k3 > kmx3 ? k3 : kmx3; kmn3 = k3 < kmn3 ? k3 : kmn3;
    }
    kmx0 = kmx1 > kmx0 ? kmx1 : kmx0; kmx2 = kmx3 > kmx2 ? kmx3 : kmx2; kmx0 = kmx2 > kmx0 ? kmx2 : kmx0;
    kmn0 = kmn1 < kmn0 ? kmn1 : kmn0; kmn2 = kmn3 < kmn2 ? kmn3 : kmn2; kmn0 = kmn2 < kmn0 ? kmn2 : kmn0;
    for (; a < axis_len; ++a) {
        int16_t k = rt_u16_ord_key(base[a]);
        if (k > kmx0) kmx0 = k;
        if (k < kmn0) kmn0 = k;
    }
    if (__builtin_expect(kmx0 > (int16_t)inf_bits || kmn0 < (int16_t)(~inf_bits), 0)) return qnan_out;
    return rt_u16_unkey(kmx0);
}

static inline void rt_reduce_max_inner_u16(uint16_t * __restrict__ dst, const uint16_t * __restrict__ base,
                                           int64_t axis_len, int64_t inner,
                                           uint16_t inf_bits, uint16_t qnan_out, uint16_t quiet_bit) {
    if (axis_len == 1) {
        for (int64_t i = 0; i < inner; ++i) {
            uint16_t u = base[i];
            dst[i] = (u & 0x7fffu) > inf_bits ? (uint16_t)(u | quiet_bit) : u;
        }
        return;
    }
    if (inner <= 16) {
        int64_t c = 0;
        for (; c + 4 <= inner; c += 4)
            rt_rmax_u16_cols_scalar(dst, base, axis_len, inner, c, 4, inf_bits, qnan_out, false);
        if (c < inner)
            rt_rmax_u16_cols_scalar(dst, base, axis_len, inner, c, inner - c, inf_bits, qnan_out, false);
        return;
    }
    int16_t *kd = (int16_t *)dst;
    for (int64_t i = 0; i < inner; ++i) kd[i] = rt_u16_ord_key_nanmax(base[i], inf_bits);
    for (int64_t a = 1; a < axis_len; ++a) {
        const uint16_t *src = base + a * inner;
        for (int64_t i = 0; i < inner; ++i) {
            int16_t k = rt_u16_ord_key_nanmax(src[i], inf_bits);
            kd[i] = k > kd[i] ? k : kd[i];
        }
    }
    for (int64_t i = 0; i < inner; ++i)
        dst[i] = kd[i] > (int16_t)inf_bits ? qnan_out : rt_u16_unkey(kd[i]);
}
#endif

static bool rt_op_reduce_axis(RtState *st, const char *op, const RtSlot *in,
                              int64_t outer, int64_t axis_len, int64_t inner,
                              uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (in && in->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!op || !in || !rt_is_std_dtype(in->dtype) || outer < 0 || axis_len < 0 || inner < 0)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid reduce_axis args");
    bool is_sum = (strcmp(op, "sum") == 0);
    bool is_max = (strcmp(op, "max") == 0);
    if (!is_sum && !is_max)
        return rt_op_err(errcode, errbuf, errsz, "BAD_OP", "reduce_axis op must be sum or max");
    if (is_max && axis_len <= 0)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "reduce max requires axis_len > 0");
    int64_t oa = 0, oai = 0, oi = 0;
    if (__builtin_mul_overflow(outer, axis_len, &oa) ||
        __builtin_mul_overflow(oa, inner, &oai) ||
        __builtin_mul_overflow(outer, inner, &oi) ||
        oai != in->numel)
        return rt_op_err(errcode, errbuf, errsz, "SHAPE_MISMATCH", "reduce_axis numel mismatch");

    int slot = rt_alloc_slot_ex(st, in->dtype, oi, is_sum && inner > 1, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (axis_len == 0 || outer == 0 || inner == 0) {
        if (out->nbytes > 0) memset(out->host_ptr, 0, out->nbytes);
        return true;
    }

    if (in->dtype == DT_F32) {
        const float * __restrict__ ip = (const float *)in->host_ptr;
        float * __restrict__ op_p = (float *)out->host_ptr;
        if (inner == 1) {
            if (is_sum) {
                for (int64_t o = 0; o < outer; ++o) {
                    const float * __restrict__ base = ip + o * axis_len;
                    int64_t a = 0;
                    float acc = 0.0f;
#if defined(__AVX512F__)
                    if (axis_len >= 16) {
                        __m512 vacc = _mm512_setzero_ps();
                        for (; a + 16 <= axis_len; a += 16) {
                            vacc = _mm512_add_ps(vacc, _mm512_loadu_ps(base + a));
                        }
                        acc = _mm512_reduce_add_ps(vacc);
                    }
#endif
                    for (; a < axis_len; ++a) acc += base[a];
                    op_p[o] = acc;
                }
            } else if (axis_len == 1) {
                memcpy(op_p, ip, (size_t)outer * sizeof(float));
            } else {
                for (int64_t o = 0; o < outer; ++o) {
                    op_p[o] = rt_reduce_max_row_f32(ip + o * axis_len, axis_len);
                }
            }
        } else {
            for (int64_t o = 0; o < outer; ++o) {
                float * __restrict__ dst = op_p + o * inner;
                const float * __restrict__ base = ip + o * axis_len * inner;
                if (is_sum) {
                    for (int64_t a = 0; a < axis_len; ++a) {
                        const float * __restrict__ src = base + a * inner;
                        int64_t i = 0;
#if defined(__AVX512F__)
                        for (; i + 16 <= inner; i += 16) {
                            _mm512_storeu_ps(dst + i, _mm512_add_ps(_mm512_loadu_ps(dst + i), _mm512_loadu_ps(src + i)));
                        }
#endif
                        for (; i < inner; ++i) dst[i] += src[i];
                    }
                } else {
                    rt_reduce_max_inner_f32(dst, base, axis_len, inner);
                }
            }
        }
    } else if (in->dtype == DT_F64) {
        const double * __restrict__ ip = (const double *)in->host_ptr;
        double * __restrict__ op_p = (double *)out->host_ptr;
        if (is_sum && inner == 1) {
            /* Interleave independent row sums for long rows or in-cache data.
             * Large batches of short rows use a single sequential stream. */
            int64_t o = 0;
            int64_t interleave_end = (axis_len >= 512 || oai <= 65536) ? outer & ~INT64_C(3) : 0;
            for (; o < interleave_end; o += 4) {
                const double *a0 = ip + o * axis_len;
                const double *a1 = a0 + axis_len;
                const double *a2 = a1 + axis_len;
                const double *a3 = a2 + axis_len;
                double s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
                for (int64_t a = 0; a < axis_len; ++a) {
                    s0 += a0[a]; s1 += a1[a]; s2 += a2[a]; s3 += a3[a];
                }
                op_p[o] = s0; op_p[o + 1] = s1;
                op_p[o + 2] = s2; op_p[o + 3] = s3;
            }
            for (; o < outer; ++o) {
                const double *row = ip + o * axis_len;
                double acc = 0.0;
                for (int64_t a = 0; a < axis_len; ++a) acc += row[a];
                op_p[o] = acc;
            }
            return true;
        }
        if (is_max && inner == 1) {
            if (axis_len == 1) {
                memcpy(op_p, ip, (size_t)outer * sizeof(double));
            } else {
                for (int64_t o = 0; o < outer; ++o) {
                    op_p[o] = rt_reduce_max_row_f64(ip + o * axis_len, axis_len);
                }
            }
            return true;
        }
        for (int64_t o = 0; o < outer; ++o) {
            double *dst = op_p + o * inner;
            const double *base = ip + o * axis_len * inner;
            if (is_sum) {
                for (int64_t a = 0; a < axis_len; ++a) {
                    const double *src = base + a * inner;
                    int64_t i = 0;
#if defined(__AVX512F__)
                    for (; i + 8 <= inner; i += 8) {
                        _mm512_storeu_pd(dst + i, _mm512_add_pd(_mm512_loadu_pd(dst + i), _mm512_loadu_pd(src + i)));
                    }
#endif
                    for (; i < inner; ++i) dst[i] += src[i];
                }
            } else {
                rt_reduce_max_inner_f64(dst, base, axis_len, inner);
            }
        }
    } else if (in->dtype == DT_F16 || in->dtype == DT_BF16) {
        const uint16_t * __restrict__ ip = (const uint16_t *)in->host_ptr;
        uint16_t * __restrict__ op_p = (uint16_t *)out->host_ptr;
        bool is_f16 = (in->dtype == DT_F16);
        if (is_max) {
            uint16_t inf_bits = is_f16 ? 0x7c00u : 0x7f80u;
            uint16_t qnan_out = is_f16 ? 0x7e00u : 0x7fc0u;
            uint16_t quiet_bit = is_f16 ? 0x0200u : 0x0040u;
            if (inner == 1) {
                for (int64_t o = 0; o < outer; ++o) {
                    op_p[o] = rt_reduce_max_row_u16(ip + o * axis_len, axis_len, inf_bits, qnan_out, quiet_bit);
                }
            } else {
                for (int64_t o = 0; o < outer; ++o) {
                    rt_reduce_max_inner_u16(op_p + o * inner, ip + o * axis_len * inner,
                                            axis_len, inner, inf_bits, qnan_out, quiet_bit);
                }
            }
            return true;
        }
        for (int64_t o = 0; o < outer; ++o) {
            uint16_t *dst = op_p + o * inner;
            const uint16_t *base = ip + o * axis_len * inner;
            for (int64_t i = 0; i < inner; ++i) {
                float acc = 0.0f;
                for (int64_t a = 0; a < axis_len; ++a) {
                    uint16_t bits = base[a * inner + i];
                    acc += is_f16 ? rt_f16_to_f32(bits) : rt_bf16_to_f32(bits);
                }
                dst[i] = is_f16 ? rt_f32_to_f16(acc) : rt_f32_to_bf16(acc);
            }
        }
    } else if (in->dtype == DT_I32 || in->dtype == DT_I64) {
        for (int64_t o = 0; o < outer; ++o) {
            for (int64_t i = 0; i < inner; ++i) {
                int64_t acc = is_sum ? 0 : rt_get_i64(in, o * axis_len * inner + i);
                int64_t start = is_sum ? 0 : 1;
                for (int64_t a = start; a < axis_len; ++a) {
                    int64_t v = rt_get_i64(in, (o * axis_len + a) * inner + i);
                    acc = is_sum ? (int64_t)((uint64_t)acc + (uint64_t)v) : (v > acc ? v : acc);
                }
                rt_set_i64(out, o * inner + i, acc);
            }
        }
    } else {
        for (int64_t o = 0; o < outer; ++o) {
            for (int64_t i = 0; i < inner; ++i) {
                uint64_t acc = is_sum ? 0 : rt_get_u64(in, o * axis_len * inner + i);
                int64_t start = is_sum ? 0 : 1;
                for (int64_t a = start; a < axis_len; ++a) {
                    uint64_t v = rt_get_u64(in, (o * axis_len + a) * inner + i);
                    acc = is_sum ? (acc + v) : (v > acc ? v : acc);
                }
                rt_set_u64(out, o * inner + i, acc);
            }
        }
    }
    return true;
}

/* 11. Gather */
static bool rt_op_gather(RtState *st, const RtSlot *table, const RtSlot *idx,
                         int64_t rows, int64_t cols, uint64_t *out_h,
                         char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (table && table->is_cuda) || (idx && idx->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t rc = 0, out_n = 0;
    if (!table || !idx || !rt_is_std_dtype(table->dtype) ||
        (idx->dtype != DT_I32 && idx->dtype != DT_I64) ||
        rows < 0 || cols < 0 ||
        __builtin_mul_overflow(rows, cols, &rc) ||
        __builtin_mul_overflow(idx->numel, cols, &out_n) ||
        table->numel < rc)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid gather args");
    int slot = rt_alloc_slot_ex(st, table->dtype, out_n, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    size_t row_bytes = (size_t)cols * rt_dtype_size(table->dtype);
    const uint8_t *tp = (const uint8_t *)table->host_ptr;
    uint8_t *op_p = (uint8_t *)out->host_ptr;
    for (int64_t i = 0; i < idx->numel; ++i) {
        int64_t r = (idx->dtype == DT_I32) ? (int64_t)((const int32_t *)idx->host_ptr)[i]
                                           : ((const int64_t *)idx->host_ptr)[i];
        if (r < 0 || r >= rows) {
            rt_free_slot_idx(st, slot); *out_h = 0;
            return rt_op_err(errcode, errbuf, errsz, "OOB", "gather index out of bounds");
        }
        if (row_bytes > 0) memcpy(op_p + (size_t)i * row_bytes, tp + (size_t)r * row_bytes, row_bytes);
    }
    return true;
}

/* 12. Scatter add */
static bool rt_op_scatter_add(RtState *st, int64_t rows, int64_t cols,
                              const RtSlot *idx, const RtSlot *src, uint64_t *out_h,
                              char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (idx && idx->is_cuda) || (src && src->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t ic = 0, rc = 0;
    if (!idx || !src || (idx->dtype != DT_I32 && idx->dtype != DT_I64) ||
        (src->dtype != DT_F32 && src->dtype != DT_F64 && src->dtype != DT_F16 && src->dtype != DT_BF16) ||
        rows < 0 || cols < 0 ||
        __builtin_mul_overflow(idx->numel, cols, &ic) ||
        __builtin_mul_overflow(rows, cols, &rc) ||
        src->numel != ic)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid scatter_add args");
    int slot = rt_alloc_slot(st, src->dtype, rc, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (out->nbytes > 0) memset(out->host_ptr, 0, out->nbytes);
    if (src->dtype == DT_F16 || src->dtype == DT_BF16) {
        bool is_f16 = (src->dtype == DT_F16);
        float *acc = (float *)calloc((size_t)(rc > 0 ? rc : 1), sizeof(float));
        if (!acc) {
            rt_free_slot_idx(st, slot); *out_h = 0;
            return rt_op_err(errcode, errbuf, errsz, "ALLOC_FAIL", "scatter_add f32 accumulator OOM");
        }
        for (int64_t i = 0; i < idx->numel; ++i) {
            int64_t r = (idx->dtype == DT_I32) ? (int64_t)((const int32_t *)idx->host_ptr)[i]
                                               : ((const int64_t *)idx->host_ptr)[i];
            if (r < 0 || r >= rows) {
                free(acc);
                rt_free_slot_idx(st, slot); *out_h = 0;
                return rt_op_err(errcode, errbuf, errsz, "OOB", "scatter_add index out of bounds");
            }
            const uint16_t *sp = (const uint16_t *)src->host_ptr + i * cols;
            float *dp = acc + r * cols;
            for (int64_t c = 0; c < cols; ++c) {
                dp[c] += is_f16 ? rt_f16_to_f32(sp[c]) : rt_bf16_to_f32(sp[c]);
            }
        }
        uint16_t *op_p = (uint16_t *)out->host_ptr;
        for (int64_t j = 0; j < rc; ++j) {
            op_p[j] = is_f16 ? rt_f32_to_f16(acc[j]) : rt_f32_to_bf16(acc[j]);
        }
        free(acc);
        return true;
    }
    for (int64_t i = 0; i < idx->numel; ++i) {
        int64_t r = (idx->dtype == DT_I32) ? (int64_t)((const int32_t *)idx->host_ptr)[i]
                                           : ((const int64_t *)idx->host_ptr)[i];
        if (r < 0 || r >= rows) {
            rt_free_slot_idx(st, slot); *out_h = 0;
            return rt_op_err(errcode, errbuf, errsz, "OOB", "scatter_add index out of bounds");
        }
        if (src->dtype == DT_F32) {
            const float *sp = (const float *)src->host_ptr + i * cols;
            float *dp = (float *)out->host_ptr + r * cols;
            int64_t c = 0;
#if defined(__AVX512F__)
            for (; c + 16 <= cols; c += 16) {
                __m512 dv = _mm512_loadu_ps(dp + c);
                __m512 sv = _mm512_loadu_ps(sp + c);
                _mm512_storeu_ps(dp + c, _mm512_add_ps(dv, sv));
            }
#endif
            for (; c < cols; ++c) dp[c] += sp[c];
        } else {
            const double *sp = (const double *)src->host_ptr + i * cols;
            double *dp = (double *)out->host_ptr + r * cols;
            for (int64_t c = 0; c < cols; ++c) dp[c] += sp[c];
        }
    }
    return true;
}

/* -------------------------------------------------------------------------
 * M9: Deterministic Quantization, QGEMM (AVX-512 VNNI/F, AVX2, Scalar),
 *     Typed KV Pool Allocation/Apply, and Ragged GQA PagedAttention
 * ------------------------------------------------------------------------- */

typedef enum {
    RT_QUANT_NONE = 0,
    RT_QUANT_Q8_0 = 1,
    RT_QUANT_Q8_VNNI = 2,
    RT_QUANT_Q4_G32 = 3,
    RT_QUANT_Q4_G64 = 4,
    RT_QUANT_Q4_G128 = 5
} RtQuantScheme;

typedef enum {
    RT_QGEMM_IMPL_SCALAR = 0,
    RT_QGEMM_IMPL_AVX2 = 1,
    RT_QGEMM_IMPL_AVX512 = 2
} RtQgemmImpl;

static inline bool rt_parse_quant_pack_scheme(const char *s, int64_t group_size,
                                              RtQuantScheme *out_scheme, int64_t *out_g) {
    if (!s) return false;
    if (strcmp(s, "q8_0") == 0) {
        if (group_size != 0) return false;
        *out_scheme = RT_QUANT_Q8_0;
        *out_g = 0;
        return true;
    }
    if (strcmp(s, "q4_g32") == 0) {
        if (group_size != 32) return false;
        *out_scheme = RT_QUANT_Q4_G32;
        *out_g = 32;
        return true;
    }
    if (strcmp(s, "q4_g64") == 0) {
        if (group_size != 64) return false;
        *out_scheme = RT_QUANT_Q4_G64;
        *out_g = 64;
        return true;
    }
    if (strcmp(s, "q4_g128") == 0) {
        if (group_size != 128) return false;
        *out_scheme = RT_QUANT_Q4_G128;
        *out_g = 128;
        return true;
    }
    return false;
}

static inline bool rt_parse_qgemm_mode(const char *s, RtQuantScheme *out_mode, int64_t *out_g) {
    if (!s) return false;
    if (strcmp(s, "q8_0") == 0) { *out_mode = RT_QUANT_Q8_0; *out_g = 0; return true; }
    if (strcmp(s, "q8_vnni") == 0) { *out_mode = RT_QUANT_Q8_VNNI; *out_g = 0; return true; }
    if (strcmp(s, "q4_g32") == 0) { *out_mode = RT_QUANT_Q4_G32; *out_g = 32; return true; }
    if (strcmp(s, "q4_g64") == 0) { *out_mode = RT_QUANT_Q4_G64; *out_g = 64; return true; }
    if (strcmp(s, "q4_g128") == 0) { *out_mode = RT_QUANT_Q4_G128; *out_g = 128; return true; }
    return false;
}

static inline RtQgemmImpl rt_qgemm_select_impl_env(void) {
    const char *env = getenv("ALIEN_ML_QGEMM_IMPL");
    if (env && env[0] != '\0') {
        if (strcmp(env, "scalar") == 0) return RT_QGEMM_IMPL_SCALAR;
        if (strcmp(env, "avx2") == 0) {
#if defined(__AVX2__)
            return RT_QGEMM_IMPL_AVX2;
#else
            return RT_QGEMM_IMPL_SCALAR;
#endif
        }
        if (strcmp(env, "avx512") == 0) {
#if defined(__AVX512F__)
            return RT_QGEMM_IMPL_AVX512;
#elif defined(__AVX2__)
            return RT_QGEMM_IMPL_AVX2;
#else
            return RT_QGEMM_IMPL_SCALAR;
#endif
        }
    }
#if defined(__AVX512F__)
    return RT_QGEMM_IMPL_AVX512;
#elif defined(__AVX2__)
    return RT_QGEMM_IMPL_AVX2;
#else
    return RT_QGEMM_IMPL_SCALAR;
#endif
}

/* The SIMD tier is fixed for the daemon's lifetime, so resolve ALIEN_ML_QGEMM_IMPL once instead of
 * scanning the environment on every QGEMM. The cache is atomic so a call from any thread is race-free;
 * a race only recomputes the same value. */
static inline RtQgemmImpl rt_qgemm_select_impl(void) {
    static _Atomic int cached = -1;
    int v = atomic_load_explicit(&cached, memory_order_relaxed);
    if (v < 0) {
        v = (int)rt_qgemm_select_impl_env();
        atomic_store_explicit(&cached, v, memory_order_relaxed);
    }
    return (RtQgemmImpl)v;
}

/* Work (multiply-accumulates or equivalent) below which a QGEMM, PAGED_ATTN, or KV_POOL_APPLY runs
 * on the calling thread: waking pool workers costs more than these tiny decode-sized kernels. */
#define RT_QOP_PAR_MIN_WORK (INT64_C(1) << 20)

/* Returns how many pool threads `work` units deserve: 1 below RT_QOP_PAR_MIN_WORK, then one thread
 * per 128K MACs of work, bounded by the independent units available and the pool size. */
static inline int rt_qop_threads(double work, int64_t units) {
    if (work < (double)RT_QOP_PAR_MIN_WORK || units < 2) return 1;
    double want = work / 131072.0;
    int64_t t = want >= (double)RT_POOL_MAX_THREADS ? RT_POOL_MAX_THREADS : (int64_t)want;
    if (t > units) t = units;
    if (t < 1) t = 1;
    return (int)t;
}

/* Portable IEEE-754 integer-bit round-to-nearest-even (independent of fesetround & roundf). */
static inline int32_t rt_rne_i32(float x) {
    uint32_t u = 0;
    memcpy(&u, &x, sizeof(u));
    uint32_t sign = u >> 31;
    uint32_t exp = (u >> 23) & 0xFFu;
    uint32_t frac = u & 0x7FFFFFu;
    if (exp == 0xFFu) return 0;
    int32_t e = (int32_t)exp - 127;
    if (e < -1) return 0;
    if (e == -1) {
        if (frac == 0u) return 0;
        return sign ? -1 : 1;
    }
    if (e >= 31) {
        return sign ? INT32_MIN : INT32_MAX;
    }
    if (e >= 23) {
        uint32_t mag = (0x800000u | frac) << (uint32_t)(e - 23);
        return sign ? -(int32_t)mag : (int32_t)mag;
    }
    uint32_t sig = 0x800000u | frac;
    uint32_t shift = (uint32_t)(23 - e);
    uint32_t ipart = sig >> shift;
    uint32_t rem = sig & ((1u << shift) - 1u);
    uint32_t half = 1u << (shift - 1u);
    if (rem > half || (rem == half && (ipart & 1u) != 0u)) {
        ipart++;
    }
    return sign ? -(int32_t)ipart : (int32_t)ipart;
}

/* Shared deterministic scale helper used by QUANT_PACK_W, QUANT_PACK_S, and q8_vnni.
 * Fails closed (returns false) on any NaN or +/-Inf; canonicalizes -0.0f to +0.0f. */
static inline bool rt_quant_compute_scale_f32(const float *data, int64_t len, float qmax,
                                              float *out_scale, bool *out_all_zero) {
    float amax = 0.0f;
    int64_t i = 0;
#if defined(__AVX512F__)
    if (len > 0) {
        const __m512i sign_mask = _mm512_set1_epi32(0x7FFFFFFF);
        const __m512 vinf = _mm512_set1_ps(INFINITY);
        __m512 vmax0 = _mm512_setzero_ps();
        __m512 vmax1 = _mm512_setzero_ps();
        for (; i + 32 <= len; i += 32) {
            __m512 a0 = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_loadu_ps(data + i)), sign_mask));
            __m512 a1 = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_loadu_ps(data + i + 16)), sign_mask));
            if (_mm512_cmp_ps_mask(a0, vinf, _CMP_LT_OQ) != 0xFFFFu ||
                _mm512_cmp_ps_mask(a1, vinf, _CMP_LT_OQ) != 0xFFFFu) {
                return false;
            }
            vmax0 = _mm512_max_ps(vmax0, a0);
            vmax1 = _mm512_max_ps(vmax1, a1);
        }
        for (; i + 16 <= len; i += 16) {
            __m512 a0 = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_loadu_ps(data + i)), sign_mask));
            if (_mm512_cmp_ps_mask(a0, vinf, _CMP_LT_OQ) != 0xFFFFu) {
                return false;
            }
            vmax0 = _mm512_max_ps(vmax0, a0);
        }
        if (i < len) {
            __mmask16 mk = (__mmask16)((1u << (unsigned)(len - i)) - 1u);
            __m512 a0 = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(_mm512_maskz_loadu_ps(mk, data + i)), sign_mask));
            if (_mm512_cmp_ps_mask(a0, vinf, _CMP_LT_OQ) != 0xFFFFu) {
                return false;
            }
            vmax0 = _mm512_max_ps(vmax0, a0);
            i = len;
        }
        __m512 vm = _mm512_max_ps(vmax0, vmax1);
        __m128 lo4 = _mm_max_ps(_mm512_castps512_ps128(vm), _mm512_extractf32x4_ps(vm, 2));
        __m128 hi4 = _mm_max_ps(_mm512_extractf32x4_ps(vm, 1), _mm512_extractf32x4_ps(vm, 3));
        __m128 m4 = _mm_max_ps(lo4, hi4);
        m4 = _mm_max_ps(m4, _mm_movehl_ps(m4, m4));
        m4 = _mm_max_ss(m4, _mm_movehdup_ps(m4));
        amax = _mm_cvtss_f32(m4);
    }
#endif
    for (; i < len; ++i) {
        float x = data[i];
        if (!isfinite(x)) return false;
        if (x == 0.0f) x = 0.0f;
        float ax = (x < 0.0f) ? -x : x;
        if (ax > amax) amax = ax;
    }
    if (out_all_zero) *out_all_zero = (amax == 0.0f);
    if (amax == 0.0f) {
        *out_scale = 1.0f;
    } else {
        float sc = amax / qmax;
        /* Distinguish a nonzero row with an underflowed scale from an all-zero row. */
        *out_scale = sc > 0.0f ? sc : FLT_TRUE_MIN;
    }
    return true;
}

static inline int32_t rt_quant_clamp_i32(float x, float sc, int32_t lim) {
    if (x == 0.0f) return 0;
    float q = x / sc;
    if (q <= (float)(-lim)) return -lim;
    if (q >= (float)lim) return lim;
    return rt_rne_i32(q);
}

#if defined(__AVX512F__)
/* Quantizes 16 finite values with the scalar packer's division and nearest-even rounding.
 * Clamp before converting: for integral bounds this equals clamping the rounded quotient. */
static inline __m512i rt_quant_round16_mask_avx512(__mmask16 mk, __m512 x, __m512 scale, __m512 lo, __m512 hi) {
    __mmask16 nz = _mm512_mask_cmp_ps_mask(mk, x, _mm512_setzero_ps(), _CMP_NEQ_OQ);
    __m512 q = _mm512_maskz_div_ps(nz, x, scale);
    return _mm512_cvt_roundps_epi32(_mm512_maskz_max_ps(nz, lo, _mm512_min_ps(hi, q)),
                                    _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
}
static inline __m512i rt_quant_round16_avx512(__m512 x, __m512 scale, __m512 lo, __m512 hi) { return rt_quant_round16_mask_avx512((__mmask16)0xFFFFu, x, scale, lo, hi); }

/* Packs 32 rounded q4 values in consecutive low/high nibble pairs. */
static inline void rt_quant_pack_q4_chunk_avx512(const float *src, uint8_t *dst, __m512 scale) {
    const __m512 lo = _mm512_set1_ps(-7.0f), hi = _mm512_set1_ps(7.0f);
    const __m512i idx_even = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    const __m512i idx_odd = _mm512_setr_epi32(1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31);
    __m512i q0 = rt_quant_round16_avx512(_mm512_loadu_ps(src), scale, lo, hi);
    __m512i q1 = rt_quant_round16_avx512(_mm512_loadu_ps(src + 16), scale, lo, hi);
    __m512i qe = _mm512_permutex2var_epi32(q0, idx_even, q1);
    __m512i qo = _mm512_permutex2var_epi32(q0, idx_odd, q1);
    /* Combine signed digits, then add the two nibble biases: (qe+8)+16*(qo+8). */
    __m512i packed = _mm512_add_epi32(_mm512_add_epi32(qe, _mm512_slli_epi32(qo, 4)), _mm512_set1_epi32(136));
    _mm_storeu_si128((__m128i *)(void *)dst, _mm512_cvtusepi32_epi8(packed));
}
#endif

#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
static inline int32_t rt_avx512_hsum_epi32(__m512i v) {
    __m128i lo4 = _mm_add_epi32(_mm512_castsi512_si128(v), _mm512_extracti32x4_epi32(v, 2));
    __m128i hi4 = _mm_add_epi32(_mm512_extracti32x4_epi32(v, 1), _mm512_extracti32x4_epi32(v, 3));
    __m128i s4 = _mm_add_epi32(lo4, hi4);
    s4 = _mm_add_epi32(s4, _mm_srli_si128(s4, 8));
    s4 = _mm_add_epi32(s4, _mm_srli_si128(s4, 4));
    return _mm_cvtsi128_si32(s4);
}
#endif

#if defined(__AVX2__)
static inline float rt_avx2_hsum_ps(__m256 v) {
    __m128 lo = _mm256_castps256_ps128(v);
    __m128 hi = _mm256_extractf128_ps(v, 1);
    __m128 s = _mm_add_ps(lo, hi);
    __m128 shuf = _mm_movehdup_ps(s);
    s = _mm_add_ps(s, shuf);
    shuf = _mm_movehl_ps(shuf, s);
    s = _mm_add_ss(s, shuf);
    return _mm_cvtss_f32(s);
}

static inline int32_t rt_avx2_hsum_epi32(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s = _mm_add_epi32(lo, hi);
    s = _mm_add_epi32(s, _mm_srli_si128(s, 8));
    s = _mm_add_epi32(s, _mm_srli_si128(s, 4));
    return _mm_cvtsi128_si32(s);
}
#endif

/* 13a. QUANT_PACK_W & QUANT_PACK_S */
typedef struct {
    const float *src;
    uint8_t *out_u8;
    float *out_f32;
    RtQuantScheme scheme;
    int64_t n;
    int64_t k;
    int64_t group_size;
    bool pack_weights;
    _Atomic bool non_finite;
} RtQuantPackTask;

static void rt_quant_pack_worker(void *arg, int tid, int nthreads) {
    RtQuantPackTask *t = (RtQuantPackTask *)arg;
    int64_t n0 = (t->n * tid) / nthreads;
    int64_t n1 = (t->n * (tid + 1)) / nthreads;
    int64_t k = t->k;
    int64_t gsz = t->group_size;

    if (t->scheme == RT_QUANT_Q8_0) {
        for (int64_t row = n0; row < n1; ++row) {
            const float *srow = t->src + row * k;
            float sc = 1.0f;
            if (!rt_quant_compute_scale_f32(srow, k, 127.0f, &sc, NULL)) {
                atomic_store_explicit(&t->non_finite, true, memory_order_relaxed);
                return;
            }
            if (!t->pack_weights) {
                t->out_f32[row] = sc;
            } else {
                uint8_t *drow = t->out_u8 + row * k;
                int64_t j = 0;
#if defined(__AVX512F__)
                const __m512 scale = _mm512_set1_ps(sc);
                const __m512 lo = _mm512_set1_ps(-127.0f), hi = _mm512_set1_ps(127.0f);
                for (; j + 16 <= k; j += 16) {
                    __m512i q = rt_quant_round16_avx512(_mm512_loadu_ps(srow + j), scale, lo, hi);
                    _mm_storeu_si128((__m128i *)(void *)(drow + j), _mm512_cvtsepi32_epi8(q));
                }
#endif
                for (; j < k; ++j)
                    drow[j] = (uint8_t)(int8_t)rt_quant_clamp_i32(srow[j], sc, 127);
            }
        }
    } else {
        int64_t ng = k / gsz;
        int64_t half_k = k / 2;
        int64_t half_g = gsz / 2;
        for (int64_t row = n0; row < n1; ++row) {
            const float *srow = t->src + row * k;
            for (int64_t g = 0; g < ng; ++g) {
                const float *sg = srow + g * gsz;
                float sc = 1.0f;
                if (!rt_quant_compute_scale_f32(sg, gsz, 7.0f, &sc, NULL)) {
                    atomic_store_explicit(&t->non_finite, true, memory_order_relaxed);
                    return;
                }
                if (!t->pack_weights) {
                    t->out_f32[row * ng + g] = sc;
                } else {
                    uint8_t *dg = t->out_u8 + row * half_k + g * half_g;
                    int64_t i = 0;
#if defined(__AVX512F__)
                    const __m512 scale = _mm512_set1_ps(sc);
                    for (; i + 16 <= half_g; i += 16)
                        rt_quant_pack_q4_chunk_avx512(sg + 2 * i, dg + i, scale);
#endif
                    for (; i < half_g; ++i) {
                        uint8_t lo = (uint8_t)(rt_quant_clamp_i32(sg[2 * i], sc, 7) + 8);
                        uint8_t hi = (uint8_t)(rt_quant_clamp_i32(sg[2 * i + 1], sc, 7) + 8);
                        dg[i] = (uint8_t)((lo & 0x0Fu) | ((hi & 0x0Fu) << 4));
                    }
                }
            }
        }
    }
}

static bool rt_op_quant_pack(RtState *st, bool pack_weights, const char *scheme_str,
                             const RtSlot *src, int64_t n, int64_t k, int64_t group_size,
                             uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (src && src->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "QUANT_PACK is CPU-only");
    if (!src)
        return rt_op_err(errcode, errbuf, errsz, "BAD_HANDLE", "invalid source handle");
    if (src->dtype != DT_F32)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "QUANT_PACK requires f32 source");
    RtQuantScheme scheme = RT_QUANT_NONE;
    int64_t gsz = 0;
    if (!rt_parse_quant_pack_scheme(scheme_str, group_size, &scheme, &gsz))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "invalid scheme or group_size");
    if (n < 1 || k < 1)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "n and k must be >= 1");
    if (scheme != RT_QUANT_Q8_0 && (k % gsz) != 0)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "k must be divisible by group_size");
    int64_t nk = 0;
    if (__builtin_mul_overflow(n, k, &nk))
        return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "n*k overflow");
    if (src->numel != nk)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "source numel != n*k");

    RtDtype out_dt = pack_weights ? DT_U8 : DT_F32;
    int64_t out_numel = 0;
    if (scheme == RT_QUANT_Q8_0) {
        out_numel = pack_weights ? nk : n;
    } else {
        if (pack_weights) {
            if (__builtin_mul_overflow(n, k / 2, &out_numel))
                return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "packed byte size overflow");
        } else {
            if (__builtin_mul_overflow(n, k / gsz, &out_numel))
                return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "scale count overflow");
        }
    }

    int slot = rt_alloc_slot_ex(st, out_dt, out_numel, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "OOM", "");
    RtSlot *out = &st->slots[slot];

    RtQuantPackTask task;
    task.src = (const float *)src->host_ptr;
    task.out_u8 = pack_weights ? (uint8_t *)out->host_ptr : NULL;
    task.out_f32 = pack_weights ? NULL : (float *)out->host_ptr;
    task.scheme = scheme;
    task.n = n;
    task.k = k;
    task.group_size = gsz;
    task.pack_weights = pack_weights;
    atomic_init(&task.non_finite, false);

    int max_t = (nk >= 32768 && n >= 4) ? (n < RT_POOL_MAX_THREADS ? (int)n : RT_POOL_MAX_THREADS) : 1;
    rt_pool_run(&st->pool, max_t, rt_quant_pack_worker, &task);

    if (atomic_load_explicit(&task.non_finite, memory_order_acquire)) {
        rt_free_slot_idx(st, slot);
        *out_h = 0;
        return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QUANT_PACK source");
    }
    return true;
}

/* 13b. QGEMM (q8_0, q8_vnni, q4_g32/g64/g128) */
#if defined(__AVX512F__)
/* Widens 16 int8 weights at w to f32 lanes for the q8_0 AVX-512 kernels. */
static inline __m512 rt_q8_w16_ps(const int8_t *w) {
    return _mm512_cvtepi32_ps(_mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *)(const void *)w)));
}
#endif

/* Canonical q8_0 dot product of one f32 activation row with one int8 weight row. The AVX-512
 * tier fixes one reduction tree for every q8_0 AVX-512 path (the 4x4 register microkernel,
 * the leftover-row kernel, and leftover columns): a single 16-lane accumulator summed over
 * the 16-wide K blocks in order, rt_avx512_hsum_ps, then the scalar tail in order. Each output
 * is therefore bit-identical regardless of its row or column position, the batch size m, or
 * how columns are split across threads. */
static inline float rt_dot_q8_f32_row(const float *a, const int8_t *w, int64_t k, RtQgemmImpl impl) {
    int64_t j = 0;
    float acc = 0.0f;
#if defined(__AVX512F__)
    if (impl == RT_QGEMM_IMPL_AVX512) {
        __m512 vsum = _mm512_setzero_ps();
        for (; j + 16 <= k; j += 16) {
            vsum = _mm512_fmadd_ps(_mm512_loadu_ps(a + j), rt_q8_w16_ps(w + j), vsum);
        }
        acc = rt_avx512_hsum_ps(vsum);
        for (; j < k; ++j) acc = fmaf(a[j], (float)w[j], acc);
        return acc;
    }
#endif
#if defined(__AVX2__)
    if (impl == RT_QGEMM_IMPL_AVX2) {
        __m256 vsum = _mm256_setzero_ps();
        for (; j + 8 <= k; j += 8) {
            __m128i w8 = _mm_loadl_epi64((const __m128i *)(const void *)(w + j));
            __m256 wf = _mm256_cvtepi32_ps(_mm256_cvtepi8_epi32(w8));
            __m256 af = _mm256_loadu_ps(a + j);
            vsum = _mm256_add_ps(vsum, _mm256_mul_ps(af, wf));
        }
        acc = rt_avx2_hsum_ps(vsum);
        for (; j < k; ++j) acc += a[j] * (float)w[j];
        return acc;
    }
#endif
#if defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    (void)impl;
    return rt_neon_dot_q8_f32_row(a, w, k);
#endif
    (void)impl;
    for (; j < k; ++j) acc += a[j] * (float)w[j];
    return acc;
}

static inline float rt_dot_q4_group_f32(const float *ag, const uint8_t *wg, int64_t gsz, RtQgemmImpl impl) {
    int64_t j = 0;
    float acc = 0.0f;
#if defined(__AVX2__)
    if (impl == RT_QGEMM_IMPL_AVX2) {
        __m256 vsum = _mm256_setzero_ps();
        const __m128i mask0f = _mm_set1_epi8(0x0F);
        const __m256i bias8 = _mm256_set1_epi32(8);
        for (; j + 8 <= gsz; j += 8) {
            uint32_t p4 = 0;
            memcpy(&p4, wg + (j >> 1), 4);
            __m128i b4 = _mm_cvtsi32_si128((int)p4);
            __m128i lo = _mm_and_si128(b4, mask0f);
            __m128i hi = _mm_and_si128(_mm_srli_epi16(b4, 4), mask0f);
            __m128i nibs = _mm_unpacklo_epi8(lo, hi);
            __m256i wi = _mm256_sub_epi32(_mm256_cvtepu8_epi32(nibs), bias8);
            __m256 wf = _mm256_cvtepi32_ps(wi);
            __m256 af = _mm256_loadu_ps(ag + j);
            vsum = _mm256_add_ps(vsum, _mm256_mul_ps(af, wf));
        }
        acc = rt_avx2_hsum_ps(vsum);
        for (; j < gsz; j += 2) {
            uint8_t b = wg[j >> 1];
            acc += ag[j] * (float)((int)(b & 0x0Fu) - 8);
            acc += ag[j + 1] * (float)((int)((b >> 4) & 0x0Fu) - 8);
        }
        return acc;
    }
#endif
#if defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    (void)impl;
    return rt_neon_dot_q4_group_f32(ag, wg, gsz);
#endif
    (void)impl;
    for (; j < gsz; j += 2) {
        uint8_t b = wg[j >> 1];
        float q0 = (float)((int)(b & 0x0Fu) - 8);
        float q1 = (float)((int)((b >> 4) & 0x0Fu) - 8);
        acc += ag[j] * q0;
        acc += ag[j + 1] * q1;
    }
    return acc;
}

/* Keep the f32 fast path, but do not let an unscaled overflow spoil a finite result. */
static inline float rt_scale_q8_dot(float dot, float scale, const float *a, const int8_t *w, int64_t k) {
    float y = dot * scale;
    if (isfinite(y)) return y;
    double wide = 0.0;
    for (int64_t j = 0; j < k; ++j) wide += (double)a[j] * (double)w[j];
    return (float)(wide * (double)scale);
}

static inline double rt_dot_q4_group_f64(const float *a, const uint8_t *w, int64_t gsz) {
    double wide = 0.0;
    for (int64_t j = 0; j < gsz; j += 2) {
        uint8_t b = w[j >> 1];
        wide += (double)a[j] * ((int)(b & 0x0Fu) - 8);
        wide += (double)a[j + 1] * ((int)(b >> 4) - 8);
    }
    return wide;
}

/* Retry an exceptional result from scratch, including cross-group cancellation. */
static inline float rt_q4_finish_f32(float y, const float *a, const uint8_t *w, const float *s,
                                     int64_t ng, int64_t gsz) {
    if (isfinite(y)) return y;
    double acc = 0.0;
    int64_t half_g = gsz / 2;
    for (int64_t g = 0; g < ng; ++g) {
        acc += rt_dot_q4_group_f64(a + g * gsz, w + g * half_g, gsz) * (double)s[g];
    }
    return (float)acc;
}

/* Overflow-safe chunked u8 * i8 - 128 * w_sum integer dot product (bit-identical across tiers). */
static inline int64_t rt_dot_q8_vnni_row(const uint8_t *au, const int8_t *wi, int64_t k, RtQgemmImpl impl) {
    const int64_t CHUNK = 16384;
    int64_t total_dot = 0;
    for (int64_t k0 = 0; k0 < k; k0 += CHUNK) {
        int64_t k1 = k0 + CHUNK;
        if (k1 > k) k1 = k;
        int32_t raw_dot = 0;
        int32_t w_sum = 0;
        int64_t j = k0;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
        if (impl == RT_QGEMM_IMPL_AVX512) {
            __m512i dot_acc = _mm512_setzero_si512();
            __m512i wsum_acc = _mm512_setzero_si512();
            const __m512i ones_u8 = _mm512_set1_epi8(1);
            for (; j + 64 <= k1; j += 64) {
                __m512i va = _mm512_loadu_si512((const void *)(au + j));
                __m512i vw = _mm512_loadu_si512((const void *)(wi + j));
                dot_acc = _mm512_dpbusd_epi32(dot_acc, va, vw);
                wsum_acc = _mm512_dpbusd_epi32(wsum_acc, ones_u8, vw);
            }
            raw_dot = rt_avx512_hsum_epi32(dot_acc);
            w_sum = rt_avx512_hsum_epi32(wsum_acc);
            for (; j < k1; ++j) {
                raw_dot += (int32_t)au[j] * (int32_t)wi[j];
                w_sum += (int32_t)wi[j];
            }
            total_dot += (int64_t)raw_dot - 128LL * (int64_t)w_sum;
            continue;
        }
#endif
#if defined(__AVX2__)
        if (impl == RT_QGEMM_IMPL_AVX2 || impl == RT_QGEMM_IMPL_AVX512) {
            __m256i dot_acc = _mm256_setzero_si256();
            __m256i wsum_acc = _mm256_setzero_si256();
            const __m256i ones16 = _mm256_set1_epi16(1);
            for (; j + 16 <= k1; j += 16) {
                __m128i va8 = _mm_loadu_si128((const __m128i *)(const void *)(au + j));
                __m128i vw8 = _mm_loadu_si128((const __m128i *)(const void *)(wi + j));
                __m256i va16 = _mm256_cvtepu8_epi16(va8);
                __m256i vw16 = _mm256_cvtepi8_epi16(vw8);
                dot_acc = _mm256_add_epi32(dot_acc, _mm256_madd_epi16(va16, vw16));
                wsum_acc = _mm256_add_epi32(wsum_acc, _mm256_madd_epi16(ones16, vw16));
            }
            raw_dot = rt_avx2_hsum_epi32(dot_acc);
            w_sum = rt_avx2_hsum_epi32(wsum_acc);
            for (; j < k1; ++j) {
                raw_dot += (int32_t)au[j] * (int32_t)wi[j];
                w_sum += (int32_t)wi[j];
            }
            total_dot += (int64_t)raw_dot - 128LL * (int64_t)w_sum;
            continue;
        }
#endif
        (void)impl;
        for (; j < k1; ++j) {
            raw_dot += (int32_t)au[j] * (int32_t)wi[j];
            w_sum += (int32_t)wi[j];
        }
        total_dot += (int64_t)raw_dot - 128LL * (int64_t)w_sum;
    }
    return total_dot;
}

typedef struct {
    uint8_t *a_buf;
    size_t a_buf_cap;
    float *a_scales;
    uint8_t *a_zero;
    int64_t *a_sum;
    int32_t *a_corr;
    size_t m_cap;
} RtQgemmScratch;

static void rt_qgemm_scratch_free(RtState *st) {
    if (!st || !st->qgemm_scratch) return;
    RtQgemmScratch *sc = (RtQgemmScratch *)st->qgemm_scratch;
    free(sc->a_buf);
    free(sc->a_scales);
    free(sc->a_zero);
    free(sc->a_sum);
    free(sc->a_corr);
    free(sc);
    st->qgemm_scratch = NULL;
}

static inline size_t rt_qgemm_scratch_bytes(const RtState *st) {
    if (!st || !st->qgemm_scratch) return 0;
    const RtQgemmScratch *sc = (const RtQgemmScratch *)st->qgemm_scratch;
    return sizeof(RtQgemmScratch) + sc->a_buf_cap +
           sc->m_cap * (sizeof(float) + sizeof(uint8_t) + sizeof(int64_t) + sizeof(int32_t));
}

static RtQgemmScratch *rt_qgemm_scratch_ensure(RtState *st, size_t need_bytes, size_t need_m) {
    if (!st) return NULL;
    if (!st->qgemm_scratch) {
        st->qgemm_scratch = calloc(1, sizeof(RtQgemmScratch));
        if (!st->qgemm_scratch) return NULL;
    }
    RtQgemmScratch *sc = (RtQgemmScratch *)st->qgemm_scratch;
    if (sc->a_buf_cap < need_bytes) {
        size_t cap = sc->a_buf_cap ? sc->a_buf_cap : 65536u;
        while (cap < need_bytes) {
            if (cap > (SIZE_MAX >> 1)) { cap = need_bytes; break; }
            cap <<= 1;
        }
        size_t aligned_cap = (cap + 63u) & ~(size_t)63u;
        if (aligned_cap < cap) aligned_cap = cap;
        void *nb = NULL;
        if (posix_memalign(&nb, 64, aligned_cap) != 0 || !nb) return NULL;
        free(sc->a_buf);
        sc->a_buf = (uint8_t *)nb;
        sc->a_buf_cap = aligned_cap;
    }
    if (sc->m_cap < need_m) {
        size_t cap = sc->m_cap ? sc->m_cap : 256u;
        while (cap < need_m) {
            if (cap > (SIZE_MAX >> 1)) { cap = need_m; break; }
            cap <<= 1;
        }
        size_t fs_b = 0, u8_b = 0, i64_b = 0, i32_b = 0;
        if (__builtin_mul_overflow(cap, sizeof(float), &fs_b) ||
            __builtin_mul_overflow(cap, sizeof(uint8_t), &u8_b) ||
            __builtin_mul_overflow(cap, sizeof(int64_t), &i64_b) ||
            __builtin_mul_overflow(cap, sizeof(int32_t), &i32_b)) {
            return NULL;
        }
        float *ns = (float *)malloc(fs_b);
        uint8_t *nz = (uint8_t *)malloc(u8_b);
        int64_t *nsum = (int64_t *)malloc(i64_b);
        int32_t *ncorr = (int32_t *)malloc(i32_b);
        if (!ns || !nz || !nsum || !ncorr) {
            free(ns); free(nz); free(nsum); free(ncorr);
            return NULL;
        }
        free(sc->a_scales);
        free(sc->a_zero);
        free(sc->a_sum);
        free(sc->a_corr);
        sc->a_scales = ns;
        sc->a_zero = nz;
        sc->a_sum = nsum;
        sc->a_corr = ncorr;
        sc->m_cap = cap;
    }
    return sc;
}

typedef struct {
    const float *a;
    const uint8_t *a_u8;
    const int8_t *a_s8;
    int8_t *a_s8_mut;
    const int64_t *a_sum;
    int64_t *a_sum_mut;
    int32_t *a_corr;
    const float *a_scales;
    float *a_scales_mut;
    const uint8_t *a_zero;
    uint8_t *a_zero_mut;
    const uint8_t *qw;
    const float *sw;
    float *out;
    RtQuantScheme mode;
    RtQgemmImpl impl;
    int64_t m;
    int64_t n;
    int64_t k;
    int64_t a_k_stride;
    int64_t group_size;
    const float *a_split;
    _Atomic bool non_finite;
    _Atomic int64_t next_u;
} RtQgemmTask;

#if defined(__AVX512F__)
/* Reuse each converted weight for two leftover rows, keeping the canonical Q8 reduction. */
static inline void rt_qgemm_q8_pair(const RtQgemmTask *t, const int8_t *w0, const int8_t *w1,
                                    const int8_t *w2, const int8_t *w3, int64_t row, int64_t col) {
    int64_t k = t->k;
    const float *a = t->a + row * k, *b = a + k;
    __m512 a0 = _mm512_setzero_ps(), a1 = _mm512_setzero_ps(), a2 = _mm512_setzero_ps(), a3 = _mm512_setzero_ps();
    __m512 b0 = _mm512_setzero_ps(), b1 = _mm512_setzero_ps(), b2 = _mm512_setzero_ps(), b3 = _mm512_setzero_ps();
    int64_t j = 0;
    for (; j + 16 <= k; j += 16) {
        __m512 av = _mm512_loadu_ps(a + j), bv = _mm512_loadu_ps(b + j);
#define RT_Q8_PAIR_STEP(c) do { \
        __m512 wv = rt_q8_w16_ps(w##c + j); \
        a##c = _mm512_fmadd_ps(av, wv, a##c); \
        b##c = _mm512_fmadd_ps(bv, wv, b##c); \
    } while (0)
        RT_Q8_PAIR_STEP(0); RT_Q8_PAIR_STEP(1); RT_Q8_PAIR_STEP(2); RT_Q8_PAIR_STEP(3);
#undef RT_Q8_PAIR_STEP
    }
    float aa0 = rt_avx512_hsum_ps(a0), aa1 = rt_avx512_hsum_ps(a1);
    float aa2 = rt_avx512_hsum_ps(a2), aa3 = rt_avx512_hsum_ps(a3);
    float bb0 = rt_avx512_hsum_ps(b0), bb1 = rt_avx512_hsum_ps(b1);
    float bb2 = rt_avx512_hsum_ps(b2), bb3 = rt_avx512_hsum_ps(b3);
    for (; j < k; ++j) {
        float av = a[j], bv = b[j];
#define RT_Q8_PAIR_TAIL(c) do { \
        float wv = (float)w##c[j]; \
        aa##c = fmaf(av, wv, aa##c); \
        bb##c = fmaf(bv, wv, bb##c); \
    } while (0)
        RT_Q8_PAIR_TAIL(0); RT_Q8_PAIR_TAIL(1); RT_Q8_PAIR_TAIL(2); RT_Q8_PAIR_TAIL(3);
#undef RT_Q8_PAIR_TAIL
    }
    float *oa = t->out + row * t->n + col, *ob = oa + t->n;
#define RT_Q8_PAIR_STORE(c) do { \
    oa[c] = rt_scale_q8_dot(aa##c, t->sw[col + c], a, w##c, k); \
    ob[c] = rt_scale_q8_dot(bb##c, t->sw[col + c], b, w##c, k); \
} while (0)
    RT_Q8_PAIR_STORE(0); RT_Q8_PAIR_STORE(1); RT_Q8_PAIR_STORE(2); RT_Q8_PAIR_STORE(3);
#undef RT_Q8_PAIR_STORE
}

/* q8_0 MR=6 x NR=4 AVX-512 tile: amortises each int8 weight load across 6 f32
 * activation rows instead of the MR=4 tile's 4 (1.5x less weight bandwidth for
 * prefill M=128: weight re-reads drop from 32x to ~22x per column).  Uses 24
 * accum + 6 act + 1 weight = 31 zmm registers; every output preserves the exact
 * canonical ascending-k FMA tree of rt_dot_q8_f32_row. */
static inline void rt_qgemm_q8_6x4_avx512(const RtQgemmTask *t,
                                          const int8_t *w0, const int8_t *w1,
                                          const int8_t *w2, const int8_t *w3,
                                          int64_t mi, int64_t ni) {
    int64_t k = t->k, n = t->n;
    float sw0 = t->sw[ni], sw1 = t->sw[ni+1], sw2 = t->sw[ni+2], sw3 = t->sw[ni+3];
    const float *ar0 = t->a + (mi+0)*k, *ar1 = t->a + (mi+1)*k;
    const float *ar2 = t->a + (mi+2)*k, *ar3 = t->a + (mi+3)*k;
    const float *ar4 = t->a + (mi+4)*k, *ar5 = t->a + (mi+5)*k;
    __m512 c00=_mm512_setzero_ps(),c01=_mm512_setzero_ps(),c02=_mm512_setzero_ps(),c03=_mm512_setzero_ps();
    __m512 c10=_mm512_setzero_ps(),c11=_mm512_setzero_ps(),c12=_mm512_setzero_ps(),c13=_mm512_setzero_ps();
    __m512 c20=_mm512_setzero_ps(),c21=_mm512_setzero_ps(),c22=_mm512_setzero_ps(),c23=_mm512_setzero_ps();
    __m512 c30=_mm512_setzero_ps(),c31=_mm512_setzero_ps(),c32=_mm512_setzero_ps(),c33=_mm512_setzero_ps();
    __m512 c40=_mm512_setzero_ps(),c41=_mm512_setzero_ps(),c42=_mm512_setzero_ps(),c43=_mm512_setzero_ps();
    __m512 c50=_mm512_setzero_ps(),c51=_mm512_setzero_ps(),c52=_mm512_setzero_ps(),c53=_mm512_setzero_ps();
    int64_t j = 0;
    for (; j + 16 <= k; j += 16) {
        __m512 va0=_mm512_loadu_ps(ar0+j), va1=_mm512_loadu_ps(ar1+j);
        __m512 va2=_mm512_loadu_ps(ar2+j), va3=_mm512_loadu_ps(ar3+j);
        __m512 va4=_mm512_loadu_ps(ar4+j), va5=_mm512_loadu_ps(ar5+j);
        __m512 vw0 = rt_q8_w16_ps(w0+j);
        c00=_mm512_fmadd_ps(va0,vw0,c00); c10=_mm512_fmadd_ps(va1,vw0,c10);
        c20=_mm512_fmadd_ps(va2,vw0,c20); c30=_mm512_fmadd_ps(va3,vw0,c30);
        c40=_mm512_fmadd_ps(va4,vw0,c40); c50=_mm512_fmadd_ps(va5,vw0,c50);
        __m512 vw1 = rt_q8_w16_ps(w1+j);
        c01=_mm512_fmadd_ps(va0,vw1,c01); c11=_mm512_fmadd_ps(va1,vw1,c11);
        c21=_mm512_fmadd_ps(va2,vw1,c21); c31=_mm512_fmadd_ps(va3,vw1,c31);
        c41=_mm512_fmadd_ps(va4,vw1,c41); c51=_mm512_fmadd_ps(va5,vw1,c51);
        __m512 vw2 = rt_q8_w16_ps(w2+j);
        c02=_mm512_fmadd_ps(va0,vw2,c02); c12=_mm512_fmadd_ps(va1,vw2,c12);
        c22=_mm512_fmadd_ps(va2,vw2,c22); c32=_mm512_fmadd_ps(va3,vw2,c32);
        c42=_mm512_fmadd_ps(va4,vw2,c42); c52=_mm512_fmadd_ps(va5,vw2,c52);
        __m512 vw3 = rt_q8_w16_ps(w3+j);
        c03=_mm512_fmadd_ps(va0,vw3,c03); c13=_mm512_fmadd_ps(va1,vw3,c13);
        c23=_mm512_fmadd_ps(va2,vw3,c23); c33=_mm512_fmadd_ps(va3,vw3,c33);
        c43=_mm512_fmadd_ps(va4,vw3,c43); c53=_mm512_fmadd_ps(va5,vw3,c53);
    }
    float r0[4],r1[4],r2[4],r3[4],r4[4],r5[4];
    rt_avx512_hsum4_store_ps(c00,c01,c02,c03,r0);
    rt_avx512_hsum4_store_ps(c10,c11,c12,c13,r1);
    rt_avx512_hsum4_store_ps(c20,c21,c22,c23,r2);
    rt_avx512_hsum4_store_ps(c30,c31,c32,c33,r3);
    rt_avx512_hsum4_store_ps(c40,c41,c42,c43,r4);
    rt_avx512_hsum4_store_ps(c50,c51,c52,c53,r5);
    for (; j < k; ++j) {
        float fw0=(float)w0[j],fw1=(float)w1[j],fw2=(float)w2[j],fw3=(float)w3[j];
        float a0=ar0[j],a1=ar1[j],a2=ar2[j],a3=ar3[j],a4=ar4[j],a5=ar5[j];
        r0[0]=fmaf(a0,fw0,r0[0]); r0[1]=fmaf(a0,fw1,r0[1]); r0[2]=fmaf(a0,fw2,r0[2]); r0[3]=fmaf(a0,fw3,r0[3]);
        r1[0]=fmaf(a1,fw0,r1[0]); r1[1]=fmaf(a1,fw1,r1[1]); r1[2]=fmaf(a1,fw2,r1[2]); r1[3]=fmaf(a1,fw3,r1[3]);
        r2[0]=fmaf(a2,fw0,r2[0]); r2[1]=fmaf(a2,fw1,r2[1]); r2[2]=fmaf(a2,fw2,r2[2]); r2[3]=fmaf(a2,fw3,r2[3]);
        r3[0]=fmaf(a3,fw0,r3[0]); r3[1]=fmaf(a3,fw1,r3[1]); r3[2]=fmaf(a3,fw2,r3[2]); r3[3]=fmaf(a3,fw3,r3[3]);
        r4[0]=fmaf(a4,fw0,r4[0]); r4[1]=fmaf(a4,fw1,r4[1]); r4[2]=fmaf(a4,fw2,r4[2]); r4[3]=fmaf(a4,fw3,r4[3]);
        r5[0]=fmaf(a5,fw0,r5[0]); r5[1]=fmaf(a5,fw1,r5[1]); r5[2]=fmaf(a5,fw2,r5[2]); r5[3]=fmaf(a5,fw3,r5[3]);
    }
    const float *ars[6] = {ar0,ar1,ar2,ar3,ar4,ar5};
    float *rs[6] = {r0,r1,r2,r3,r4,r5};
    const int8_t *ws[4] = {w0,w1,w2,w3};
    float sws[4] = {sw0,sw1,sw2,sw3};
    for (int r = 0; r < 6; ++r) {
        float *o = t->out + (mi+r)*n + ni;
        for (int c = 0; c < 4; ++c)
            o[c] = rt_scale_q8_dot(rs[r][c], sws[c], ars[r], ws[c], k);
    }
}

/* Reduces eight 16-lane int32 vectors to their eight lane totals (result lane c = sum of v_c) with an
 * unpack/shuffle transpose tree: about 24 ops instead of eight separate horizontal sums. Integer
 * addition is associative, so the totals are exactly the per-vector sums. AVX-512F only (no DQ). */
static inline __m256i rt_avx512_reduce8_epi32(__m512i v0, __m512i v1, __m512i v2, __m512i v3,
                                              __m512i v4, __m512i v5, __m512i v6, __m512i v7) {
    __m512i t01 = _mm512_add_epi32(_mm512_unpacklo_epi32(v0, v1), _mm512_unpackhi_epi32(v0, v1));
    __m512i t23 = _mm512_add_epi32(_mm512_unpacklo_epi32(v2, v3), _mm512_unpackhi_epi32(v2, v3));
    __m512i t45 = _mm512_add_epi32(_mm512_unpacklo_epi32(v4, v5), _mm512_unpackhi_epi32(v4, v5));
    __m512i t67 = _mm512_add_epi32(_mm512_unpacklo_epi32(v6, v7), _mm512_unpackhi_epi32(v6, v7));
    /* Each 128-bit lane L now holds [s0_L, s1_L, s2_L, s3_L] (a) and [s4_L .. s7_L] (b). */
    __m512i a = _mm512_add_epi32(_mm512_unpacklo_epi64(t01, t23), _mm512_unpackhi_epi64(t01, t23));
    __m512i b = _mm512_add_epi32(_mm512_unpacklo_epi64(t45, t67), _mm512_unpackhi_epi64(t45, t67));
    __m512i z = _mm512_add_epi32(_mm512_shuffle_i32x4(a, b, _MM_SHUFFLE(2, 0, 2, 0)),
                                 _mm512_shuffle_i32x4(a, b, _MM_SHUFFLE(3, 1, 3, 1)));
    __m512i s = _mm512_add_epi32(_mm512_shuffle_i32x4(z, z, _MM_SHUFFLE(0, 0, 2, 0)),
                                 _mm512_shuffle_i32x4(z, z, _MM_SHUFFLE(0, 0, 3, 1)));
    return _mm512_castsi512_si256(s);
}

/* q8_0 M == 1 matvec over columns [n0, n1): eight int8 rows per pass share each activation load
 * (with hoisted row pointers, 2x K-unroll on the single canonical accumulator, and 4-way SIMD
 * horizontal sum), plus a 4-col tail. Every output preserves the exact rt_dot_q8_f32_row tree. */
static void rt_qgemm_q8_m1_avx512(const float *a, const int8_t *wi, const float *sw, float *crow,
                                  int64_t k, int64_t n0, int64_t n1, RtQgemmImpl impl) {
    int64_t kv = k & ~(int64_t)15;
    int64_t ni = n0;
    for (; ni + 8 <= n1; ni += 8) {
        const int8_t *w0 = wi + ni * k;
        const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
        const int8_t *w4 = w3 + k, *w5 = w4 + k, *w6 = w5 + k, *w7 = w6 + k;
        __m512 c0 = _mm512_setzero_ps(), c1 = _mm512_setzero_ps(), c2 = _mm512_setzero_ps(), c3 = _mm512_setzero_ps();
        __m512 c4 = _mm512_setzero_ps(), c5 = _mm512_setzero_ps(), c6 = _mm512_setzero_ps(), c7 = _mm512_setzero_ps();
        int64_t j = 0;
        for (; j + 32 <= kv; j += 32) {
            if ((j & 63) == 0 && j + 384 < kv) {
                _mm_prefetch((const char *)(w0 + j + 384), _MM_HINT_T0); _mm_prefetch((const char *)(w1 + j + 384), _MM_HINT_T0);
                _mm_prefetch((const char *)(w2 + j + 384), _MM_HINT_T0); _mm_prefetch((const char *)(w3 + j + 384), _MM_HINT_T0);
                _mm_prefetch((const char *)(w4 + j + 384), _MM_HINT_T0); _mm_prefetch((const char *)(w5 + j + 384), _MM_HINT_T0);
                _mm_prefetch((const char *)(w6 + j + 384), _MM_HINT_T0); _mm_prefetch((const char *)(w7 + j + 384), _MM_HINT_T0);
            }
            __m512 va0 = _mm512_loadu_ps(a + j), va1 = _mm512_loadu_ps(a + j + 16);
            c0 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w0 + j), c0); c1 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w1 + j), c1);
            c2 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w2 + j), c2); c3 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w3 + j), c3);
            c4 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w4 + j), c4); c5 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w5 + j), c5);
            c6 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w6 + j), c6); c7 = _mm512_fmadd_ps(va0, rt_q8_w16_ps(w7 + j), c7);
            c0 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w0 + j + 16), c0); c1 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w1 + j + 16), c1);
            c2 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w2 + j + 16), c2); c3 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w3 + j + 16), c3);
            c4 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w4 + j + 16), c4); c5 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w5 + j + 16), c5);
            c6 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w6 + j + 16), c6); c7 = _mm512_fmadd_ps(va1, rt_q8_w16_ps(w7 + j + 16), c7);
        }
        for (; j < kv; j += 16) {
            __m512 va = _mm512_loadu_ps(a + j);
            c0 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w0 + j), c0); c1 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w1 + j), c1);
            c2 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w2 + j), c2); c3 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w3 + j), c3);
            c4 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w4 + j), c4); c5 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w5 + j), c5);
            c6 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w6 + j), c6); c7 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w7 + j), c7);
        }
        float r[8];
        rt_avx512_hsum4_store_ps(c0, c1, c2, c3, r);
        rt_avx512_hsum4_store_ps(c4, c5, c6, c7, r + 4);
        const int8_t *ws[8] = {w0, w1, w2, w3, w4, w5, w6, w7};
        for (int64_t c = 0; c < 8; ++c) {
            float acc = r[c];
            for (int64_t t = kv; t < k; ++t) acc = fmaf(a[t], (float)ws[c][t], acc);
            crow[ni + c] = rt_scale_q8_dot(acc, sw[ni + c], a, ws[c], k);
        }
    }
    if (ni + 4 <= n1) {
        const int8_t *w0 = wi + ni * k;
        const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
        __m512 c0 = _mm512_setzero_ps(), c1 = _mm512_setzero_ps();
        __m512 c2 = _mm512_setzero_ps(), c3 = _mm512_setzero_ps();
        for (int64_t j = 0; j < kv; j += 16) {
            __m512 va = _mm512_loadu_ps(a + j);
            c0 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w0 + j), c0); c1 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w1 + j), c1);
            c2 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w2 + j), c2); c3 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w3 + j), c3);
        }
        float r[4];
        rt_avx512_hsum4_store_ps(c0, c1, c2, c3, r);
        const int8_t *ws[4] = {w0, w1, w2, w3};
        for (int64_t c = 0; c < 4; ++c) {
            float acc = r[c];
            for (int64_t t = kv; t < k; ++t) acc = fmaf(a[t], (float)ws[c][t], acc);
            crow[ni + c] = rt_scale_q8_dot(acc, sw[ni + c], a, ws[c], k);
        }
        ni += 4;
    }
    for (; ni < n1; ++ni) {
        const int8_t *wr = wi + ni * k;
        crow[ni] = rt_scale_q8_dot(rt_dot_q8_f32_row(a, wr, k, impl), sw[ni], a, wr, k);
    }
}

#endif

#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
/* Single-column VNNI dot using pre-quantized signed activations as8 and precomputed asum:
 * dpbusd(w ^ 0x80, as8) - 128 * asum, chunked by 16384 for overflow safety (bit-exact vs scalar). */
static inline int64_t rt_dot_q8_vnni_s8_avx512(const int8_t *as8, int64_t asum,
                                               const int8_t *wi, int64_t k) {
    const int64_t CHUNK = 16384;
    const __m512i flip = _mm512_set1_epi8((char)0x80);
    int64_t tot = 0;
    for (int64_t k0 = 0; k0 < k; k0 += CHUNK) {
        int64_t k1 = (k - k0 < CHUNK) ? k : (k0 + CHUNK);
        __m512i acc = _mm512_setzero_si512();
        int64_t j = k0;
        for (; j + 64 <= k1; j += 64) {
            __m512i va = _mm512_loadu_si512((const void *)(as8 + j));
            __m512i vw = _mm512_xor_si512(_mm512_loadu_si512((const void *)(wi + j)), flip);
            acc = _mm512_dpbusd_epi32(acc, vw, va);
        }
        if (j < k1) {
            __mmask64 mk = ((__mmask64)1 << (k1 - j)) - 1;
            __m512i va = _mm512_maskz_loadu_epi8(mk, as8 + j);
            __m512i vw = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, wi + j), flip);
            acc = _mm512_dpbusd_epi32(acc, vw, va);
        }
        tot += (int64_t)rt_avx512_hsum_epi32(acc);
    }
    return tot - 128LL * asum;
}

/* 8-column K-chunk VNNI dot helper shared by rt_qgemm_vnni_m1_avx512 (bit-exact vs scalar). */
static inline __m256i rt_vnni_m1_8_chunk(const int8_t *as8, const int8_t *w0, int64_t k,
                                         int64_t k0, int64_t k1, bool do_pf) {
    const __m512i flip = _mm512_set1_epi8((char)0x80);
    const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
    const int8_t *w4 = w3 + k, *w5 = w4 + k, *w6 = w5 + k, *w7 = w6 + k;
    __m512i c0 = _mm512_setzero_si512(), c1 = c0, c2 = c0, c3 = c0, c4 = c0, c5 = c0, c6 = c0, c7 = c0;
    int64_t j = k0;
    for (; j + 64 <= k1; j += 64) {
        if (do_pf && (j & 127) == 0 && j + 448 <= k1) {
            int64_t pf = j + 384;
            _mm_prefetch((const char *)(w0 + pf), _MM_HINT_T0); _mm_prefetch((const char *)(w1 + pf), _MM_HINT_T0);
            _mm_prefetch((const char *)(w2 + pf), _MM_HINT_T0); _mm_prefetch((const char *)(w3 + pf), _MM_HINT_T0);
            _mm_prefetch((const char *)(w4 + pf), _MM_HINT_T0); _mm_prefetch((const char *)(w5 + pf), _MM_HINT_T0);
            _mm_prefetch((const char *)(w6 + pf), _MM_HINT_T0); _mm_prefetch((const char *)(w7 + pf), _MM_HINT_T0);
        }
        __m512i va = _mm512_loadu_si512((const void *)(as8 + j));
        c0 = _mm512_dpbusd_epi32(c0, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip), va);
        c1 = _mm512_dpbusd_epi32(c1, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip), va);
        c2 = _mm512_dpbusd_epi32(c2, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip), va);
        c3 = _mm512_dpbusd_epi32(c3, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip), va);
        c4 = _mm512_dpbusd_epi32(c4, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w4 + j)), flip), va);
        c5 = _mm512_dpbusd_epi32(c5, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w5 + j)), flip), va);
        c6 = _mm512_dpbusd_epi32(c6, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w6 + j)), flip), va);
        c7 = _mm512_dpbusd_epi32(c7, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w7 + j)), flip), va);
    }
    if (j < k1) {
        __mmask64 mk = ((__mmask64)1 << (k1 - j)) - 1;
        __m512i va = _mm512_maskz_loadu_epi8(mk, as8 + j);
        c0 = _mm512_dpbusd_epi32(c0, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip), va);
        c1 = _mm512_dpbusd_epi32(c1, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip), va);
        c2 = _mm512_dpbusd_epi32(c2, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip), va);
        c3 = _mm512_dpbusd_epi32(c3, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip), va);
        c4 = _mm512_dpbusd_epi32(c4, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w4 + j), flip), va);
        c5 = _mm512_dpbusd_epi32(c5, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w5 + j), flip), va);
        c6 = _mm512_dpbusd_epi32(c6, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w6 + j), flip), va);
        c7 = _mm512_dpbusd_epi32(c7, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w7 + j), flip), va);
    }
    return rt_avx512_reduce8_epi32(c0, c1, c2, c3, c4, c5, c6, c7);
}

static void rt_qgemm_vnni_m1_avx512(const int8_t *as8, int64_t asum, const int8_t *wi,
                                    const float *sw, float *crow,
                                    int64_t k, int64_t n0, int64_t n1, double as) {
    const int64_t CHUNK = 16384;
    const __m512i flip = _mm512_set1_epi8((char)0x80);
    int64_t ni = n0;
    if (k <= CHUNK) {
        const __m128i vcorr = _mm_set1_epi32((int32_t)(128LL * asum));
        const __m256d vas = _mm256_set1_pd(as);
        const bool do_pf = (k >= 2048 && (n1 - n0) * k >= (INT64_C(1) << 22));
        for (; ni + 8 <= n1; ni += 8) {
            __m256i sums = rt_vnni_m1_8_chunk(as8, wi + ni * k, k, 0, k, do_pf);
            __m128i s0 = _mm_sub_epi32(_mm256_castsi256_si128(sums), vcorr);
            __m128i s1 = _mm_sub_epi32(_mm256_extracti128_si256(sums, 1), vcorr);
            __m256d p0 = _mm256_mul_pd(_mm256_cvtepi32_pd(s0), vas);
            __m256d p1 = _mm256_mul_pd(_mm256_cvtepi32_pd(s1), vas);
            _mm_storeu_ps(crow + ni + 0, _mm256_cvtpd_ps(_mm256_mul_pd(p0, _mm256_cvtps_pd(_mm_loadu_ps(sw + ni + 0)))));
            _mm_storeu_ps(crow + ni + 4, _mm256_cvtpd_ps(_mm256_mul_pd(p1, _mm256_cvtps_pd(_mm_loadu_ps(sw + ni + 4)))));
        }
        if (ni + 4 <= n1) {
            const int8_t *w0 = wi + ni * k, *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
            __m512i c0 = _mm512_setzero_si512(), c1 = c0, c2 = c0, c3 = c0, vz = c0;
            int64_t j = 0;
            for (; j + 64 <= k; j += 64) {
                __m512i va = _mm512_loadu_si512((const void *)(as8 + j));
                c0 = _mm512_dpbusd_epi32(c0, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip), va);
                c1 = _mm512_dpbusd_epi32(c1, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip), va);
                c2 = _mm512_dpbusd_epi32(c2, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip), va);
                c3 = _mm512_dpbusd_epi32(c3, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip), va);
            }
            if (j < k) {
                __mmask64 mk = ((__mmask64)1 << (k - j)) - 1;
                __m512i va = _mm512_maskz_loadu_epi8(mk, as8 + j);
                c0 = _mm512_dpbusd_epi32(c0, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip), va);
                c1 = _mm512_dpbusd_epi32(c1, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip), va);
                c2 = _mm512_dpbusd_epi32(c2, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip), va);
                c3 = _mm512_dpbusd_epi32(c3, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip), va);
            }
            __m128i s0 = _mm_sub_epi32(_mm256_castsi256_si128(rt_avx512_reduce8_epi32(c0, c1, c2, c3, vz, vz, vz, vz)), vcorr);
            __m256d p0 = _mm256_mul_pd(_mm256_cvtepi32_pd(s0), vas);
            _mm_storeu_ps(crow + ni, _mm256_cvtpd_ps(_mm256_mul_pd(p0, _mm256_cvtps_pd(_mm_loadu_ps(sw + ni)))));
            ni += 4;
        }
        for (; ni < n1; ++ni)
            crow[ni] = (float)((double)rt_dot_q8_vnni_s8_avx512(as8, asum, wi + ni * k, k) * as * (double)sw[ni]);
        return;
    }
    for (; ni + 8 <= n1; ni += 8) {
        int64_t tot[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        for (int64_t k0 = 0; k0 < k; k0 += CHUNK) {
            int64_t k1 = (k - k0 < CHUNK) ? k : (k0 + CHUNK);
            int32_t r[8];
            _mm256_storeu_si256((__m256i *)(void *)r, rt_vnni_m1_8_chunk(as8, wi + ni * k, k, k0, k1, false));
            for (int c = 0; c < 8; ++c) tot[c] += (int64_t)r[c];
        }
        for (int c = 0; c < 8; ++c)
            crow[ni + c] = (float)((double)(tot[c] - 128LL * asum) * as * (double)sw[ni + c]);
    }
    for (; ni < n1; ++ni) {
        int64_t total_dot = rt_dot_q8_vnni_s8_avx512(as8, asum, wi + ni * k, k);
        crow[ni] = (float)((double)total_dot * as * (double)sw[ni]);
    }
}
#endif

#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
/* Fully register-resident 2x4, 3x4, and 4x4 VNNI tiles using scalar ZMM accumulators (zero stack
 * arrays at -O2!), pre-quantized signed activations a_s8, and precomputed a_sum bias corrections.
 * K <= 16384 bounds every raw dot by 16384*255*127; a single masked tail handles K % 64 != 0. */
static inline void rt_qgemm_vnni_store2rows(const RtQgemmTask *t, int64_t row, int64_t col,
                                            __m512i d00, __m512i d01, __m512i d02, __m512i d03,
                                            __m512i d10, __m512i d11, __m512i d12, __m512i d13,
                                            int32_t corr0, int32_t corr1, __m256d sw, bool write_second) {
    const int64_t n = t->n;
    __m256i sums = rt_avx512_reduce8_epi32(d00, d01, d02, d03, d10, d11, d12, d13);
    __m128i s0 = _mm_sub_epi32(_mm256_castsi256_si128(sums), _mm_set1_epi32(corr0));
    __m256d p0 = _mm256_mul_pd(_mm256_cvtepi32_pd(s0), _mm256_set1_pd((double)t->a_scales[row]));
    _mm_storeu_ps(t->out + row * n + col, _mm256_cvtpd_ps(_mm256_mul_pd(p0, sw)));
    if (write_second) {
        __m128i s1 = _mm_sub_epi32(_mm256_extracti128_si256(sums, 1), _mm_set1_epi32(corr1));
        __m256d p1 = _mm256_mul_pd(_mm256_cvtepi32_pd(s1), _mm256_set1_pd((double)t->a_scales[row + 1]));
        _mm_storeu_ps(t->out + (row + 1) * n + col, _mm256_cvtpd_ps(_mm256_mul_pd(p1, sw)));
    }
}

static inline void rt_qgemm_vnni_tile4(const RtQgemmTask *t, int64_t row, int64_t col,
                                       const int32_t *correction) {
    const int64_t k = t->k;
    const int64_t ks = t->a_k_stride;
    const int8_t *w0 = (const int8_t *)t->qw + col * k;
    const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
    const int8_t *a0 = t->a_s8 + row * ks;
    const int8_t *a1 = a0 + ks, *a2 = a1 + ks, *a3 = a2 + ks;
    const __m512i flip = _mm512_set1_epi8((char)0x80);
    __m512i c00 = _mm512_setzero_si512(), c01 = _mm512_setzero_si512(), c02 = _mm512_setzero_si512(), c03 = _mm512_setzero_si512();
    __m512i c10 = _mm512_setzero_si512(), c11 = _mm512_setzero_si512(), c12 = _mm512_setzero_si512(), c13 = _mm512_setzero_si512();
    __m512i c20 = _mm512_setzero_si512(), c21 = _mm512_setzero_si512(), c22 = _mm512_setzero_si512(), c23 = _mm512_setzero_si512();
    __m512i c30 = _mm512_setzero_si512(), c31 = _mm512_setzero_si512(), c32 = _mm512_setzero_si512(), c33 = _mm512_setzero_si512();
    int64_t j = 0;
    for (; j + 64 <= k; j += 64) {
        __m512i va0 = _mm512_loadu_si512((const void *)(a0 + j));
        __m512i va1 = _mm512_loadu_si512((const void *)(a1 + j));
        __m512i va2 = _mm512_loadu_si512((const void *)(a2 + j));
        __m512i va3 = _mm512_loadu_si512((const void *)(a3 + j));
        __m512i vw0 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip);
        c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1);
        c20 = _mm512_dpbusd_epi32(c20, vw0, va2); c30 = _mm512_dpbusd_epi32(c30, vw0, va3);
        __m512i vw1 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip);
        c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1);
        c21 = _mm512_dpbusd_epi32(c21, vw1, va2); c31 = _mm512_dpbusd_epi32(c31, vw1, va3);
        __m512i vw2 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip);
        c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1);
        c22 = _mm512_dpbusd_epi32(c22, vw2, va2); c32 = _mm512_dpbusd_epi32(c32, vw2, va3);
        __m512i vw3 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip);
        c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1);
        c23 = _mm512_dpbusd_epi32(c23, vw3, va2); c33 = _mm512_dpbusd_epi32(c33, vw3, va3);
    }
    if (j < k) {
        __mmask64 mk = ((__mmask64)1 << (k - j)) - 1;
        __m512i va0 = _mm512_maskz_loadu_epi8(mk, a0 + j);
        __m512i va1 = _mm512_maskz_loadu_epi8(mk, a1 + j);
        __m512i va2 = _mm512_maskz_loadu_epi8(mk, a2 + j);
        __m512i va3 = _mm512_maskz_loadu_epi8(mk, a3 + j);
        __m512i vw0 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip);
        c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1);
        c20 = _mm512_dpbusd_epi32(c20, vw0, va2); c30 = _mm512_dpbusd_epi32(c30, vw0, va3);
        __m512i vw1 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip);
        c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1);
        c21 = _mm512_dpbusd_epi32(c21, vw1, va2); c31 = _mm512_dpbusd_epi32(c31, vw1, va3);
        __m512i vw2 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip);
        c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1);
        c22 = _mm512_dpbusd_epi32(c22, vw2, va2); c32 = _mm512_dpbusd_epi32(c32, vw2, va3);
        __m512i vw3 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip);
        c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1);
        c23 = _mm512_dpbusd_epi32(c23, vw3, va2); c33 = _mm512_dpbusd_epi32(c33, vw3, va3);
    }
    const __m256d sw = _mm256_cvtps_pd(_mm_loadu_ps(t->sw + col));
    rt_qgemm_vnni_store2rows(t, row + 0, col, c00, c01, c02, c03, c10, c11, c12, c13,
                             correction[0], correction[1], sw, true);
    rt_qgemm_vnni_store2rows(t, row + 2, col, c20, c21, c22, c23, c30, c31, c32, c33,
                             correction[2], correction[3], sw, true);
}

static inline void rt_qgemm_vnni_tile3(const RtQgemmTask *t, int64_t row, int64_t col,
                                       const int32_t *correction) {
    const int64_t k = t->k;
    const int64_t ks = t->a_k_stride;
    const int8_t *w0 = (const int8_t *)t->qw + col * k;
    const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
    const int8_t *a0 = t->a_s8 + row * ks;
    const int8_t *a1 = a0 + ks, *a2 = a1 + ks;
    const __m512i flip = _mm512_set1_epi8((char)0x80);
    __m512i c00 = _mm512_setzero_si512(), c01 = _mm512_setzero_si512(), c02 = _mm512_setzero_si512(), c03 = _mm512_setzero_si512();
    __m512i c10 = _mm512_setzero_si512(), c11 = _mm512_setzero_si512(), c12 = _mm512_setzero_si512(), c13 = _mm512_setzero_si512();
    __m512i c20 = _mm512_setzero_si512(), c21 = _mm512_setzero_si512(), c22 = _mm512_setzero_si512(), c23 = _mm512_setzero_si512();
    int64_t j = 0;
    for (; j + 64 <= k; j += 64) {
        __m512i va0 = _mm512_loadu_si512((const void *)(a0 + j));
        __m512i va1 = _mm512_loadu_si512((const void *)(a1 + j));
        __m512i va2 = _mm512_loadu_si512((const void *)(a2 + j));
        __m512i vw0 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip);
        c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1); c20 = _mm512_dpbusd_epi32(c20, vw0, va2);
        __m512i vw1 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip);
        c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1); c21 = _mm512_dpbusd_epi32(c21, vw1, va2);
        __m512i vw2 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip);
        c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1); c22 = _mm512_dpbusd_epi32(c22, vw2, va2);
        __m512i vw3 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip);
        c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1); c23 = _mm512_dpbusd_epi32(c23, vw3, va2);
    }
    if (j < k) {
        __mmask64 mk = ((__mmask64)1 << (k - j)) - 1;
        __m512i va0 = _mm512_maskz_loadu_epi8(mk, a0 + j);
        __m512i va1 = _mm512_maskz_loadu_epi8(mk, a1 + j);
        __m512i va2 = _mm512_maskz_loadu_epi8(mk, a2 + j);
        __m512i vw0 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip);
        c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1); c20 = _mm512_dpbusd_epi32(c20, vw0, va2);
        __m512i vw1 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip);
        c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1); c21 = _mm512_dpbusd_epi32(c21, vw1, va2);
        __m512i vw2 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip);
        c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1); c22 = _mm512_dpbusd_epi32(c22, vw2, va2);
        __m512i vw3 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip);
        c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1); c23 = _mm512_dpbusd_epi32(c23, vw3, va2);
    }
    const __m256d sw = _mm256_cvtps_pd(_mm_loadu_ps(t->sw + col));
    rt_qgemm_vnni_store2rows(t, row + 0, col, c00, c01, c02, c03, c10, c11, c12, c13,
                             correction[0], correction[1], sw, true);
    rt_qgemm_vnni_store2rows(t, row + 2, col, c20, c21, c22, c23, c20, c21, c22, c23,
                             correction[2], correction[2], sw, false);
}

static inline void rt_qgemm_vnni_tile2(const RtQgemmTask *t, int64_t row, int64_t col,
                                       const int32_t *correction) {
    const int64_t k = t->k;
    const int64_t ks = t->a_k_stride;
    const int8_t *w0 = (const int8_t *)t->qw + col * k;
    const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
    const int8_t *a0 = t->a_s8 + row * ks;
    const int8_t *a1 = a0 + ks;
    const __m512i flip = _mm512_set1_epi8((char)0x80);
    __m512i c00 = _mm512_setzero_si512(), c01 = _mm512_setzero_si512(), c02 = _mm512_setzero_si512(), c03 = _mm512_setzero_si512();
    __m512i c10 = _mm512_setzero_si512(), c11 = _mm512_setzero_si512(), c12 = _mm512_setzero_si512(), c13 = _mm512_setzero_si512();
    int64_t j = 0;
    for (; j + 64 <= k; j += 64) {
        __m512i va0 = _mm512_loadu_si512((const void *)(a0 + j));
        __m512i va1 = _mm512_loadu_si512((const void *)(a1 + j));
        __m512i vw0 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip);
        c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1);
        __m512i vw1 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip);
        c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1);
        __m512i vw2 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip);
        c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1);
        __m512i vw3 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip);
        c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1);
    }
    if (j < k) {
        __mmask64 mk = ((__mmask64)1 << (k - j)) - 1;
        __m512i va0 = _mm512_maskz_loadu_epi8(mk, a0 + j);
        __m512i va1 = _mm512_maskz_loadu_epi8(mk, a1 + j);
        __m512i vw0 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip);
        c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1);
        __m512i vw1 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip);
        c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1);
        __m512i vw2 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip);
        c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1);
        __m512i vw3 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip);
        c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1);
    }
    const __m256d sw = _mm256_cvtps_pd(_mm_loadu_ps(t->sw + col));
    rt_qgemm_vnni_store2rows(t, row + 0, col, c00, c01, c02, c03, c10, c11, c12, c13,
                             correction[0], correction[1], sw, true);
}

/* Reuses precomputed per-row bias corrections across all column tiles for M = 2..32 and K <= 16384
 * (including odd K % 64 != 0). Falls through to the chunked general path for K > 16384 or M > 32. */
static bool rt_qgemm_vnni_small_avx512(const RtQgemmTask *t, int64_t n0, int64_t n1) {
    if (t->m > 32 || t->k > 16384 || n1 - n0 < 4) return false;
    for (int64_t r = 0; r < t->m; ++r)
        if (t->a_zero[r]) return false;
    int32_t correction[32];
    for (int64_t r = 0; r < t->m; ++r)
        correction[r] = (int32_t)(128LL * t->a_sum[r]);
    int64_t col = n0;
    for (; col + 4 <= n1; col += 4) {
        int64_t r = 0, left = t->m;
        for (; left >= 6; left -= 4, r += 4) rt_qgemm_vnni_tile4(t, r, col, correction + r);
        switch (left) {
            case 2: rt_qgemm_vnni_tile2(t, r, col, correction + r); break;
            case 3: rt_qgemm_vnni_tile3(t, r, col, correction + r); break;
            case 4: rt_qgemm_vnni_tile4(t, r, col, correction + r); break;
            case 5:
                rt_qgemm_vnni_tile3(t, r, col, correction + r);
                rt_qgemm_vnni_tile2(t, r + 3, col, correction + r + 3);
                break;
        }
    }
    const int8_t *w = (const int8_t *)t->qw;
    for (int64_t r = 0; r < t->m; ++r)
        for (int64_t c = col; c < n1; ++c) {
            int64_t dot = rt_dot_q8_vnni_s8_avx512(t->a_s8 + r * t->a_k_stride, t->a_sum[r], w + c * t->k, t->k);
            t->out[r * t->n + c] = (float)((double)dot * (double)t->a_scales[r] * (double)t->sw[c]);
        }
    return true;
}

/* Strict-aliasing-safe 4-byte load for Broadcast-A VNNI microkernels. */
static inline int32_t rt_qgemm_load_i32_u(const int8_t *p) {
    int32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

/* Quantizes one activation row into signed int8 (zero-padded to k_stride = ceil16(k)) and
 * computes its exact integer row sum and 128*sum VNNI bias correction. Bit-exact vs scalar. */
static inline bool rt_qgemm_quant_row_vnni_s8(const float *arow, int64_t k, int64_t k_stride,
                                              int8_t *as8, float *out_scale, uint8_t *out_zero,
                                              int64_t *out_sum, int32_t *out_corr) {
    float asc = 1.0f;
    bool all_zero = false;
    if (!rt_quant_compute_scale_f32(arow, k, 127.0f, &asc, &all_zero)) return false;
    *out_zero = all_zero ? 1u : 0u;
    *out_scale = all_zero ? 0.0f : asc;
    if (all_zero) {
        *out_sum = 0;
        *out_corr = 0;
        if (k_stride > 0) memset(as8, 0, (size_t)k_stride);
        return true;
    }
    const __m512 vasc = _mm512_set1_ps(asc);
    const __m512 vmin127 = _mm512_set1_ps(-127.0f);
    const __m512 vmax127 = _mm512_set1_ps(127.0f);
    int64_t rsum = 0;
    for (int64_t k0 = 0; k0 < k; k0 += 16384) {
        int64_t k1 = (k - k0 < 16384) ? k : (k0 + 16384);
        __m512i vsum = _mm512_setzero_si512();
        int64_t j = k0;
        for (; j + 16 <= k1; j += 16) {
            __m512i qi = rt_quant_round16_avx512(_mm512_loadu_ps(arow + j), vasc, vmin127, vmax127);
            vsum = _mm512_add_epi32(vsum, qi);
            _mm_storeu_si128((__m128i *)(void *)(as8 + j), _mm512_cvtsepi32_epi8(qi));
        }
        if (j < k1) {
            __mmask16 mk = (__mmask16)((1u << (unsigned)(k1 - j)) - 1u);
            __m512i qi = rt_quant_round16_mask_avx512(mk, _mm512_maskz_loadu_ps(mk, arow + j), vasc, vmin127, vmax127);
            vsum = _mm512_add_epi32(vsum, qi);
            /* k_stride is a multiple of 16, so storing 16B also zeroes [k, k_stride). */
            _mm_storeu_si128((__m128i *)(void *)(as8 + j), _mm512_cvtsepi32_epi8(qi));
        }
        rsum += (int64_t)rt_avx512_hsum_epi32(vsum);
    }
    *out_sum = rsum;
    /* a_corr = 128 * rsum fits exact int32 only for K <= 16384 (|128*rsum| <= 128*127*16384 < 2^28);
     * guard with 0 for K > 16384 where all consumers use int64 a_sum[r] directly. */
    *out_corr = (k <= 16384) ? (int32_t)(128LL * rsum) : 0;
    return true;
}

/* Packs nc (1..16) rows of signed weight matrix w_base [nc, k] over K-slice [k0, k0+len) into
 * VNNI 4-byte-interleaved u8 panel wp [ceil(len/4), 16, 4] (XORed with 0x80, zero-padded on tail).
 * Reads strictly within [0, nc*k) so trailing PROT_NONE guard pages are never touched. */
static inline void rt_qgemm_vnni_pack_w16(const int8_t *w_base, int64_t k, int64_t nc,
                                          int64_t k0, int64_t len, uint8_t *wp) {
    const __m128i flip128 = _mm_set1_epi8((char)0x80);
    int64_t j = 0;
    if (nc == 16) {
        for (; j + 16 <= len; j += 16) {
            int64_t qbase = j >> 2;
            for (int g = 0; g < 4; ++g) {
                const int8_t *p0 = w_base + (int64_t)(4 * g + 0) * k + k0 + j;
                const int8_t *p1 = p0 + k;
                const int8_t *p2 = p1 + k;
                const int8_t *p3 = p2 + k;
                __m128i r0 = _mm_xor_si128(_mm_loadu_si128((const __m128i *)(const void *)p0), flip128);
                __m128i r1 = _mm_xor_si128(_mm_loadu_si128((const __m128i *)(const void *)p1), flip128);
                __m128i r2 = _mm_xor_si128(_mm_loadu_si128((const __m128i *)(const void *)p2), flip128);
                __m128i r3 = _mm_xor_si128(_mm_loadu_si128((const __m128i *)(const void *)p3), flip128);
                __m128i t0 = _mm_unpacklo_epi32(r0, r1);
                __m128i t1 = _mm_unpackhi_epi32(r0, r1);
                __m128i t2 = _mm_unpacklo_epi32(r2, r3);
                __m128i t3 = _mm_unpackhi_epi32(r2, r3);
                _mm_store_si128((__m128i *)(void *)(wp + (qbase + 0) * 64 + g * 16), _mm_unpacklo_epi64(t0, t2));
                _mm_store_si128((__m128i *)(void *)(wp + (qbase + 1) * 64 + g * 16), _mm_unpackhi_epi64(t0, t2));
                _mm_store_si128((__m128i *)(void *)(wp + (qbase + 2) * 64 + g * 16), _mm_unpacklo_epi64(t1, t3));
                _mm_store_si128((__m128i *)(void *)(wp + (qbase + 3) * 64 + g * 16), _mm_unpackhi_epi64(t1, t3));
            }
        }
    }
    if (j < len) {
        int64_t qbase = j >> 2;
        int64_t rem = len - j;
        int64_t nq = (rem + 3) >> 2;
#if defined(__AVX512VL__)
        if (nc == 16) {
            __mmask16 mk = (__mmask16)((1u << (unsigned)rem) - 1u);
            __m128i mflip = _mm_maskz_mov_epi8(mk, flip128);
            for (int g = 0; g < 4; ++g) {
                const int8_t *p0 = w_base + (int64_t)(4 * g + 0) * k + k0 + j;
                const int8_t *p1 = p0 + k;
                const int8_t *p2 = p1 + k;
                const int8_t *p3 = p2 + k;
                __m128i r0 = _mm_xor_si128(_mm_maskz_loadu_epi8(mk, p0), mflip);
                __m128i r1 = _mm_xor_si128(_mm_maskz_loadu_epi8(mk, p1), mflip);
                __m128i r2 = _mm_xor_si128(_mm_maskz_loadu_epi8(mk, p2), mflip);
                __m128i r3 = _mm_xor_si128(_mm_maskz_loadu_epi8(mk, p3), mflip);
                __m128i t0 = _mm_unpacklo_epi32(r0, r1);
                __m128i t1 = _mm_unpackhi_epi32(r0, r1);
                __m128i t2 = _mm_unpacklo_epi32(r2, r3);
                __m128i t3 = _mm_unpackhi_epi32(r2, r3);
                _mm_store_si128((__m128i *)(void *)(wp + (qbase + 0) * 64 + g * 16), _mm_unpacklo_epi64(t0, t2));
                if (nq > 1) _mm_store_si128((__m128i *)(void *)(wp + (qbase + 1) * 64 + g * 16), _mm_unpackhi_epi64(t0, t2));
                if (nq > 2) _mm_store_si128((__m128i *)(void *)(wp + (qbase + 2) * 64 + g * 16), _mm_unpacklo_epi64(t1, t3));
                if (nq > 3) _mm_store_si128((__m128i *)(void *)(wp + (qbase + 3) * 64 + g * 16), _mm_unpackhi_epi64(t1, t3));
            }
            return;
        }
#endif
        memset(wp + qbase * 64, 0, (size_t)nq * 64u);
        for (int64_t c = 0; c < nc; ++c) {
            const uint8_t *src = (const uint8_t *)(w_base + c * k + k0 + j);
            for (int64_t p = 0; p < rem; ++p) {
                int64_t qp = p >> 2;
                int64_t bp = p & 3;
                wp[(qbase + qp) * 64 + c * 4 + bp] = (uint8_t)(src[p] ^ 0x80u);
            }
        }
    }
}

/* Vectorized 16-wide double-precision epilogue for Broadcast-A x Packed-W VNNI accumulators.
 * Bit-identical to scalar (float)((double)(raw - 128*asum) * (double)as * (double)sw[c]). */
/* AVX-512F-only upper-256 extract/insert (vextracti64x4 / vinserti64x4). This block is guarded by
 * __AVX512VNNI__ + __AVX512BW__ + __AVX512F__ only, so the AVX-512DQ forms (_mm512_extracti32x8_epi32,
 * _mm512_insertf32x8, _mm512_extractf32x8_ps) break every AVX-512F+BW+VNNI build without DQ. These move the
 * same bits, so every result is bit-identical. */
static inline __m256i rt_qgemm_hi256_epi32(__m512i v) {
    return _mm512_extracti64x4_epi64(v, 1);
}

static inline __m256 rt_qgemm_hi256_ps(__m512 v) {
    return _mm256_castsi256_ps(_mm512_extracti64x4_epi64(_mm512_castps_si512(v), 1));
}

static inline __m512 rt_qgemm_set256x2_ps(__m256 lo, __m256 hi) {
    return _mm512_castsi512_ps(_mm512_inserti64x4(_mm512_castsi256_si512(_mm256_castps_si256(lo)),
                                                  _mm256_castps_si256(hi), 1));
}

static inline void rt_qgemm_vnni_store16_full(float *dst, __m512i acc, int32_t corr,
                                              double as, __m512d sw_lo, __m512d sw_hi,
                                              uint8_t is_zero) {
    if (__builtin_expect(is_zero != 0, 0)) {
        _mm512_storeu_ps(dst, _mm512_setzero_ps());
        return;
    }
    __m512i dot = _mm512_sub_epi32(acc, _mm512_set1_epi32(corr));
    __m512d vas = _mm512_set1_pd(as);
    __m512d d0 = _mm512_cvtepi32_pd(_mm512_castsi512_si256(dot));
    __m512d d1 = _mm512_cvtepi32_pd(rt_qgemm_hi256_epi32(dot));
    __m256 f0 = _mm512_cvtpd_ps(_mm512_mul_pd(_mm512_mul_pd(d0, vas), sw_lo));
    __m256 f1 = _mm512_cvtpd_ps(_mm512_mul_pd(_mm512_mul_pd(d1, vas), sw_hi));
    _mm512_storeu_ps(dst, rt_qgemm_set256x2_ps(f0, f1));
}

static inline void rt_qgemm_vnni_store16_mask(float *dst, __m512i acc, int32_t corr,
                                              double as, __m512d sw_lo, __m512d sw_hi,
                                              uint8_t is_zero, __mmask16 smask) {
    if (__builtin_expect(is_zero != 0, 0)) {
        _mm512_mask_storeu_ps(dst, smask, _mm512_setzero_ps());
        return;
    }
    __m512i dot = _mm512_sub_epi32(acc, _mm512_set1_epi32(corr));
    __m512d vas = _mm512_set1_pd(as);
    __m512d d0 = _mm512_cvtepi32_pd(_mm512_castsi512_si256(dot));
    __m512d d1 = _mm512_cvtepi32_pd(rt_qgemm_hi256_epi32(dot));
    __m256 f0 = _mm512_cvtpd_ps(_mm512_mul_pd(_mm512_mul_pd(d0, vas), sw_lo));
    __m256 f1 = _mm512_cvtpd_ps(_mm512_mul_pd(_mm512_mul_pd(d1, vas), sw_hi));
    _mm512_mask_storeu_ps(dst, smask, rt_qgemm_set256x2_ps(f0, f1));
}

/* Fast single-column (N == 1) AVX-512 VNNI kernel for M rows [m0, m1) and K <= 16384.
 * Pre-XORs w0 once per KC=512 chunk (zero per-row XOR) and processes 4 rows at a time. */
static void rt_qgemm_vnni_col1_avx512(const RtQgemmTask *t, int64_t m0, int64_t m1, int64_t col) {
    const int64_t k = t->k, ks = t->a_k_stride, n = t->n;
    const int8_t *w0 = (const int8_t *)t->qw + col * k;
    const double sw0 = (double)t->sw[col];
    const __m512i flip = _mm512_set1_epi8((char)0x80);

    if (k <= 512) {
        _Alignas(64) uint8_t wu[512];
        int64_t j = 0;
        for (; j + 64 <= k; j += 64) {
            _mm512_store_si512((void *)(wu + j), _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip));
        }
        if (j < k) {
            __mmask64 mk = ((__mmask64)1 << (k - j)) - 1;
            _mm512_store_si512((void *)(wu + j), _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), _mm512_maskz_mov_epi8(mk, flip)));
        }
        int64_t r = m0;
        for (; r + 4 <= m1; r += 4) {
            const int8_t *a0 = t->a_s8 + (r + 0) * ks;
            const int8_t *a1 = a0 + ks, *a2 = a1 + ks, *a3 = a2 + ks;
            __m512i c0 = _mm512_setzero_si512(), c1 = _mm512_setzero_si512();
            __m512i c2 = _mm512_setzero_si512(), c3 = _mm512_setzero_si512();
            int64_t jj = 0;
            for (; jj + 64 <= k; jj += 64) {
                __m512i vw = _mm512_load_si512((const void *)(wu + jj));
                c0 = _mm512_dpbusd_epi32(c0, vw, _mm512_loadu_si512((const void *)(a0 + jj)));
                c1 = _mm512_dpbusd_epi32(c1, vw, _mm512_loadu_si512((const void *)(a1 + jj)));
                c2 = _mm512_dpbusd_epi32(c2, vw, _mm512_loadu_si512((const void *)(a2 + jj)));
                c3 = _mm512_dpbusd_epi32(c3, vw, _mm512_loadu_si512((const void *)(a3 + jj)));
            }
            if (jj < k) {
                __mmask64 mk = ((__mmask64)1 << (k - jj)) - 1;
                __m512i vw = _mm512_load_si512((const void *)(wu + jj));
                c0 = _mm512_dpbusd_epi32(c0, vw, _mm512_maskz_loadu_epi8(mk, a0 + jj));
                c1 = _mm512_dpbusd_epi32(c1, vw, _mm512_maskz_loadu_epi8(mk, a1 + jj));
                c2 = _mm512_dpbusd_epi32(c2, vw, _mm512_maskz_loadu_epi8(mk, a2 + jj));
                c3 = _mm512_dpbusd_epi32(c3, vw, _mm512_maskz_loadu_epi8(mk, a3 + jj));
            }
            __m512i vz = _mm512_setzero_si512();
            int32_t s[8];
            _mm256_storeu_si256((__m256i *)(void *)s, rt_avx512_reduce8_epi32(c0, c1, c2, c3, vz, vz, vz, vz));
            for (int i = 0; i < 4; ++i) {
                t->out[(r + i) * n + col] = t->a_zero[r + i] ? 0.0f
                    : (float)((double)(s[i] - t->a_corr[r + i]) * (double)t->a_scales[r + i] * sw0);
            }
        }
        for (; r < m1; ++r) {
            if (t->a_zero[r]) { t->out[r * n + col] = 0.0f; continue; }
            const int8_t *a0 = t->a_s8 + r * ks;
            __m512i c0 = _mm512_setzero_si512();
            int64_t jj = 0;
            for (; jj + 64 <= k; jj += 64) {
                c0 = _mm512_dpbusd_epi32(c0, _mm512_load_si512((const void *)(wu + jj)),
                                         _mm512_loadu_si512((const void *)(a0 + jj)));
            }
            if (jj < k) {
                __mmask64 mk = ((__mmask64)1 << (k - jj)) - 1;
                c0 = _mm512_dpbusd_epi32(c0, _mm512_load_si512((const void *)(wu + jj)),
                                         _mm512_maskz_loadu_epi8(mk, a0 + jj));
            }
            int32_t dot = rt_avx512_hsum_epi32(c0) - t->a_corr[r];
            t->out[r * n + col] = (float)((double)dot * (double)t->a_scales[r] * sw0);
        }
        return;
    }

    for (int64_t r = m0; r < m1; ++r) {
        if (t->a_zero[r]) { t->out[r * n + col] = 0.0f; continue; }
        int64_t dot = rt_dot_q8_vnni_s8_avx512(t->a_s8 + r * ks, t->a_sum[r], w0, k);
        t->out[r * n + col] = (float)((double)dot * (double)t->a_scales[r] * sw0);
    }
}

/* 8x32 Broadcast-A x Packed-W AVX-512 VNNI inner microkernel (16 ZMM accumulators). */
static inline void rt_qgemm_vnni_kernel_8x32(__m512i c0[8], __m512i c1[8],
                                             const int8_t *a_base, int64_t ks,
                                             const __m512i *p0, const __m512i *p1,
                                             int64_t kq) {
    const int8_t *a0 = a_base, *a1 = a0 + ks, *a2 = a1 + ks, *a3 = a2 + ks;
    const int8_t *a4 = a3 + ks, *a5 = a4 + ks, *a6 = a5 + ks, *a7 = a6 + ks;
    __m512i r00 = c0[0], r01 = c1[0], r10 = c0[1], r11 = c1[1];
    __m512i r20 = c0[2], r21 = c1[2], r30 = c0[3], r31 = c1[3];
    __m512i r40 = c0[4], r41 = c1[4], r50 = c0[5], r51 = c1[5];
    __m512i r60 = c0[6], r61 = c1[6], r70 = c0[7], r71 = c1[7];
    for (int64_t q = 0; q < kq; ++q) {
        const int64_t off = q << 2;
        __m512i w0 = p0[q], w1 = p1[q];
        __m512i va0 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + off));
        r00 = _mm512_dpbusd_epi32(r00, w0, va0); r01 = _mm512_dpbusd_epi32(r01, w1, va0);
        __m512i va1 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a1 + off));
        r10 = _mm512_dpbusd_epi32(r10, w0, va1); r11 = _mm512_dpbusd_epi32(r11, w1, va1);
        __m512i va2 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a2 + off));
        r20 = _mm512_dpbusd_epi32(r20, w0, va2); r21 = _mm512_dpbusd_epi32(r21, w1, va2);
        __m512i va3 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a3 + off));
        r30 = _mm512_dpbusd_epi32(r30, w0, va3); r31 = _mm512_dpbusd_epi32(r31, w1, va3);
        __m512i va4 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a4 + off));
        r40 = _mm512_dpbusd_epi32(r40, w0, va4); r41 = _mm512_dpbusd_epi32(r41, w1, va4);
        __m512i va5 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a5 + off));
        r50 = _mm512_dpbusd_epi32(r50, w0, va5); r51 = _mm512_dpbusd_epi32(r51, w1, va5);
        __m512i va6 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a6 + off));
        r60 = _mm512_dpbusd_epi32(r60, w0, va6); r61 = _mm512_dpbusd_epi32(r61, w1, va6);
        __m512i va7 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a7 + off));
        r70 = _mm512_dpbusd_epi32(r70, w0, va7); r71 = _mm512_dpbusd_epi32(r71, w1, va7);
    }
    c0[0] = r00; c1[0] = r01; c0[1] = r10; c1[1] = r11;
    c0[2] = r20; c1[2] = r21; c0[3] = r30; c1[3] = r31;
    c0[4] = r40; c1[4] = r41; c0[5] = r50; c1[5] = r51;
    c0[6] = r60; c1[6] = r61; c0[7] = r70; c1[7] = r71;
}

/* 4x32 Broadcast-A x Packed-W AVX-512 VNNI inner microkernel (8 ZMM accumulators). */
static inline void rt_qgemm_vnni_kernel_4x32(__m512i c0[4], __m512i c1[4],
                                             const int8_t *a_base, int64_t ks,
                                             const __m512i *p0, const __m512i *p1,
                                             int64_t kq) {
    const int8_t *a0 = a_base, *a1 = a0 + ks, *a2 = a1 + ks, *a3 = a2 + ks;
    __m512i r00 = c0[0], r01 = c1[0], r10 = c0[1], r11 = c1[1];
    __m512i r20 = c0[2], r21 = c1[2], r30 = c0[3], r31 = c1[3];
    for (int64_t q = 0; q < kq; ++q) {
        const int64_t off = q << 2;
        __m512i w0 = p0[q], w1 = p1[q];
        __m512i va0 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + off));
        r00 = _mm512_dpbusd_epi32(r00, w0, va0); r01 = _mm512_dpbusd_epi32(r01, w1, va0);
        __m512i va1 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a1 + off));
        r10 = _mm512_dpbusd_epi32(r10, w0, va1); r11 = _mm512_dpbusd_epi32(r11, w1, va1);
        __m512i va2 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a2 + off));
        r20 = _mm512_dpbusd_epi32(r20, w0, va2); r21 = _mm512_dpbusd_epi32(r21, w1, va2);
        __m512i va3 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a3 + off));
        r30 = _mm512_dpbusd_epi32(r30, w0, va3); r31 = _mm512_dpbusd_epi32(r31, w1, va3);
    }
    c0[0] = r00; c1[0] = r01; c0[1] = r10; c1[1] = r11;
    c0[2] = r20; c1[2] = r21; c0[3] = r30; c1[3] = r31;
}

/* 8x16 Broadcast-A x Packed-W AVX-512 VNNI inner microkernel (8 ZMM accumulators). */
static inline void rt_qgemm_vnni_kernel_8x16(__m512i c0[8], const int8_t *a_base, int64_t ks,
                                             const __m512i *p0, int64_t kq) {
    const int8_t *a0 = a_base, *a1 = a0 + ks, *a2 = a1 + ks, *a3 = a2 + ks;
    const int8_t *a4 = a3 + ks, *a5 = a4 + ks, *a6 = a5 + ks, *a7 = a6 + ks;
    __m512i r0 = c0[0], r1 = c0[1], r2 = c0[2], r3 = c0[3];
    __m512i r4 = c0[4], r5 = c0[5], r6 = c0[6], r7 = c0[7];
    for (int64_t q = 0; q < kq; ++q) {
        const int64_t off = q << 2;
        __m512i w0 = p0[q];
        r0 = _mm512_dpbusd_epi32(r0, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + off)));
        r1 = _mm512_dpbusd_epi32(r1, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a1 + off)));
        r2 = _mm512_dpbusd_epi32(r2, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a2 + off)));
        r3 = _mm512_dpbusd_epi32(r3, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a3 + off)));
        r4 = _mm512_dpbusd_epi32(r4, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a4 + off)));
        r5 = _mm512_dpbusd_epi32(r5, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a5 + off)));
        r6 = _mm512_dpbusd_epi32(r6, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a6 + off)));
        r7 = _mm512_dpbusd_epi32(r7, w0, _mm512_set1_epi32(rt_qgemm_load_i32_u(a7 + off)));
    }
    c0[0] = r0; c0[1] = r1; c0[2] = r2; c0[3] = r3;
    c0[4] = r4; c0[5] = r5; c0[6] = r6; c0[7] = r7;
}

/* Epilogue helper storing nrows x 32 full columns from register accumulators. */
static inline void rt_qgemm_vnni_store_rows_x32(const RtQgemmTask *t, int64_t r, int nrows,
                                                int64_t col, const __m512i *c0, const __m512i *c1,
                                                __m512d sw0_lo, __m512d sw0_hi,
                                                __m512d sw1_lo, __m512d sw1_hi) {
    const int64_t n = t->n;
    for (int i = 0; i < nrows; ++i) {
        int64_t rr = r + i;
        double as = (double)t->a_scales[rr];
        int32_t corr = t->a_corr[rr];
        uint8_t zr = t->a_zero[rr];
        rt_qgemm_vnni_store16_full(t->out + rr * n + col + 0,  c0[i], corr, as, sw0_lo, sw0_hi, zr);
        rt_qgemm_vnni_store16_full(t->out + rr * n + col + 16, c1[i], corr, as, sw1_lo, sw1_hi, zr);
    }
}

/* Epilogue helper storing nrows x nc (<= 16) columns from register accumulators. */
static inline void rt_qgemm_vnni_store_rows_x16(const RtQgemmTask *t, int64_t r, int nrows,
                                                int64_t col, int64_t nc, __mmask16 smask,
                                                const __m512i *c0, __m512d sw0_lo, __m512d sw0_hi) {
    const int64_t n = t->n;
    for (int i = 0; i < nrows; ++i) {
        int64_t rr = r + i;
        if (nc == 16)
            rt_qgemm_vnni_store16_full(t->out + rr * n + col, c0[i], t->a_corr[rr], (double)t->a_scales[rr], sw0_lo, sw0_hi, t->a_zero[rr]);
        else
            rt_qgemm_vnni_store16_mask(t->out + rr * n + col, c0[i], t->a_corr[rr], (double)t->a_scales[rr], sw0_lo, sw0_hi, t->a_zero[rr], smask);
    }
}

/* Single-pass AVX-512 VNNI panel driver for K <= 512 (32-col + <=16-col panels). */
static inline void rt_qgemm_vnni_panel_smallk_avx512(const RtQgemmTask *t,
                                                     int64_t m0, int64_t m1,
                                                     int64_t n0, int64_t n1,
                                                     uint8_t *wp0, uint8_t *wp1) {
    const int64_t k = t->k, ks = t->a_k_stride, n = t->n;
    const int8_t *wi = (const int8_t *)t->qw;
    const int64_t kq = (k + 3) >> 2;
    int64_t col = n0;
    for (; col + 32 <= n1; col += 32) {
        rt_qgemm_vnni_pack_w16(wi + col * k, k, 16, 0, k, wp0);
        rt_qgemm_vnni_pack_w16(wi + (col + 16) * k, k, 16, 0, k, wp1);
        const __m512i *p0 = (const __m512i *)(const void *)wp0;
        const __m512i *p1 = (const __m512i *)(const void *)wp1;
        const __m512d sw0_lo = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 0));
        const __m512d sw0_hi = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 8));
        const __m512d sw1_lo = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 16));
        const __m512d sw1_hi = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 24));
        int64_t r = m0;
        for (; r + 8 <= m1; r += 8) {
            __m512i c0[8], c1[8];
            for (int i = 0; i < 8; ++i) { c0[i] = _mm512_setzero_si512(); c1[i] = _mm512_setzero_si512(); }
            rt_qgemm_vnni_kernel_8x32(c0, c1, t->a_s8 + r * ks, ks, p0, p1, kq);
            rt_qgemm_vnni_store_rows_x32(t, r, 8, col, c0, c1, sw0_lo, sw0_hi, sw1_lo, sw1_hi);
        }
        if (r + 4 <= m1) {
            __m512i c0[4], c1[4];
            for (int i = 0; i < 4; ++i) { c0[i] = _mm512_setzero_si512(); c1[i] = _mm512_setzero_si512(); }
            rt_qgemm_vnni_kernel_4x32(c0, c1, t->a_s8 + r * ks, ks, p0, p1, kq);
            rt_qgemm_vnni_store_rows_x32(t, r, 4, col, c0, c1, sw0_lo, sw0_hi, sw1_lo, sw1_hi);
            r += 4;
        }
        for (; r < m1; ++r) {
            const int8_t *a0 = t->a_s8 + r * ks;
            __m512i c00 = _mm512_setzero_si512(), c01 = _mm512_setzero_si512();
            for (int64_t q = 0; q < kq; ++q) {
                __m512i va0 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + (q << 2)));
                c00 = _mm512_dpbusd_epi32(c00, p0[q], va0);
                c01 = _mm512_dpbusd_epi32(c01, p1[q], va0);
            }
            rt_qgemm_vnni_store16_full(t->out + r * n + col + 0,  c00, t->a_corr[r], (double)t->a_scales[r], sw0_lo, sw0_hi, t->a_zero[r]);
            rt_qgemm_vnni_store16_full(t->out + r * n + col + 16, c01, t->a_corr[r], (double)t->a_scales[r], sw1_lo, sw1_hi, t->a_zero[r]);
        }
    }
    for (; col < n1; col += 16) {
        int64_t nc = (n1 - col >= 16) ? 16 : (n1 - col);
        rt_qgemm_vnni_pack_w16(wi + col * k, k, nc, 0, k, wp0);
        const __m512i *p0 = (const __m512i *)(const void *)wp0;
        __mmask16 smask = (nc == 16) ? (__mmask16)0xFFFFu : (__mmask16)((1u << (unsigned)nc) - 1u);
        __m512 sw_f = (nc == 16) ? _mm512_loadu_ps(t->sw + col) : _mm512_maskz_loadu_ps(smask, t->sw + col);
        const __m512d sw0_lo = _mm512_cvtps_pd(_mm512_castps512_ps256(sw_f));
        const __m512d sw0_hi = _mm512_cvtps_pd(rt_qgemm_hi256_ps(sw_f));
        int64_t r = m0;
        for (; r + 8 <= m1; r += 8) {
            __m512i c0[8];
            for (int i = 0; i < 8; ++i) c0[i] = _mm512_setzero_si512();
            rt_qgemm_vnni_kernel_8x16(c0, t->a_s8 + r * ks, ks, p0, kq);
            rt_qgemm_vnni_store_rows_x16(t, r, 8, col, nc, smask, c0, sw0_lo, sw0_hi);
        }
        for (; r < m1; ++r) {
            const int8_t *a0 = t->a_s8 + r * ks;
            __m512i c0 = _mm512_setzero_si512();
            for (int64_t q = 0; q < kq; ++q)
                c0 = _mm512_dpbusd_epi32(c0, p0[q], _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + (q << 2))));
            rt_qgemm_vnni_store_rows_x16(t, r, 1, col, nc, smask, &c0, sw0_lo, sw0_hi);
        }
    }
}

/* Accumulate one K-block into an aligned 8x32 tile. Keep the panel driver's
 * live state out of the VNNI loop to avoid GCC 11 spilling row pointers. */
static __attribute__((noinline)) void rt_qgemm_vnni_kblock_8x32_acc(
        int32_t *acc, const int8_t *a_base, int64_t ks,
        const __m512i *p0, const __m512i *p1, int64_t kq, bool first_k) {
    _Alignas(64) static const int32_t zero[8 * 32] = {0};
    const int32_t *prev = first_k ? zero : acc;
    __m512i c0[8], c1[8];
    for (int i = 0; i < 8; ++i) {
        c0[i] = _mm512_load_si512(prev + i * 32);
        c1[i] = _mm512_load_si512(prev + i * 32 + 16);
    }
    rt_qgemm_vnni_kernel_8x32(c0, c1, a_base, ks, p0, p1, kq);
    for (int i = 0; i < 8; ++i) {
        _mm512_store_si512(acc + i * 32, c0[i]);
        _mm512_store_si512(acc + i * 32 + 16, c1[i]);
    }
}

/* K-blocked AVX-512 VNNI panel driver for 512 < K <= 16384 (MB=64, NC=32, KC=512 in L1d). */
static inline void rt_qgemm_vnni_panel_kblocked_avx512(const RtQgemmTask *t,
                                                       int64_t m0, int64_t m1,
                                                       int64_t n0, int64_t n1,
                                                       uint8_t *wp0, uint8_t *wp1) {
    const int64_t k = t->k, ks = t->a_k_stride, n = t->n;
    const int8_t *wi = (const int8_t *)t->qw;
    const int64_t KC = 512, MB = 64;
    _Alignas(64) int32_t acc_buf[64 * 32];
    int64_t col = n0;
    for (; col + 32 <= n1; col += 32) {
        const __m512d sw0_lo = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 0));
        const __m512d sw0_hi = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 8));
        const __m512d sw1_lo = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 16));
        const __m512d sw1_hi = _mm512_cvtps_pd(_mm256_loadu_ps(t->sw + col + 24));
        for (int64_t rb = m0; rb < m1; rb += MB) {
            int64_t bm = (m1 - rb < MB) ? (m1 - rb) : MB;
            for (int64_t k0 = 0; k0 < k; k0 += KC) {
                int64_t klen = (k - k0 < KC) ? (k - k0) : KC;
                int64_t kq = (klen + 3) >> 2;
                rt_qgemm_vnni_pack_w16(wi + col * k, k, 16, k0, klen, wp0);
                rt_qgemm_vnni_pack_w16(wi + (col + 16) * k, k, 16, k0, klen, wp1);
                const __m512i *p0 = (const __m512i *)(const void *)wp0;
                const __m512i *p1 = (const __m512i *)(const void *)wp1;
                const bool first_k = (k0 == 0);
                int64_t r = 0;
                for (; r + 8 <= bm; r += 8)
                    rt_qgemm_vnni_kblock_8x32_acc(acc_buf + r * 32, t->a_s8 + (rb + r) * ks + k0,
                                                  ks, p0, p1, kq, first_k);
                for (; r < bm; ++r) {
                    const int8_t *a0 = t->a_s8 + (rb + r) * ks + k0;
                    __m512i c00 = first_k ? _mm512_setzero_si512() : _mm512_load_si512((const void *)(acc_buf + r * 32 + 0));
                    __m512i c01 = first_k ? _mm512_setzero_si512() : _mm512_load_si512((const void *)(acc_buf + r * 32 + 16));
                    for (int64_t q = 0; q < kq; ++q) {
                        __m512i va0 = _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + (q << 2)));
                        c00 = _mm512_dpbusd_epi32(c00, p0[q], va0);
                        c01 = _mm512_dpbusd_epi32(c01, p1[q], va0);
                    }
                    _mm512_store_si512((void *)(acc_buf + r * 32 + 0), c00);
                    _mm512_store_si512((void *)(acc_buf + r * 32 + 16), c01);
                }
            }
            for (int64_t r = 0; r < bm; ++r) {
                int64_t rr = rb + r;
                rt_qgemm_vnni_store16_full(t->out + rr * n + col + 0,
                                           _mm512_load_si512((const void *)(acc_buf + r * 32 + 0)),
                                           t->a_corr[rr], (double)t->a_scales[rr], sw0_lo, sw0_hi, t->a_zero[rr]);
                rt_qgemm_vnni_store16_full(t->out + rr * n + col + 16,
                                           _mm512_load_si512((const void *)(acc_buf + r * 32 + 16)),
                                           t->a_corr[rr], (double)t->a_scales[rr], sw1_lo, sw1_hi, t->a_zero[rr]);
            }
        }
    }
    for (; col < n1; col += 16) {
        int64_t nc = (n1 - col >= 16) ? 16 : (n1 - col);
        __mmask16 smask = (nc == 16) ? (__mmask16)0xFFFFu : (__mmask16)((1u << (unsigned)nc) - 1u);
        __m512 sw_f = (nc == 16) ? _mm512_loadu_ps(t->sw + col) : _mm512_maskz_loadu_ps(smask, t->sw + col);
        const __m512d sw0_lo = _mm512_cvtps_pd(_mm512_castps512_ps256(sw_f));
        const __m512d sw0_hi = _mm512_cvtps_pd(rt_qgemm_hi256_ps(sw_f));
        for (int64_t rb = m0; rb < m1; rb += MB) {
            int64_t bm = (m1 - rb < MB) ? (m1 - rb) : MB;
            for (int64_t k0 = 0; k0 < k; k0 += KC) {
                int64_t klen = (k - k0 < KC) ? (k - k0) : KC;
                int64_t kq = (klen + 3) >> 2;
                rt_qgemm_vnni_pack_w16(wi + col * k, k, nc, k0, klen, wp0);
                const __m512i *p0 = (const __m512i *)(const void *)wp0;
                const bool first_k = (k0 == 0);
                int64_t r = 0;
                /* Keep narrow N-splits on the 8-row kernel, not a serial dot per row. */
                for (; r + 8 <= bm; r += 8) {
                    __m512i c0[8];
                    for (int i = 0; i < 8; ++i)
                        c0[i] = first_k ? _mm512_setzero_si512() : _mm512_load_si512(acc_buf + (r + i) * 32);
                    rt_qgemm_vnni_kernel_8x16(c0, t->a_s8 + (rb + r) * ks + k0, ks, p0, kq);
                    for (int i = 0; i < 8; ++i) _mm512_store_si512(acc_buf + (r + i) * 32, c0[i]);
                }
                for (; r < bm; ++r) {
                    const int8_t *a0 = t->a_s8 + (rb + r) * ks + k0;
                    __m512i c0 = first_k ? _mm512_setzero_si512() : _mm512_load_si512((const void *)(acc_buf + r * 32));
                    for (int64_t q = 0; q < kq; ++q)
                        c0 = _mm512_dpbusd_epi32(c0, p0[q], _mm512_set1_epi32(rt_qgemm_load_i32_u(a0 + (q << 2))));
                    _mm512_store_si512((void *)(acc_buf + r * 32), c0);
                }
            }
            for (int64_t r = 0; r < bm; ++r) {
                __m512i c0 = _mm512_load_si512((const void *)(acc_buf + r * 32));
                rt_qgemm_vnni_store_rows_x16(t, rb + r, 1, col, nc, smask, &c0, sw0_lo, sw0_hi);
            }
        }
    }
}

/* Broadcast-A x Packed-W AVX-512 VNNI GEMM over rows [m0, m1) and columns [n0, n1) for K <= 16384.
 * Bit-identical to scalar q8_vnni across all shapes, zero rows, and thread counts. */
static void rt_qgemm_vnni_panel_range_avx512(const RtQgemmTask *t,
                                             int64_t m0, int64_t m1,
                                             int64_t n0, int64_t n1) {
    if (m0 >= m1 || n0 >= n1) return;
    if (n1 - n0 == 1) {
        rt_qgemm_vnni_col1_avx512(t, m0, m1, n0);
        return;
    }
    _Alignas(64) uint8_t wp0[128 * 64];
    _Alignas(64) uint8_t wp1[128 * 64];
    if (t->k <= 512)
        rt_qgemm_vnni_panel_smallk_avx512(t, m0, m1, n0, n1, wp0, wp1);
    else
        rt_qgemm_vnni_panel_kblocked_avx512(t, m0, m1, n0, n1, wp0, wp1);
}

/* Fused M-split worker: each thread quantizes its own activation rows [m0, m1) into L1/L2-hot
 * a_s8 and immediately runs Broadcast-A x Packed-W VNNI GEMM with zero extra threadpool barrier. */
static void rt_qgemm_vnni_fused_m_worker(void *arg, int tid, int nthreads) {
    RtQgemmTask *t = (RtQgemmTask *)arg;
    int64_t m = t->m;
    int64_t q = m / nthreads;
    int64_t rem = m % nthreads;
    int64_t m0 = (int64_t)tid * q + ((int64_t)tid < rem ? (int64_t)tid : rem);
    int64_t m1 = m0 + q + ((int64_t)tid < rem ? 1 : 0);
    if (m0 >= m1) return;
    const int64_t k = t->k, ks = t->a_k_stride;
    for (int64_t mi = m0; mi < m1; ++mi) {
        if (!rt_qgemm_quant_row_vnni_s8(t->a + mi * k, k, ks, t->a_s8_mut + mi * ks,
                                        &t->a_scales_mut[mi], &t->a_zero_mut[mi],
                                        &t->a_sum_mut[mi], &t->a_corr[mi])) {
            atomic_store_explicit(&t->non_finite, true, memory_order_relaxed);
            return;
        }
    }
    if (atomic_load_explicit(&t->non_finite, memory_order_relaxed)) return;
    rt_qgemm_vnni_panel_range_avx512(t, m0, m1, 0, t->n);
}

/* Parallel activation quantization worker for large N-split VNNI QGEMMs. */
static void rt_qgemm_vnni_quant_worker(void *arg, int tid, int nthreads) {
    RtQgemmTask *t = (RtQgemmTask *)arg;
    int64_t m = t->m;
    int64_t q = m / nthreads;
    int64_t rem = m % nthreads;
    int64_t m0 = (int64_t)tid * q + ((int64_t)tid < rem ? (int64_t)tid : rem);
    int64_t m1 = m0 + q + ((int64_t)tid < rem ? 1 : 0);
    const int64_t k = t->k, ks = t->a_k_stride;
    for (int64_t mi = m0; mi < m1; ++mi) {
        if (!rt_qgemm_quant_row_vnni_s8(t->a + mi * k, k, ks, t->a_s8_mut + mi * ks,
                                        &t->a_scales_mut[mi], &t->a_zero_mut[mi],
                                        &t->a_sum_mut[mi], &t->a_corr[mi])) {
            atomic_store_explicit(&t->non_finite, true, memory_order_relaxed);
            return;
        }
    }
}
#endif

#if defined(__AVX512F__)
/* QGEMM q4 canonical AVX-512 reduction. Every q4_g32/g64/g128 output runs this one sequence,
 * whichever tile computes it (4x4 block, leftover row, leftover column) and whichever thread owns
 * its column, so results are bit-identical across m, the column split, and ALIEN_ML_THREADS:
 *   lane l of the 32-element chunk at k offset j holds elements j+2l (low nibble) and j+2l+1
 *   (high nibble); for each group g, from v = +0, v_l = fma(a[j+2l+1], q_hi - 8, fma(a[j+2l],
 *   q_lo - 8, v_l)) over the group's chunks in k order (nibble values are exact floats); then, from
 *   acc = +0, acc = fma(v, s_g, acc); y = rt_avx512_hsum_ps(acc).
 * The scale multiplies the group dot, never a nibble, so q * s cannot overflow to Inf on its own
 * (no 0 * Inf NaN rows). Only explicit FMAs accumulate, so -ffp-contract cannot fuse or reorder. */
static inline __m512 rt_q4_lut_avx512(void) {
    return _mm512_setr_ps(-8.0f, -7.0f, -6.0f, -5.0f, -4.0f, -3.0f, -2.0f, -1.0f,
                          0.0f, 1.0f, 2.0f, 3.0f, 4.0f, 5.0f, 6.0f, 7.0f);
}

/* Splits 32 consecutive activations into even-element (ae) and odd-element (ao) lanes. */
static inline void rt_q4_split_a_avx512(const float *a32, __m512 *ae, __m512 *ao) {
    const __m512i idx_even = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    const __m512i idx_odd = _mm512_setr_epi32(1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31);
    __m512 lo = _mm512_loadu_ps(a32);
    __m512 hi = _mm512_loadu_ps(a32 + 16);
    *ae = _mm512_permutex2var_ps(lo, idx_even, hi);
    *ao = _mm512_permutex2var_ps(lo, idx_odd, hi);
}

/* Decodes 16 packed bytes (32 nibbles) into q - 8 for the low-nibble (we) and high-nibble (wo) lanes. */
static inline void rt_q4_decode_w_avx512(const uint8_t *w16, __m512 lut, __m512 *we, __m512 *wo) {
    __m512i b = _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i *)(const void *)w16));
    *we = _mm512_permutexvar_ps(b, lut);
    *wo = _mm512_permutexvar_ps(_mm512_srli_epi32(b, 4), lut);
}

/* One canonical chunk step of a group dot: even lanes first, then odd lanes. */
static inline __m512 rt_q4_fma2_avx512(__m512 v, __m512 ae, __m512 ao, __m512 we, __m512 wo) {
    return _mm512_fmadd_ps(ao, wo, _mm512_fmadd_ps(ae, we, v));
}

/* Folds one finished group dot v into acc with its group scale s. */
static inline __m512 rt_q4_fold_avx512(__m512 acc, __m512 v, float s) {
    return _mm512_fmadd_ps(v, _mm512_set1_ps(s), acc);
}

/* Computes a single q4 output in the canonical order (the leftover-column tile). */
static inline float rt_q4_dot_canon_avx512(const float *arow, const uint8_t *wrow, const float *srow,
                                           int64_t ng, int64_t gsz) {
    const __m512 lut = rt_q4_lut_avx512();
    __m512 acc = _mm512_setzero_ps();
    for (int64_t g = 0; g < ng; ++g) {
        const float *ag = arow + g * gsz;
        const uint8_t *wg = wrow + g * (gsz >> 1);
        __m512 v = _mm512_setzero_ps();
        for (int64_t j = 0; j < gsz; j += 32) {
            __m512 ae, ao, we, wo;
            rt_q4_split_a_avx512(ag + j, &ae, &ao);
            rt_q4_decode_w_avx512(wg + (j >> 1), lut, &we, &wo);
            v = rt_q4_fma2_avx512(v, ae, ao, we, wo);
        }
        acc = rt_q4_fold_avx512(acc, v, srow[g]);
    }
    return rt_avx512_hsum_ps(acc);
}

/* Pre-splits one row of K (multiple of 32) floats into consecutive [ae(16), ao(16)] chunks. */
static inline void rt_q4_presplit_row_avx512(const float *src, float *dst, int64_t k) {
    const __m512i idx_even = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    const __m512i idx_odd  = _mm512_setr_epi32(1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31);
    for (int64_t j = 0; j < k; j += 32) {
        __m512 lo = _mm512_loadu_ps(src + j);
        __m512 hi = _mm512_loadu_ps(src + j + 16);
        _mm512_store_ps(dst + j,      _mm512_permutex2var_ps(lo, idx_even, hi));
        _mm512_store_ps(dst + j + 16, _mm512_permutex2var_ps(lo, idx_odd,  hi));
    }
}

/* Specialized q4_g32 M == 1 decode kernel over [n0, n1). Uses shared pre-split scratch when
 * provided (falling back to a 4 KiB stack prefix + inline split), bit-identical to canonical q4. */
static void rt_qgemm_q4_g32_m1_split(const RtQgemmTask *t, const float *as, int64_t g_split,
                                     int64_t n0, int64_t n1) {
    const int64_t k = t->k, ng = k / 32, hk = k / 2;
    const __m512 lut = rt_q4_lut_avx512(), vz = _mm512_setzero_ps();
    int64_t ni = n0;
    for (; ni + 8 <= n1; ni += 8) {
        const uint8_t *w0 = t->qw + ni * hk, *w4 = w0 + 4 * hk;
        const float *s0 = t->sw + ni * ng, *s4 = s0 + 4 * ng;
        __m512 c0 = vz, c1 = vz, c2 = vz, c3 = vz, c4 = vz, c5 = vz, c6 = vz, c7 = vz;
        for (int64_t g = 0; g < ng; ++g) {
            int64_t wj = g * 16;
            if ((g & 3) == 0 && wj + 256 < hk) {
                _mm_prefetch((const char *)(w0 + 0 * hk + wj + 256), _MM_HINT_T0); _mm_prefetch((const char *)(w0 + 1 * hk + wj + 256), _MM_HINT_T0);
                _mm_prefetch((const char *)(w0 + 2 * hk + wj + 256), _MM_HINT_T0); _mm_prefetch((const char *)(w0 + 3 * hk + wj + 256), _MM_HINT_T0);
                _mm_prefetch((const char *)(w4 + 0 * hk + wj + 256), _MM_HINT_T0); _mm_prefetch((const char *)(w4 + 1 * hk + wj + 256), _MM_HINT_T0);
                _mm_prefetch((const char *)(w4 + 2 * hk + wj + 256), _MM_HINT_T0); _mm_prefetch((const char *)(w4 + 3 * hk + wj + 256), _MM_HINT_T0);
            }
            __m512 ae, ao, we, wo;
            if (g < g_split) { ae = _mm512_load_ps(as + g * 32); ao = _mm512_load_ps(as + g * 32 + 16); }
            else rt_q4_split_a_avx512(t->a + g * 32, &ae, &ao);
#define RT_Q4_GSTEP(cc, wp, sp) do { rt_q4_decode_w_avx512((wp), lut, &we, &wo); cc = rt_q4_fold_avx512(cc, rt_q4_fma2_avx512(vz, ae, ao, we, wo), (sp)); } while (0)
            RT_Q4_GSTEP(c0, w0 + 0 * hk + wj, s0[0 * ng + g]); RT_Q4_GSTEP(c1, w0 + 1 * hk + wj, s0[1 * ng + g]);
            RT_Q4_GSTEP(c2, w0 + 2 * hk + wj, s0[2 * ng + g]); RT_Q4_GSTEP(c3, w0 + 3 * hk + wj, s0[3 * ng + g]);
            RT_Q4_GSTEP(c4, w4 + 0 * hk + wj, s4[0 * ng + g]); RT_Q4_GSTEP(c5, w4 + 1 * hk + wj, s4[1 * ng + g]);
            RT_Q4_GSTEP(c6, w4 + 2 * hk + wj, s4[2 * ng + g]); RT_Q4_GSTEP(c7, w4 + 3 * hk + wj, s4[3 * ng + g]);
        }
        float h[8];
        rt_avx512_hsum4_store_ps(c0, c1, c2, c3, h);
        rt_avx512_hsum4_store_ps(c4, c5, c6, c7, h + 4);
        for (int c = 0; c < 8; ++c) t->out[ni + c] = rt_q4_finish_f32(h[c], t->a, w0 + c * hk, s0 + c * ng, ng, 32);
    }
    if (ni + 4 <= n1) {
        const uint8_t *w0 = t->qw + ni * hk;
        const float *s0 = t->sw + ni * ng;
        __m512 c0 = vz, c1 = vz, c2 = vz, c3 = vz;
        for (int64_t g = 0; g < ng; ++g) {
            int64_t wj = g * 16;
            __m512 ae, ao, we, wo;
            if (g < g_split) { ae = _mm512_load_ps(as + g * 32); ao = _mm512_load_ps(as + g * 32 + 16); }
            else rt_q4_split_a_avx512(t->a + g * 32, &ae, &ao);
            RT_Q4_GSTEP(c0, w0 + 0 * hk + wj, s0[0 * ng + g]); RT_Q4_GSTEP(c1, w0 + 1 * hk + wj, s0[1 * ng + g]);
            RT_Q4_GSTEP(c2, w0 + 2 * hk + wj, s0[2 * ng + g]); RT_Q4_GSTEP(c3, w0 + 3 * hk + wj, s0[3 * ng + g]);
#undef RT_Q4_GSTEP
        }
        float h[4];
        rt_avx512_hsum4_store_ps(c0, c1, c2, c3, h);
        for (int c = 0; c < 4; ++c) t->out[ni + c] = rt_q4_finish_f32(h[c], t->a, w0 + c * hk, s0 + c * ng, ng, 32);
        ni += 4;
    }
    for (; ni < n1; ++ni) {
        const uint8_t *wrow = t->qw + ni * hk;
        const float *srow = t->sw + ni * ng;
        __m512 acc = vz;
        for (int64_t g = 0; g < ng; ++g) {
            __m512 ae, ao, we, wo;
            if (g < g_split) { ae = _mm512_load_ps(as + g * 32); ao = _mm512_load_ps(as + g * 32 + 16); }
            else rt_q4_split_a_avx512(t->a + g * 32, &ae, &ao);
            rt_q4_decode_w_avx512(wrow + g * 16, lut, &we, &wo);
            acc = rt_q4_fold_avx512(acc, rt_q4_fma2_avx512(vz, ae, ao, we, wo), srow[g]);
        }
        t->out[ni] = rt_q4_finish_f32(rt_avx512_hsum_ps(acc), t->a, wrow, srow, ng, 32);
    }
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void rt_qgemm_q4_g32_m1_avx512(const RtQgemmTask *t, int64_t n0, int64_t n1) {
    const int64_t k = t->k, ng = k / 32;
    if (t->a_split) { rt_qgemm_q4_g32_m1_split(t, t->a_split, ng, n0, n1); return; }
    _Alignas(64) float sa[1024];
    int64_t ks = k < 1024 ? k : 1024;
    rt_q4_presplit_row_avx512(t->a, sa, ks);
    rt_qgemm_q4_g32_m1_split(t, sa, ks / 32, n0, n1);
}

/* Specialized q4_g32 M >= 2 kernel over [n0, n1). Uses scalar ZMM accumulators (zero stack arrays,
 * zero ZMM spills at -O2) and thread-local pre-split A in L1D so every weight column is decoded
 * once across up to 4 rows (4x4, 3x4, 2x4, 1x4 tiles). Bit-identical to canonical q4 reduction. */
static inline void rt_q4_g32_tile4x4_split_avx512(const RtQgemmTask *t, const float *as_rows,
                                                  int64_t mi, int64_t ni, int64_t ng, int64_t hk) {
    const int64_t n = t->n, k = t->k;
    const __m512 lut = rt_q4_lut_avx512(), vz = _mm512_setzero_ps();
    const uint8_t *w0 = t->qw + ni * hk;
    const float *s0 = t->sw + ni * ng;
    const float *a0 = as_rows + (mi + 0) * k, *a1 = a0 + k, *a2 = a1 + k, *a3 = a2 + k;
    __m512 c00 = vz, c01 = vz, c02 = vz, c03 = vz;
    __m512 c10 = vz, c11 = vz, c12 = vz, c13 = vz;
    __m512 c20 = vz, c21 = vz, c22 = vz, c23 = vz;
    __m512 c30 = vz, c31 = vz, c32 = vz, c33 = vz;
    /* Load pre-split ae/ao from L1D per column so only 25 ZMMs are live (0 spills at -O2). */
    for (int64_t g = 0; g < ng; ++g) {
        int64_t aj = g * 32, wj = g * 16;
        __m512 we, wo, vs, ae, ao;
        rt_q4_decode_w_avx512(w0 + 0 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[0 * ng + g]);
        ae = _mm512_load_ps(a0 + aj); ao = _mm512_load_ps(a0 + aj + 16); c00 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c00);
        ae = _mm512_load_ps(a1 + aj); ao = _mm512_load_ps(a1 + aj + 16); c10 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c10);
        ae = _mm512_load_ps(a2 + aj); ao = _mm512_load_ps(a2 + aj + 16); c20 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c20);
        ae = _mm512_load_ps(a3 + aj); ao = _mm512_load_ps(a3 + aj + 16); c30 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c30);

        rt_q4_decode_w_avx512(w0 + 1 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[1 * ng + g]);
        ae = _mm512_load_ps(a0 + aj); ao = _mm512_load_ps(a0 + aj + 16); c01 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c01);
        ae = _mm512_load_ps(a1 + aj); ao = _mm512_load_ps(a1 + aj + 16); c11 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c11);
        ae = _mm512_load_ps(a2 + aj); ao = _mm512_load_ps(a2 + aj + 16); c21 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c21);
        ae = _mm512_load_ps(a3 + aj); ao = _mm512_load_ps(a3 + aj + 16); c31 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c31);

        rt_q4_decode_w_avx512(w0 + 2 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[2 * ng + g]);
        ae = _mm512_load_ps(a0 + aj); ao = _mm512_load_ps(a0 + aj + 16); c02 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c02);
        ae = _mm512_load_ps(a1 + aj); ao = _mm512_load_ps(a1 + aj + 16); c12 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c12);
        ae = _mm512_load_ps(a2 + aj); ao = _mm512_load_ps(a2 + aj + 16); c22 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c22);
        ae = _mm512_load_ps(a3 + aj); ao = _mm512_load_ps(a3 + aj + 16); c32 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c32);

        rt_q4_decode_w_avx512(w0 + 3 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[3 * ng + g]);
        ae = _mm512_load_ps(a0 + aj); ao = _mm512_load_ps(a0 + aj + 16); c03 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c03);
        ae = _mm512_load_ps(a1 + aj); ao = _mm512_load_ps(a1 + aj + 16); c13 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c13);
        ae = _mm512_load_ps(a2 + aj); ao = _mm512_load_ps(a2 + aj + 16); c23 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c23);
        ae = _mm512_load_ps(a3 + aj); ao = _mm512_load_ps(a3 + aj + 16); c33 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c33);
    }
    float h0[4], h1[4], h2[4], h3[4];
    rt_avx512_hsum4_store_ps(c00, c01, c02, c03, h0);
    rt_avx512_hsum4_store_ps(c10, c11, c12, c13, h1);
    rt_avx512_hsum4_store_ps(c20, c21, c22, c23, h2);
    rt_avx512_hsum4_store_ps(c30, c31, c32, c33, h3);
    const float *ar0 = t->a + (mi + 0) * k, *ar1 = ar0 + k, *ar2 = ar1 + k, *ar3 = ar2 + k;
    float *o0 = t->out + (mi + 0) * n + ni, *o1 = o0 + n, *o2 = o1 + n, *o3 = o2 + n;
    for (int c = 0; c < 4; ++c) {
        o0[c] = rt_q4_finish_f32(h0[c], ar0, w0 + c * hk, s0 + c * ng, ng, 32);
        o1[c] = rt_q4_finish_f32(h1[c], ar1, w0 + c * hk, s0 + c * ng, ng, 32);
        o2[c] = rt_q4_finish_f32(h2[c], ar2, w0 + c * hk, s0 + c * ng, ng, 32);
        o3[c] = rt_q4_finish_f32(h3[c], ar3, w0 + c * hk, s0 + c * ng, ng, 32);
    }
}

static inline void rt_q4_g32_tile4x2_unsplit_avx512(const RtQgemmTask *t,
                                                    int64_t mi, int64_t ni, int64_t ng, int64_t hk) {
    const int64_t n = t->n, k = t->k;
    const __m512 lut = rt_q4_lut_avx512(), vz = _mm512_setzero_ps();
    const float *ar0 = t->a + (mi + 0) * k, *ar1 = ar0 + k, *ar2 = ar1 + k, *ar3 = ar2 + k;
    for (int pair = 0; pair < 2; ++pair) {
        int64_t noff = ni + pair * 2;
        const uint8_t *wa = t->qw + (noff + 0) * hk, *wb = wa + hk;
        const float *sa = t->sw + (noff + 0) * ng, *sb = sa + ng;
        __m512 c0a = vz, c0b = vz, c1a = vz, c1b = vz, c2a = vz, c2b = vz, c3a = vz, c3b = vz;
        for (int64_t g = 0; g < ng; ++g) {
            int64_t aj = g * 32, wj = g * 16;
            __m512 ae0, ao0, ae1, ao1, ae2, ao2, ae3, ao3, we, wo, vs;
            rt_q4_split_a_avx512(ar0 + aj, &ae0, &ao0);
            rt_q4_split_a_avx512(ar1 + aj, &ae1, &ao1);
            rt_q4_split_a_avx512(ar2 + aj, &ae2, &ao2);
            rt_q4_split_a_avx512(ar3 + aj, &ae3, &ao3);
            rt_q4_decode_w_avx512(wa + wj, lut, &we, &wo); vs = _mm512_set1_ps(sa[g]);
            c0a = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae0, ao0, we, wo), vs, c0a);
            c1a = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae1, ao1, we, wo), vs, c1a);
            c2a = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae2, ao2, we, wo), vs, c2a);
            c3a = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae3, ao3, we, wo), vs, c3a);
            rt_q4_decode_w_avx512(wb + wj, lut, &we, &wo); vs = _mm512_set1_ps(sb[g]);
            c0b = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae0, ao0, we, wo), vs, c0b);
            c1b = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae1, ao1, we, wo), vs, c1b);
            c2b = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae2, ao2, we, wo), vs, c2b);
            c3b = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae3, ao3, we, wo), vs, c3b);
        }
        float ha[4], hb[4];
        rt_avx512_hsum4_store_ps(c0a, c1a, c2a, c3a, ha);
        rt_avx512_hsum4_store_ps(c0b, c1b, c2b, c3b, hb);
        t->out[(mi + 0) * n + noff + 0] = rt_q4_finish_f32(ha[0], ar0, wa, sa, ng, 32);
        t->out[(mi + 0) * n + noff + 1] = rt_q4_finish_f32(hb[0], ar0, wb, sb, ng, 32);
        t->out[(mi + 1) * n + noff + 0] = rt_q4_finish_f32(ha[1], ar1, wa, sa, ng, 32);
        t->out[(mi + 1) * n + noff + 1] = rt_q4_finish_f32(hb[1], ar1, wb, sb, ng, 32);
        t->out[(mi + 2) * n + noff + 0] = rt_q4_finish_f32(ha[2], ar2, wa, sa, ng, 32);
        t->out[(mi + 2) * n + noff + 1] = rt_q4_finish_f32(hb[2], ar2, wb, sb, ng, 32);
        t->out[(mi + 3) * n + noff + 0] = rt_q4_finish_f32(ha[3], ar3, wa, sa, ng, 32);
        t->out[(mi + 3) * n + noff + 1] = rt_q4_finish_f32(hb[3], ar3, wb, sb, ng, 32);
    }
}

static inline void rt_q4_g32_tile2x4_avx512(const RtQgemmTask *t, const float *as_rows, bool has_split,
                                            int64_t mi, int64_t ni, int64_t ng, int64_t hk) {
    const int64_t n = t->n, k = t->k;
    const __m512 lut = rt_q4_lut_avx512(), vz = _mm512_setzero_ps();
    const uint8_t *w0 = t->qw + ni * hk;
    const float *s0 = t->sw + ni * ng;
    const float *ar0 = t->a + (mi + 0) * k, *ar1 = ar0 + k;
    __m512 c00 = vz, c01 = vz, c02 = vz, c03 = vz;
    __m512 c10 = vz, c11 = vz, c12 = vz, c13 = vz;
    for (int64_t g = 0; g < ng; ++g) {
        int64_t aj = g * 32, wj = g * 16;
        __m512 ae0, ao0, ae1, ao1, we, wo, vs;
        if (has_split) {
            ae0 = _mm512_load_ps(as_rows + (mi + 0) * k + aj); ao0 = _mm512_load_ps(as_rows + (mi + 0) * k + aj + 16);
            ae1 = _mm512_load_ps(as_rows + (mi + 1) * k + aj); ao1 = _mm512_load_ps(as_rows + (mi + 1) * k + aj + 16);
        } else {
            rt_q4_split_a_avx512(ar0 + aj, &ae0, &ao0);
            rt_q4_split_a_avx512(ar1 + aj, &ae1, &ao1);
        }
        rt_q4_decode_w_avx512(w0 + 0 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[0 * ng + g]);
        c00 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae0, ao0, we, wo), vs, c00);
        c10 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae1, ao1, we, wo), vs, c10);
        rt_q4_decode_w_avx512(w0 + 1 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[1 * ng + g]);
        c01 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae0, ao0, we, wo), vs, c01);
        c11 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae1, ao1, we, wo), vs, c11);
        rt_q4_decode_w_avx512(w0 + 2 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[2 * ng + g]);
        c02 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae0, ao0, we, wo), vs, c02);
        c12 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae1, ao1, we, wo), vs, c12);
        rt_q4_decode_w_avx512(w0 + 3 * hk + wj, lut, &we, &wo); vs = _mm512_set1_ps(s0[3 * ng + g]);
        c03 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae0, ao0, we, wo), vs, c03);
        c13 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae1, ao1, we, wo), vs, c13);
    }
    float h0[4], h1[4];
    rt_avx512_hsum4_store_ps(c00, c01, c02, c03, h0);
    rt_avx512_hsum4_store_ps(c10, c11, c12, c13, h1);
    float *o0 = t->out + (mi + 0) * n + ni, *o1 = o0 + n;
    for (int c = 0; c < 4; ++c) {
        o0[c] = rt_q4_finish_f32(h0[c], ar0, w0 + c * hk, s0 + c * ng, ng, 32);
        o1[c] = rt_q4_finish_f32(h1[c], ar1, w0 + c * hk, s0 + c * ng, ng, 32);
    }
}

static inline void rt_q4_g32_tile1x4_avx512(const RtQgemmTask *t, const float *as_rows, bool has_split,
                                            int64_t mi, int64_t ni, int64_t ng, int64_t hk) {
    const int64_t n = t->n, k = t->k;
    const __m512 lut = rt_q4_lut_avx512(), vz = _mm512_setzero_ps();
    const uint8_t *w0 = t->qw + ni * hk;
    const float *s0 = t->sw + ni * ng;
    const float *ar0 = t->a + mi * k;
    __m512 c0 = vz, c1 = vz, c2 = vz, c3 = vz;
    for (int64_t g = 0; g < ng; ++g) {
        int64_t aj = g * 32, wj = g * 16;
        __m512 ae, ao, we, wo;
        if (has_split) {
            ae = _mm512_load_ps(as_rows + mi * k + aj); ao = _mm512_load_ps(as_rows + mi * k + aj + 16);
        } else {
            rt_q4_split_a_avx512(ar0 + aj, &ae, &ao);
        }
        rt_q4_decode_w_avx512(w0 + 0 * hk + wj, lut, &we, &wo); c0 = rt_q4_fold_avx512(c0, rt_q4_fma2_avx512(vz, ae, ao, we, wo), s0[0 * ng + g]);
        rt_q4_decode_w_avx512(w0 + 1 * hk + wj, lut, &we, &wo); c1 = rt_q4_fold_avx512(c1, rt_q4_fma2_avx512(vz, ae, ao, we, wo), s0[1 * ng + g]);
        rt_q4_decode_w_avx512(w0 + 2 * hk + wj, lut, &we, &wo); c2 = rt_q4_fold_avx512(c2, rt_q4_fma2_avx512(vz, ae, ao, we, wo), s0[2 * ng + g]);
        rt_q4_decode_w_avx512(w0 + 3 * hk + wj, lut, &we, &wo); c3 = rt_q4_fold_avx512(c3, rt_q4_fma2_avx512(vz, ae, ao, we, wo), s0[3 * ng + g]);
    }
    float h[4];
    rt_avx512_hsum4_store_ps(c0, c1, c2, c3, h);
    float *o0 = t->out + mi * n + ni;
    for (int c = 0; c < 4; ++c) o0[c] = rt_q4_finish_f32(h[c], ar0, w0 + c * hk, s0 + c * ng, ng, 32);
}

#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void rt_qgemm_q4_g32_mgt1_avx512(const RtQgemmTask *t, int64_t n0, int64_t n1) {
    const int64_t m = t->m, n = t->n, k = t->k, ng = k / 32, hk = k / 2;
    const __m512 lut = rt_q4_lut_avx512(), vz = _mm512_setzero_ps();
    _Alignas(64) float stack_a[4096];
    float *heap_a = NULL;
    const float *as_rows = NULL;
    bool has_split = false;
    int64_t mk = m * k;
    if (mk <= 4096) {
        for (int64_t mi = 0; mi < m; ++mi)
            rt_q4_presplit_row_avx512(t->a + mi * k, stack_a + mi * k, k);
        as_rows = stack_a;
        has_split = true;
    } else if (mk <= 65536 && (n1 - n0) >= 16) {
        if (posix_memalign((void **)&heap_a, 64, (size_t)mk * sizeof(float)) == 0 && heap_a) {
            for (int64_t mi = 0; mi < m; ++mi)
                rt_q4_presplit_row_avx512(t->a + mi * k, heap_a + mi * k, k);
            as_rows = heap_a;
            has_split = true;
        }
    }

    int64_t ni = n0;
    for (; ni + 4 <= n1; ni += 4) {
        int64_t mi = 0;
        if (has_split) {
            for (; mi + 4 <= m; mi += 4) rt_q4_g32_tile4x4_split_avx512(t, as_rows, mi, ni, ng, hk);
        } else {
            for (; mi + 4 <= m; mi += 4) rt_q4_g32_tile4x2_unsplit_avx512(t, mi, ni, ng, hk);
        }
        if (mi + 2 <= m) {
            rt_q4_g32_tile2x4_avx512(t, as_rows, has_split, mi, ni, ng, hk);
            mi += 2;
        }
        if (mi < m) {
            rt_q4_g32_tile1x4_avx512(t, as_rows, has_split, mi, ni, ng, hk);
        }
    }
    for (; ni < n1; ++ni) {
        const uint8_t *wrow = t->qw + ni * hk;
        const float *srow = t->sw + ni * ng;
        int64_t mi = 0;
        for (; mi + 4 <= m; mi += 4) {
            const float *ar0 = t->a + (mi + 0) * k, *ar1 = ar0 + k, *ar2 = ar1 + k, *ar3 = ar2 + k;
            __m512 c0 = vz, c1 = vz, c2 = vz, c3 = vz;
            for (int64_t g = 0; g < ng; ++g) {
                int64_t aj = g * 32;
                __m512 we, wo, ae, ao;
                rt_q4_decode_w_avx512(wrow + g * 16, lut, &we, &wo);
                __m512 vs = _mm512_set1_ps(srow[g]);
                if (has_split) {
                    c0 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, _mm512_load_ps(as_rows + (mi + 0) * k + aj),
                                                           _mm512_load_ps(as_rows + (mi + 0) * k + aj + 16), we, wo), vs, c0);
                    c1 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, _mm512_load_ps(as_rows + (mi + 1) * k + aj),
                                                           _mm512_load_ps(as_rows + (mi + 1) * k + aj + 16), we, wo), vs, c1);
                    c2 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, _mm512_load_ps(as_rows + (mi + 2) * k + aj),
                                                           _mm512_load_ps(as_rows + (mi + 2) * k + aj + 16), we, wo), vs, c2);
                    c3 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, _mm512_load_ps(as_rows + (mi + 3) * k + aj),
                                                           _mm512_load_ps(as_rows + (mi + 3) * k + aj + 16), we, wo), vs, c3);
                } else {
                    rt_q4_split_a_avx512(ar0 + aj, &ae, &ao); c0 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c0);
                    rt_q4_split_a_avx512(ar1 + aj, &ae, &ao); c1 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c1);
                    rt_q4_split_a_avx512(ar2 + aj, &ae, &ao); c2 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c2);
                    rt_q4_split_a_avx512(ar3 + aj, &ae, &ao); c3 = _mm512_fmadd_ps(rt_q4_fma2_avx512(vz, ae, ao, we, wo), vs, c3);
                }
            }
            float h[4];
            rt_avx512_hsum4_store_ps(c0, c1, c2, c3, h);
            t->out[(mi + 0) * n + ni] = rt_q4_finish_f32(h[0], ar0, wrow, srow, ng, 32);
            t->out[(mi + 1) * n + ni] = rt_q4_finish_f32(h[1], ar1, wrow, srow, ng, 32);
            t->out[(mi + 2) * n + ni] = rt_q4_finish_f32(h[2], ar2, wrow, srow, ng, 32);
            t->out[(mi + 3) * n + ni] = rt_q4_finish_f32(h[3], ar3, wrow, srow, ng, 32);
        }
        for (; mi < m; ++mi) {
            const float *arow = t->a + mi * k;
            t->out[mi * n + ni] = rt_q4_finish_f32(rt_q4_dot_canon_avx512(arow, wrow, srow, ng, 32),
                                                   arow, wrow, srow, ng, 32);
        }
    }
    free(heap_a);
}
#endif

static void rt_qgemm_nrange(RtQgemmTask *t, int64_t n0, int64_t n1) {
    int64_t m = t->m;
    int64_t n = t->n;
    int64_t k = t->k;
    RtQgemmImpl impl = t->impl;

    if (t->mode == RT_QUANT_Q8_0) {
        const int8_t *wi = (const int8_t *)t->qw;
#if defined(__AVX512F__)
        if (impl == RT_QGEMM_IMPL_AVX512) {
            if (m == 1) {
                rt_qgemm_q8_m1_avx512(t->a, wi, t->sw, t->out, k, n0, n1, impl);
                return;
            }
            int64_t ni = n0;
            for (; ni + 4 <= n1; ni += 4) {
                const int8_t *w0 = wi + (ni + 0) * k;
                const int8_t *w1 = wi + (ni + 1) * k;
                const int8_t *w2 = wi + (ni + 2) * k;
                const int8_t *w3 = wi + (ni + 3) * k;
                float sw0 = t->sw[ni + 0];
                float sw1 = t->sw[ni + 1];
                float sw2 = t->sw[ni + 2];
                float sw3 = t->sw[ni + 3];
                int64_t mi = 0;
                for (; mi + 6 <= m; mi += 6)
                    rt_qgemm_q8_6x4_avx512(t, w0, w1, w2, w3, mi, ni);
                for (; mi + 4 <= m; mi += 4) {
                    const float *ar0 = t->a + (mi + 0) * k;
                    const float *ar1 = t->a + (mi + 1) * k;
                    const float *ar2 = t->a + (mi + 2) * k;
                    const float *ar3 = t->a + (mi + 3) * k;
                    __m512 c00 = _mm512_setzero_ps(), c01 = _mm512_setzero_ps(), c02 = _mm512_setzero_ps(), c03 = _mm512_setzero_ps();
                    __m512 c10 = _mm512_setzero_ps(), c11 = _mm512_setzero_ps(), c12 = _mm512_setzero_ps(), c13 = _mm512_setzero_ps();
                    __m512 c20 = _mm512_setzero_ps(), c21 = _mm512_setzero_ps(), c22 = _mm512_setzero_ps(), c23 = _mm512_setzero_ps();
                    __m512 c30 = _mm512_setzero_ps(), c31 = _mm512_setzero_ps(), c32 = _mm512_setzero_ps(), c33 = _mm512_setzero_ps();
                    int64_t j = 0;
                    for (; j + 16 <= k; j += 16) {
                        __m512 va0 = _mm512_loadu_ps(ar0 + j);
                        __m512 va1 = _mm512_loadu_ps(ar1 + j);
                        __m512 va2 = _mm512_loadu_ps(ar2 + j);
                        __m512 va3 = _mm512_loadu_ps(ar3 + j);
                        __m512 vw0 = _mm512_cvtepi32_ps(_mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *)(const void *)(w0 + j))));
                        c00 = _mm512_fmadd_ps(va0, vw0, c00);
                        c10 = _mm512_fmadd_ps(va1, vw0, c10);
                        c20 = _mm512_fmadd_ps(va2, vw0, c20);
                        c30 = _mm512_fmadd_ps(va3, vw0, c30);
                        __m512 vw1 = _mm512_cvtepi32_ps(_mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *)(const void *)(w1 + j))));
                        c01 = _mm512_fmadd_ps(va0, vw1, c01);
                        c11 = _mm512_fmadd_ps(va1, vw1, c11);
                        c21 = _mm512_fmadd_ps(va2, vw1, c21);
                        c31 = _mm512_fmadd_ps(va3, vw1, c31);
                        __m512 vw2 = _mm512_cvtepi32_ps(_mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *)(const void *)(w2 + j))));
                        c02 = _mm512_fmadd_ps(va0, vw2, c02);
                        c12 = _mm512_fmadd_ps(va1, vw2, c12);
                        c22 = _mm512_fmadd_ps(va2, vw2, c22);
                        c32 = _mm512_fmadd_ps(va3, vw2, c32);
                        __m512 vw3 = _mm512_cvtepi32_ps(_mm512_cvtepi8_epi32(_mm_loadu_si128((const __m128i *)(const void *)(w3 + j))));
                        c03 = _mm512_fmadd_ps(va0, vw3, c03);
                        c13 = _mm512_fmadd_ps(va1, vw3, c13);
                        c23 = _mm512_fmadd_ps(va2, vw3, c23);
                        c33 = _mm512_fmadd_ps(va3, vw3, c33);
                    }
                    float r0[4], r1[4], r2[4], r3[4];
                    rt_avx512_hsum4_store_ps(c00, c01, c02, c03, r0);
                    rt_avx512_hsum4_store_ps(c10, c11, c12, c13, r1);
                    rt_avx512_hsum4_store_ps(c20, c21, c22, c23, r2);
                    rt_avx512_hsum4_store_ps(c30, c31, c32, c33, r3);
                    for (; j < k; ++j) {
                        float fw0 = (float)w0[j], fw1 = (float)w1[j], fw2 = (float)w2[j], fw3 = (float)w3[j];
                        float a0 = ar0[j], a1 = ar1[j], a2 = ar2[j], a3 = ar3[j];
                        r0[0] = fmaf(a0, fw0, r0[0]); r0[1] = fmaf(a0, fw1, r0[1]); r0[2] = fmaf(a0, fw2, r0[2]); r0[3] = fmaf(a0, fw3, r0[3]);
                        r1[0] = fmaf(a1, fw0, r1[0]); r1[1] = fmaf(a1, fw1, r1[1]); r1[2] = fmaf(a1, fw2, r1[2]); r1[3] = fmaf(a1, fw3, r1[3]);
                        r2[0] = fmaf(a2, fw0, r2[0]); r2[1] = fmaf(a2, fw1, r2[1]); r2[2] = fmaf(a2, fw2, r2[2]); r2[3] = fmaf(a2, fw3, r2[3]);
                        r3[0] = fmaf(a3, fw0, r3[0]); r3[1] = fmaf(a3, fw1, r3[1]); r3[2] = fmaf(a3, fw2, r3[2]); r3[3] = fmaf(a3, fw3, r3[3]);
                    }
                    float *o0 = t->out + (mi + 0) * n + ni;
                    float *o1 = t->out + (mi + 1) * n + ni;
                    float *o2 = t->out + (mi + 2) * n + ni;
                    float *o3 = t->out + (mi + 3) * n + ni;
                    o0[0] = rt_scale_q8_dot(r0[0], sw0, ar0, w0, k);
                    o0[1] = rt_scale_q8_dot(r0[1], sw1, ar0, w1, k);
                    o0[2] = rt_scale_q8_dot(r0[2], sw2, ar0, w2, k);
                    o0[3] = rt_scale_q8_dot(r0[3], sw3, ar0, w3, k);
                    o1[0] = rt_scale_q8_dot(r1[0], sw0, ar1, w0, k);
                    o1[1] = rt_scale_q8_dot(r1[1], sw1, ar1, w1, k);
                    o1[2] = rt_scale_q8_dot(r1[2], sw2, ar1, w2, k);
                    o1[3] = rt_scale_q8_dot(r1[3], sw3, ar1, w3, k);
                    o2[0] = rt_scale_q8_dot(r2[0], sw0, ar2, w0, k);
                    o2[1] = rt_scale_q8_dot(r2[1], sw1, ar2, w1, k);
                    o2[2] = rt_scale_q8_dot(r2[2], sw2, ar2, w2, k);
                    o2[3] = rt_scale_q8_dot(r2[3], sw3, ar2, w3, k);
                    o3[0] = rt_scale_q8_dot(r3[0], sw0, ar3, w0, k);
                    o3[1] = rt_scale_q8_dot(r3[1], sw1, ar3, w1, k);
                    o3[2] = rt_scale_q8_dot(r3[2], sw2, ar3, w2, k);
                    o3[3] = rt_scale_q8_dot(r3[3], sw3, ar3, w3, k);
                }
                /* Short dots do not amortize the two-row tile's setup and reduction. */
                if (k >= 512 && m - mi >= 2) {
                    rt_qgemm_q8_pair(t, w0, w1, w2, w3, mi, ni);
                    mi += 2;
                }
                for (; mi < m; ++mi) {
                    /* Leftover rows use the same single-accumulator tree as the 4x4 microkernel
                     * above and rt_dot_q8_f32_row, so a row's bits never depend on m % 4. */
                    const float *arow = t->a + mi * k;
                    float *crow = t->out + mi * n + ni;
                    __m512 s0 = _mm512_setzero_ps(), s1 = _mm512_setzero_ps();
                    __m512 s2 = _mm512_setzero_ps(), s3 = _mm512_setzero_ps();
                    int64_t j = 0;
                    for (; j + 16 <= k; j += 16) {
                        if ((j & 31) == 0 && k - j > 256) {
                            _mm_prefetch((const char *)(w0 + j + 256), _MM_HINT_T0);
                            _mm_prefetch((const char *)(w1 + j + 256), _MM_HINT_T0);
                            _mm_prefetch((const char *)(w2 + j + 256), _MM_HINT_T0);
                            _mm_prefetch((const char *)(w3 + j + 256), _MM_HINT_T0);
                        }
                        __m512 va = _mm512_loadu_ps(arow + j);
                        s0 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w0 + j), s0);
                        s1 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w1 + j), s1);
                        s2 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w2 + j), s2);
                        s3 = _mm512_fmadd_ps(va, rt_q8_w16_ps(w3 + j), s3);
                    }
                    float r[4];
                    rt_avx512_hsum4_store_ps(s0, s1, s2, s3, r);
                    for (; j < k; ++j) {
                        float av = arow[j];
                        r[0] = fmaf(av, (float)w0[j], r[0]);
                        r[1] = fmaf(av, (float)w1[j], r[1]);
                        r[2] = fmaf(av, (float)w2[j], r[2]);
                        r[3] = fmaf(av, (float)w3[j], r[3]);
                    }
                    crow[0] = rt_scale_q8_dot(r[0], sw0, arow, w0, k);
                    crow[1] = rt_scale_q8_dot(r[1], sw1, arow, w1, k);
                    crow[2] = rt_scale_q8_dot(r[2], sw2, arow, w2, k);
                    crow[3] = rt_scale_q8_dot(r[3], sw3, arow, w3, k);
                }
            }
            for (; ni < n1; ++ni) {
                for (int64_t mi = 0; mi < m; ++mi) {
                    const float *arow = t->a + mi * k;
                    const int8_t *wrow = wi + ni * k;
                    float dot = rt_dot_q8_f32_row(arow, wrow, k, impl);
                    t->out[mi * n + ni] = rt_scale_q8_dot(dot, t->sw[ni], arow, wrow, k);
                }
            }
            return;
        }
#endif
        for (int64_t mi = 0; mi < m; ++mi) {
            const float *arow = t->a + mi * k;
            float *crow = t->out + mi * n;
            for (int64_t ni = n0; ni < n1; ++ni) {
                const int8_t *wrow = wi + ni * k;
                float dot = rt_dot_q8_f32_row(arow, wrow, k, impl);
                crow[ni] = rt_scale_q8_dot(dot, t->sw[ni], arow, wrow, k);
            }
        }
    } else if (t->mode == RT_QUANT_Q8_VNNI) {
        const int8_t *wi = (const int8_t *)t->qw;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
        if (impl == RT_QGEMM_IMPL_AVX512) {
            const int64_t CHUNK = 16384;
            const __m512i flip = _mm512_set1_epi8((char)0x80);
            if (m == 1) {
                float *crow = t->out;
                if (t->a_zero[0]) {
                    for (int64_t ni = n0; ni < n1; ++ni) crow[ni] = 0.0f;
                    return;
                }
                rt_qgemm_vnni_m1_avx512(t->a_s8, t->a_sum[0], wi, t->sw, crow, k, n0, n1, (double)t->a_scales[0]);
                return;
            }

            if (m >= 4 && k <= CHUNK) {
                rt_qgemm_vnni_panel_range_avx512(t, 0, m, n0, n1);
                return;
            }
            if (rt_qgemm_vnni_small_avx512(t, n0, n1)) return;

            /* General M >= 2 path (M > 32, K > 16384, or mixed zero rows): uses precomputed a_s8
             * and a_sum (zero w_sum pass over W!), chunked by 16384 with reduce8_epi32. */
            const int64_t ks = t->a_k_stride;
            int64_t ni = n0;
            for (; ni + 4 <= n1; ni += 4) {
                const int8_t *w0 = wi + (ni + 0) * k;
                const int8_t *w1 = w0 + k, *w2 = w1 + k, *w3 = w2 + k;
                double sw0 = (double)t->sw[ni + 0];
                double sw1 = (double)t->sw[ni + 1];
                double sw2 = (double)t->sw[ni + 2];
                double sw3 = (double)t->sw[ni + 3];
                int64_t mi = 0;
                for (; mi + 4 <= m; mi += 4) {
                    if (t->a_zero[mi + 0] || t->a_zero[mi + 1] || t->a_zero[mi + 2] || t->a_zero[mi + 3]) {
                        for (int64_t r = 0; r < 4; ++r) {
                            float *crow = t->out + (mi + r) * n + ni;
                            if (t->a_zero[mi + r]) {
                                crow[0] = 0.0f; crow[1] = 0.0f; crow[2] = 0.0f; crow[3] = 0.0f;
                                continue;
                            }
                            const int8_t *as8 = t->a_s8 + (mi + r) * ks;
                            int64_t b128 = 128LL * t->a_sum[mi + r];
                            double as = (double)t->a_scales[mi + r];
                            int64_t d[4] = {0, 0, 0, 0};
                            for (int64_t k0 = 0; k0 < k; k0 += CHUNK) {
                                int64_t k1 = (k - k0 < CHUNK) ? k : (k0 + CHUNK);
                                __m512i a0 = _mm512_setzero_si512(), a1 = _mm512_setzero_si512();
                                __m512i a2 = _mm512_setzero_si512(), a3 = _mm512_setzero_si512();
                                int64_t j = k0;
                                for (; j + 64 <= k1; j += 64) {
                                    __m512i va = _mm512_loadu_si512((const void *)(as8 + j));
                                    a0 = _mm512_dpbusd_epi32(a0, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip), va);
                                    a1 = _mm512_dpbusd_epi32(a1, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip), va);
                                    a2 = _mm512_dpbusd_epi32(a2, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip), va);
                                    a3 = _mm512_dpbusd_epi32(a3, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip), va);
                                }
                                if (j < k1) {
                                    __mmask64 mk = ((__mmask64)1 << (k1 - j)) - 1;
                                    __m512i va = _mm512_maskz_loadu_epi8(mk, as8 + j);
                                    a0 = _mm512_dpbusd_epi32(a0, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip), va);
                                    a1 = _mm512_dpbusd_epi32(a1, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip), va);
                                    a2 = _mm512_dpbusd_epi32(a2, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip), va);
                                    a3 = _mm512_dpbusd_epi32(a3, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip), va);
                                }
                                int32_t s[8];
                                __m512i vz = _mm512_setzero_si512();
                                _mm256_storeu_si256((__m256i *)(void *)s, rt_avx512_reduce8_epi32(a0, a1, a2, a3, vz, vz, vz, vz));
                                for (int c = 0; c < 4; ++c) d[c] += (int64_t)s[c];
                            }
                            crow[0] = (float)((double)(d[0] - b128) * as * sw0);
                            crow[1] = (float)((double)(d[1] - b128) * as * sw1);
                            crow[2] = (float)((double)(d[2] - b128) * as * sw2);
                            crow[3] = (float)((double)(d[3] - b128) * as * sw3);
                        }
                        continue;
                    }
                    const int8_t *a0 = t->a_s8 + (mi + 0) * ks;
                    const int8_t *a1 = a0 + ks, *a2 = a1 + ks, *a3 = a2 + ks;
                    int64_t tot[16] = {0};
                    for (int64_t k0 = 0; k0 < k; k0 += CHUNK) {
                        int64_t k1 = (k - k0 < CHUNK) ? k : (k0 + CHUNK);
                        __m512i c00 = _mm512_setzero_si512(), c01 = _mm512_setzero_si512(), c02 = _mm512_setzero_si512(), c03 = _mm512_setzero_si512();
                        __m512i c10 = _mm512_setzero_si512(), c11 = _mm512_setzero_si512(), c12 = _mm512_setzero_si512(), c13 = _mm512_setzero_si512();
                        __m512i c20 = _mm512_setzero_si512(), c21 = _mm512_setzero_si512(), c22 = _mm512_setzero_si512(), c23 = _mm512_setzero_si512();
                        __m512i c30 = _mm512_setzero_si512(), c31 = _mm512_setzero_si512(), c32 = _mm512_setzero_si512(), c33 = _mm512_setzero_si512();
                        int64_t j = k0;
                        for (; j + 64 <= k1; j += 64) {
                            __m512i va0 = _mm512_loadu_si512((const void *)(a0 + j));
                            __m512i va1 = _mm512_loadu_si512((const void *)(a1 + j));
                            __m512i va2 = _mm512_loadu_si512((const void *)(a2 + j));
                            __m512i va3 = _mm512_loadu_si512((const void *)(a3 + j));
                            __m512i vw0 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip);
                            c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1);
                            c20 = _mm512_dpbusd_epi32(c20, vw0, va2); c30 = _mm512_dpbusd_epi32(c30, vw0, va3);
                            __m512i vw1 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip);
                            c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1);
                            c21 = _mm512_dpbusd_epi32(c21, vw1, va2); c31 = _mm512_dpbusd_epi32(c31, vw1, va3);
                            __m512i vw2 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip);
                            c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1);
                            c22 = _mm512_dpbusd_epi32(c22, vw2, va2); c32 = _mm512_dpbusd_epi32(c32, vw2, va3);
                            __m512i vw3 = _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip);
                            c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1);
                            c23 = _mm512_dpbusd_epi32(c23, vw3, va2); c33 = _mm512_dpbusd_epi32(c33, vw3, va3);
                        }
                        if (j < k1) {
                            __mmask64 mk = ((__mmask64)1 << (k1 - j)) - 1;
                            __m512i va0 = _mm512_maskz_loadu_epi8(mk, a0 + j);
                            __m512i va1 = _mm512_maskz_loadu_epi8(mk, a1 + j);
                            __m512i va2 = _mm512_maskz_loadu_epi8(mk, a2 + j);
                            __m512i va3 = _mm512_maskz_loadu_epi8(mk, a3 + j);
                            __m512i vw0 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip);
                            c00 = _mm512_dpbusd_epi32(c00, vw0, va0); c10 = _mm512_dpbusd_epi32(c10, vw0, va1);
                            c20 = _mm512_dpbusd_epi32(c20, vw0, va2); c30 = _mm512_dpbusd_epi32(c30, vw0, va3);
                            __m512i vw1 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip);
                            c01 = _mm512_dpbusd_epi32(c01, vw1, va0); c11 = _mm512_dpbusd_epi32(c11, vw1, va1);
                            c21 = _mm512_dpbusd_epi32(c21, vw1, va2); c31 = _mm512_dpbusd_epi32(c31, vw1, va3);
                            __m512i vw2 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip);
                            c02 = _mm512_dpbusd_epi32(c02, vw2, va0); c12 = _mm512_dpbusd_epi32(c12, vw2, va1);
                            c22 = _mm512_dpbusd_epi32(c22, vw2, va2); c32 = _mm512_dpbusd_epi32(c32, vw2, va3);
                            __m512i vw3 = _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip);
                            c03 = _mm512_dpbusd_epi32(c03, vw3, va0); c13 = _mm512_dpbusd_epi32(c13, vw3, va1);
                            c23 = _mm512_dpbusd_epi32(c23, vw3, va2); c33 = _mm512_dpbusd_epi32(c33, vw3, va3);
                        }
                        int32_t s[16];
                        _mm256_storeu_si256((__m256i *)(void *)(s + 0), rt_avx512_reduce8_epi32(c00, c01, c02, c03, c10, c11, c12, c13));
                        _mm256_storeu_si256((__m256i *)(void *)(s + 8), rt_avx512_reduce8_epi32(c20, c21, c22, c23, c30, c31, c32, c33));
                        for (int idx = 0; idx < 16; ++idx) tot[idx] += (int64_t)s[idx];
                    }
                    for (int r = 0; r < 4; ++r) {
                        int64_t b128 = 128LL * t->a_sum[mi + r];
                        double as = (double)t->a_scales[mi + r];
                        float *o = t->out + (mi + r) * n + ni;
                        o[0] = (float)((double)(tot[r * 4 + 0] - b128) * as * sw0);
                        o[1] = (float)((double)(tot[r * 4 + 1] - b128) * as * sw1);
                        o[2] = (float)((double)(tot[r * 4 + 2] - b128) * as * sw2);
                        o[3] = (float)((double)(tot[r * 4 + 3] - b128) * as * sw3);
                    }
                }
                for (; mi < m; ++mi) {
                    float *crow = t->out + mi * n + ni;
                    if (t->a_zero[mi]) {
                        crow[0] = 0.0f; crow[1] = 0.0f; crow[2] = 0.0f; crow[3] = 0.0f;
                        continue;
                    }
                    const int8_t *as8 = t->a_s8 + mi * ks;
                    int64_t b128 = 128LL * t->a_sum[mi];
                    double as = (double)t->a_scales[mi];
                    int64_t d[4] = {0, 0, 0, 0};
                    for (int64_t k0 = 0; k0 < k; k0 += CHUNK) {
                        int64_t k1 = (k - k0 < CHUNK) ? k : (k0 + CHUNK);
                        __m512i a0 = _mm512_setzero_si512(), a1 = _mm512_setzero_si512();
                        __m512i a2 = _mm512_setzero_si512(), a3 = _mm512_setzero_si512();
                        int64_t j = k0;
                        for (; j + 64 <= k1; j += 64) {
                            __m512i va = _mm512_loadu_si512((const void *)(as8 + j));
                            a0 = _mm512_dpbusd_epi32(a0, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w0 + j)), flip), va);
                            a1 = _mm512_dpbusd_epi32(a1, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w1 + j)), flip), va);
                            a2 = _mm512_dpbusd_epi32(a2, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w2 + j)), flip), va);
                            a3 = _mm512_dpbusd_epi32(a3, _mm512_xor_si512(_mm512_loadu_si512((const void *)(w3 + j)), flip), va);
                        }
                        if (j < k1) {
                            __mmask64 mk = ((__mmask64)1 << (k1 - j)) - 1;
                            __m512i va = _mm512_maskz_loadu_epi8(mk, as8 + j);
                            a0 = _mm512_dpbusd_epi32(a0, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w0 + j), flip), va);
                            a1 = _mm512_dpbusd_epi32(a1, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w1 + j), flip), va);
                            a2 = _mm512_dpbusd_epi32(a2, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w2 + j), flip), va);
                            a3 = _mm512_dpbusd_epi32(a3, _mm512_xor_si512(_mm512_maskz_loadu_epi8(mk, w3 + j), flip), va);
                        }
                        int32_t s[8];
                        __m512i vz = _mm512_setzero_si512();
                        _mm256_storeu_si256((__m256i *)(void *)s, rt_avx512_reduce8_epi32(a0, a1, a2, a3, vz, vz, vz, vz));
                        for (int c = 0; c < 4; ++c) d[c] += (int64_t)s[c];
                    }
                    crow[0] = (float)((double)(d[0] - b128) * as * sw0);
                    crow[1] = (float)((double)(d[1] - b128) * as * sw1);
                    crow[2] = (float)((double)(d[2] - b128) * as * sw2);
                    crow[3] = (float)((double)(d[3] - b128) * as * sw3);
                }
            }
            for (; ni < n1; ++ni) {
                const int8_t *w0 = wi + ni * k;
                double sw0 = (double)t->sw[ni];
                for (int64_t mi = 0; mi < m; ++mi) {
                    if (t->a_zero[mi]) {
                        t->out[mi * n + ni] = 0.0f;
                        continue;
                    }
                    int64_t dot = rt_dot_q8_vnni_s8_avx512(t->a_s8 + mi * ks, t->a_sum[mi], w0, k);
                    t->out[mi * n + ni] = (float)((double)dot * (double)t->a_scales[mi] * sw0);
                }
            }
            return;
        }
#endif
        for (int64_t mi = 0; mi < m; ++mi) {
            float *crow = t->out + mi * n;
            if (t->a_zero[mi]) {
                for (int64_t ni = n0; ni < n1; ++ni) crow[ni] = 0.0f;
                continue;
            }
            const uint8_t *au = t->a_u8 + mi * k;
            double as = (double)t->a_scales[mi];
            for (int64_t ni = n0; ni < n1; ++ni) {
                int64_t total_dot = rt_dot_q8_vnni_row(au, wi + ni * k, k, impl);
                crow[ni] = (float)((double)total_dot * as * (double)t->sw[ni]);
            }
        }
    } else {
        int64_t gsz = t->group_size;
        int64_t ng = k / gsz;
        int64_t half_k = k / 2;
        int64_t half_g = gsz / 2;
#if defined(__AVX512F__)
        if (impl == RT_QGEMM_IMPL_AVX512 && (gsz % 32) == 0) {
            if (gsz == 32) {
                if (m == 1) rt_qgemm_q4_g32_m1_avx512(t, n0, n1);
                else        rt_qgemm_q4_g32_mgt1_avx512(t, n0, n1);
                return;
            }
            /* Every tile below (4x4 block, leftover row, leftover column) runs the canonical q4
             * sequence documented at rt_q4_lut_avx512, so no output depends on m, on which column
             * block it lands in, or on the thread split of [n0, n1). */
            const __m512 lut = rt_q4_lut_avx512();
            int64_t ni = n0;
            for (; ni + 4 <= n1; ni += 4) {
                const uint8_t *w0 = t->qw + (ni + 0) * half_k;
                const uint8_t *w1 = t->qw + (ni + 1) * half_k;
                const uint8_t *w2 = t->qw + (ni + 2) * half_k;
                const uint8_t *w3 = t->qw + (ni + 3) * half_k;
                const float *sc0 = t->sw + (ni + 0) * ng;
                const float *sc1 = t->sw + (ni + 1) * ng;
                const float *sc2 = t->sw + (ni + 2) * ng;
                const float *sc3 = t->sw + (ni + 3) * ng;
                int64_t mi = 0;
                for (; mi + 4 <= m; mi += 4) {
                    const float *ar0 = t->a + (mi + 0) * k;
                    const float *ar1 = t->a + (mi + 1) * k;
                    const float *ar2 = t->a + (mi + 2) * k;
                    const float *ar3 = t->a + (mi + 3) * k;
                    /* Column pairs (0,1) and (2,3) keep 8 accumulators + 8 group dots + 8 activation
                     * lanes under 32 ZMMs. */
                    for (int pair = 0; pair < 2; ++pair) {
                        const uint8_t *wa = (pair == 0) ? w0 : w2;
                        const uint8_t *wb = (pair == 0) ? w1 : w3;
                        const float *sa = (pair == 0) ? sc0 : sc2;
                        const float *sb = (pair == 0) ? sc1 : sc3;
                        __m512 c0a = _mm512_setzero_ps(), c0b = _mm512_setzero_ps();
                        __m512 c1a = _mm512_setzero_ps(), c1b = _mm512_setzero_ps();
                        __m512 c2a = _mm512_setzero_ps(), c2b = _mm512_setzero_ps();
                        __m512 c3a = _mm512_setzero_ps(), c3b = _mm512_setzero_ps();
                        for (int64_t g = 0; g < ng; ++g) {
                            __m512 v0a = _mm512_setzero_ps(), v0b = _mm512_setzero_ps();
                            __m512 v1a = _mm512_setzero_ps(), v1b = _mm512_setzero_ps();
                            __m512 v2a = _mm512_setzero_ps(), v2b = _mm512_setzero_ps();
                            __m512 v3a = _mm512_setzero_ps(), v3b = _mm512_setzero_ps();
                            for (int64_t j = 0; j < gsz; j += 32) {
                                int64_t aj = g * gsz + j;
                                int64_t wj = g * half_g + (j >> 1);
                                __m512 ae0, ao0, ae1, ao1, ae2, ao2, ae3, ao3, we, wo;
                                rt_q4_split_a_avx512(ar0 + aj, &ae0, &ao0);
                                rt_q4_split_a_avx512(ar1 + aj, &ae1, &ao1);
                                rt_q4_split_a_avx512(ar2 + aj, &ae2, &ao2);
                                rt_q4_split_a_avx512(ar3 + aj, &ae3, &ao3);
                                rt_q4_decode_w_avx512(wa + wj, lut, &we, &wo);
                                v0a = rt_q4_fma2_avx512(v0a, ae0, ao0, we, wo);
                                v1a = rt_q4_fma2_avx512(v1a, ae1, ao1, we, wo);
                                v2a = rt_q4_fma2_avx512(v2a, ae2, ao2, we, wo);
                                v3a = rt_q4_fma2_avx512(v3a, ae3, ao3, we, wo);
                                rt_q4_decode_w_avx512(wb + wj, lut, &we, &wo);
                                v0b = rt_q4_fma2_avx512(v0b, ae0, ao0, we, wo);
                                v1b = rt_q4_fma2_avx512(v1b, ae1, ao1, we, wo);
                                v2b = rt_q4_fma2_avx512(v2b, ae2, ao2, we, wo);
                                v3b = rt_q4_fma2_avx512(v3b, ae3, ao3, we, wo);
                            }
                            c0a = rt_q4_fold_avx512(c0a, v0a, sa[g]); c0b = rt_q4_fold_avx512(c0b, v0b, sb[g]);
                            c1a = rt_q4_fold_avx512(c1a, v1a, sa[g]); c1b = rt_q4_fold_avx512(c1b, v1b, sb[g]);
                            c2a = rt_q4_fold_avx512(c2a, v2a, sa[g]); c2b = rt_q4_fold_avx512(c2b, v2b, sb[g]);
                            c3a = rt_q4_fold_avx512(c3a, v3a, sa[g]); c3b = rt_q4_fold_avx512(c3b, v3b, sb[g]);
                        }
                        int64_t noff = ni + pair * 2;
                        t->out[(mi + 0) * n + noff + 0] = rt_q4_finish_f32(rt_avx512_hsum_ps(c0a), ar0, wa, sa, ng, gsz);
                        t->out[(mi + 0) * n + noff + 1] = rt_q4_finish_f32(rt_avx512_hsum_ps(c0b), ar0, wb, sb, ng, gsz);
                        t->out[(mi + 1) * n + noff + 0] = rt_q4_finish_f32(rt_avx512_hsum_ps(c1a), ar1, wa, sa, ng, gsz);
                        t->out[(mi + 1) * n + noff + 1] = rt_q4_finish_f32(rt_avx512_hsum_ps(c1b), ar1, wb, sb, ng, gsz);
                        t->out[(mi + 2) * n + noff + 0] = rt_q4_finish_f32(rt_avx512_hsum_ps(c2a), ar2, wa, sa, ng, gsz);
                        t->out[(mi + 2) * n + noff + 1] = rt_q4_finish_f32(rt_avx512_hsum_ps(c2b), ar2, wb, sb, ng, gsz);
                        t->out[(mi + 3) * n + noff + 0] = rt_q4_finish_f32(rt_avx512_hsum_ps(c3a), ar3, wa, sa, ng, gsz);
                        t->out[(mi + 3) * n + noff + 1] = rt_q4_finish_f32(rt_avx512_hsum_ps(c3b), ar3, wb, sb, ng, gsz);
                    }
                }
                for (; mi < m; ++mi) {
                    const float *arow = t->a + mi * k;
                    float *crow = t->out + mi * n + ni;
                    __m512 c0 = _mm512_setzero_ps(), c1 = _mm512_setzero_ps();
                    __m512 c2 = _mm512_setzero_ps(), c3 = _mm512_setzero_ps();
                    for (int64_t g = 0; g < ng; ++g) {
                        __m512 v0 = _mm512_setzero_ps(), v1 = _mm512_setzero_ps();
                        __m512 v2 = _mm512_setzero_ps(), v3 = _mm512_setzero_ps();
                        for (int64_t j = 0; j < gsz; j += 32) {
                            int64_t wj = g * half_g + (j >> 1);
                            __m512 ae, ao, we, wo;
                            rt_q4_split_a_avx512(arow + g * gsz + j, &ae, &ao);
                            rt_q4_decode_w_avx512(w0 + wj, lut, &we, &wo);
                            v0 = rt_q4_fma2_avx512(v0, ae, ao, we, wo);
                            rt_q4_decode_w_avx512(w1 + wj, lut, &we, &wo);
                            v1 = rt_q4_fma2_avx512(v1, ae, ao, we, wo);
                            rt_q4_decode_w_avx512(w2 + wj, lut, &we, &wo);
                            v2 = rt_q4_fma2_avx512(v2, ae, ao, we, wo);
                            rt_q4_decode_w_avx512(w3 + wj, lut, &we, &wo);
                            v3 = rt_q4_fma2_avx512(v3, ae, ao, we, wo);
                        }
                        c0 = rt_q4_fold_avx512(c0, v0, sc0[g]);
                        c1 = rt_q4_fold_avx512(c1, v1, sc1[g]);
                        c2 = rt_q4_fold_avx512(c2, v2, sc2[g]);
                        c3 = rt_q4_fold_avx512(c3, v3, sc3[g]);
                    }
                    crow[0] = rt_q4_finish_f32(rt_avx512_hsum_ps(c0), arow, w0, sc0, ng, gsz);
                    crow[1] = rt_q4_finish_f32(rt_avx512_hsum_ps(c1), arow, w1, sc1, ng, gsz);
                    crow[2] = rt_q4_finish_f32(rt_avx512_hsum_ps(c2), arow, w2, sc2, ng, gsz);
                    crow[3] = rt_q4_finish_f32(rt_avx512_hsum_ps(c3), arow, w3, sc3, ng, gsz);
                }
            }
            for (; ni < n1; ++ni) {
                const uint8_t *wrow = t->qw + ni * half_k;
                const float *srow = t->sw + ni * ng;
                int64_t mi = 0;
                for (; mi + 4 <= m; mi += 4) {
                    const float *ar0 = t->a + (mi + 0) * k;
                    const float *ar1 = t->a + (mi + 1) * k;
                    const float *ar2 = t->a + (mi + 2) * k;
                    const float *ar3 = t->a + (mi + 3) * k;
                    __m512 c0 = _mm512_setzero_ps(), c1 = _mm512_setzero_ps();
                    __m512 c2 = _mm512_setzero_ps(), c3 = _mm512_setzero_ps();
                    for (int64_t g = 0; g < ng; ++g) {
                        __m512 v0 = _mm512_setzero_ps(), v1 = _mm512_setzero_ps();
                        __m512 v2 = _mm512_setzero_ps(), v3 = _mm512_setzero_ps();
                        for (int64_t j = 0; j < gsz; j += 32) {
                            int64_t aj = g * gsz + j;
                            __m512 ae, ao, we, wo;
                            rt_q4_decode_w_avx512(wrow + g * half_g + (j >> 1), lut, &we, &wo);
                            rt_q4_split_a_avx512(ar0 + aj, &ae, &ao);
                            v0 = rt_q4_fma2_avx512(v0, ae, ao, we, wo);
                            rt_q4_split_a_avx512(ar1 + aj, &ae, &ao);
                            v1 = rt_q4_fma2_avx512(v1, ae, ao, we, wo);
                            rt_q4_split_a_avx512(ar2 + aj, &ae, &ao);
                            v2 = rt_q4_fma2_avx512(v2, ae, ao, we, wo);
                            rt_q4_split_a_avx512(ar3 + aj, &ae, &ao);
                            v3 = rt_q4_fma2_avx512(v3, ae, ao, we, wo);
                        }
                        c0 = rt_q4_fold_avx512(c0, v0, srow[g]);
                        c1 = rt_q4_fold_avx512(c1, v1, srow[g]);
                        c2 = rt_q4_fold_avx512(c2, v2, srow[g]);
                        c3 = rt_q4_fold_avx512(c3, v3, srow[g]);
                    }
                    t->out[(mi + 0) * n + ni] = rt_q4_finish_f32(rt_avx512_hsum_ps(c0), ar0, wrow, srow, ng, gsz);
                    t->out[(mi + 1) * n + ni] = rt_q4_finish_f32(rt_avx512_hsum_ps(c1), ar1, wrow, srow, ng, gsz);
                    t->out[(mi + 2) * n + ni] = rt_q4_finish_f32(rt_avx512_hsum_ps(c2), ar2, wrow, srow, ng, gsz);
                    t->out[(mi + 3) * n + ni] = rt_q4_finish_f32(rt_avx512_hsum_ps(c3), ar3, wrow, srow, ng, gsz);
                }
                for (; mi < m; ++mi) {
                    const float *arow = t->a + mi * k;
                    t->out[mi * n + ni] = rt_q4_finish_f32(rt_q4_dot_canon_avx512(arow, wrow, srow, ng, gsz),
                                                           arow, wrow, srow, ng, gsz);
                }
            }
            return;
        }
#endif
        for (int64_t mi = 0; mi < m; ++mi) {
            const float *arow = t->a + mi * k;
            float *crow = t->out + mi * n;
            for (int64_t ni = n0; ni < n1; ++ni) {
                const uint8_t *wrow = t->qw + ni * half_k;
                const float *srow = t->sw + ni * ng;
                float acc = 0.0f;
                for (int64_t g = 0; g < ng; ++g) {
                    float gdot = rt_dot_q4_group_f32(arow + g * gsz, wrow + g * half_g, gsz, impl);
                    acc += gdot * srow[g];
                }
                crow[ni] = rt_q4_finish_f32(acc, arow, wrow, srow, ng, gsz);
            }
        }
    }
}

static void rt_qgemm_worker(void *arg, int tid, int nthreads) {
    RtQgemmTask *t = (RtQgemmTask *)arg;
    int64_t units = (t->n + 7) / 8;
    if (nthreads > 1 && (t->m == 1 || t->mode == RT_QUANT_Q8_0 || t->mode == RT_QUANT_Q8_VNNI) &&
        units >= (int64_t)nthreads * 2) {
        int64_t ch = units / ((int64_t)nthreads * 4);
        ch = ch < 1 ? 1 : ch > 32 ? 32 : ch;
        for (;;) {
            int64_t u0 = atomic_fetch_add_explicit(&t->next_u, ch, memory_order_relaxed);
            if (u0 >= units) return;
            int64_t n0 = u0 * 8, n1 = (u0 + ch) * 8;
            rt_qgemm_nrange(t, n0, n1 > t->n ? t->n : n1);
        }
    }
    int64_t n0 = ((units * tid) / nthreads) * 8;
    int64_t n1 = ((units * (tid + 1)) / nthreads) * 8;
    if (n0 > t->n) n0 = t->n;
    if (n1 > t->n) n1 = t->n;
    if (n0 < n1) rt_qgemm_nrange(t, n0, n1);
}

static bool rt_op_qgemm(RtState *st, const char *mode_str,
                        const RtSlot *a, const RtSlot *qw, const RtSlot *sc,
                        int64_t m, int64_t n, int64_t k,
                        uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (a && a->is_cuda) || (qw && qw->is_cuda) || (sc && sc->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "QGEMM is CPU-only");
    if (!a || !qw || !sc)
        return rt_op_err(errcode, errbuf, errsz, "BAD_HANDLE", "invalid QGEMM input handle");
#ifdef ALIEN_ML_RT_QDECODE_H /* GGML block formats, when the daemon includes rt_qdecode.h first */
    if (rt_qd_parse_fmt(mode_str) != RT_QD_NONE)
        return rt_qd_qgemm(st, mode_str, a, qw, sc, m, n, k, out_h, errcode, errbuf, errsz);
#endif
    RtQuantScheme mode = RT_QUANT_NONE;
    int64_t gsz = 0;
    if (!rt_parse_qgemm_mode(mode_str, &mode, &gsz))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "invalid QGEMM mode");
    if (a->dtype != DT_F32 || qw->dtype != DT_U8 || sc->dtype != DT_F32)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "QGEMM expects f32 a, u8 qw, f32 scales");
    if (m < 1 || n < 1 || k < 1)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "QGEMM m, n, k must be >= 1");

    int64_t mk = 0, mn = 0, nk = 0;
    if (__builtin_mul_overflow(m, k, &mk) ||
        __builtin_mul_overflow(m, n, &mn) ||
        __builtin_mul_overflow(n, k, &nk))
        return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "QGEMM dimension overflow");
    if (a->numel != mk)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "QGEMM a numel != m*k");

    if (mode == RT_QUANT_Q8_0 || mode == RT_QUANT_Q8_VNNI) {
        if (qw->numel != nk || sc->numel != n)
            return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "QGEMM q8 qw/scale shape mismatch");
        if (mode == RT_QUANT_Q8_VNNI) {
            /* q8_vnni already requires finite activations; all-zero activation rows are written
             * as exact 0.0f without reading the weight scale, so a NaN or Inf scale would be
             * swallowed there while poisoning every other row. Reject it up front instead. */
            const float *swp = (const float *)sc->host_ptr;
            int64_t ni = 0;
#if defined(__AVX512F__)
            {
                const __m512i abs_mask = _mm512_set1_epi32(0x7FFFFFFF);
                const __m512i inf_bits = _mm512_set1_epi32(0x7F800000);
                for (; ni + 16 <= n; ni += 16) {
                    __m512i b = _mm512_and_si512(_mm512_loadu_si512((const void *)(swp + ni)), abs_mask);
                    if (_mm512_cmplt_epi32_mask(b, inf_bits) != (__mmask16)0xFFFFu)
                        return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QGEMM q8_vnni weight scale");
                }
            }
#endif
            for (; ni < n; ++ni) {
                if (!isfinite(swp[ni]))
                    return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QGEMM q8_vnni weight scale");
            }
        }
    } else {
        if ((k % gsz) != 0)
            return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "QGEMM q4 k not divisible by group_size");
        int64_t exp_qw = 0, exp_sc = 0;
        if (__builtin_mul_overflow(n, k / 2, &exp_qw) ||
            __builtin_mul_overflow(n, k / gsz, &exp_sc))
            return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "QGEMM q4 shape overflow");
        if (qw->numel != exp_qw || sc->numel != exp_sc)
            return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "QGEMM q4 qw/scale shape mismatch");
    }

    RtQgemmImpl impl = rt_qgemm_select_impl();
    uint8_t *a_u8 = NULL;
    int8_t *a_s8 = NULL;
    int64_t *a_sum = NULL;
    int32_t *a_corr = NULL;
    float *a_scales = NULL;
    uint8_t *a_zero = NULL;
    int64_t k_stride = k;
    bool use_vnni_s8 = false;
    bool use_fused_m = false;
    if (mode == RT_QUANT_Q8_VNNI) {
#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
        use_vnni_s8 = (impl == RT_QGEMM_IMPL_AVX512);
#endif
        if (use_vnni_s8) {
            if (__builtin_add_overflow(k, 15, &k_stride))
                return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "QGEMM dimension overflow");
            k_stride &= ~(int64_t)15;
        }
        int64_t mk_buf = 0;
        if (__builtin_mul_overflow(m, k_stride, &mk_buf))
            return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "QGEMM dimension overflow");
        RtQgemmScratch *qsc = rt_qgemm_scratch_ensure(st, (size_t)mk_buf, (size_t)m);
        if (!qsc)
            return rt_op_err(errcode, errbuf, errsz, "OOM", "q8_vnni temp allocation failed");
        a_u8 = qsc->a_buf;
        a_scales = qsc->a_scales;
        a_zero = qsc->a_zero;
        a_sum = qsc->a_sum;
        a_corr = qsc->a_corr;
        if (use_vnni_s8) a_s8 = (int8_t *)a_u8;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
        use_fused_m = (use_vnni_s8 && m >= 8 && k <= 16384 && nk <= 262144);
#endif
        if (!use_fused_m) {
            const float *ap = (const float *)a->host_ptr;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
            if (use_vnni_s8 && m >= 16 && mk >= 16384 && st->pool.nthreads > 1) {
                RtQgemmTask qtask;
                memset(&qtask, 0, sizeof(qtask));
                qtask.a = ap;
                qtask.a_s8_mut = a_s8;
                qtask.a_scales_mut = a_scales;
                qtask.a_zero_mut = a_zero;
                qtask.a_sum_mut = a_sum;
                qtask.a_corr = a_corr;
                qtask.m = m;
                qtask.k = k;
                qtask.a_k_stride = k_stride;
                atomic_init(&qtask.non_finite, false);
                int qnt = (int)(m / 8);
                if (qnt > st->pool.nthreads) qnt = st->pool.nthreads;
                if (qnt < 1) qnt = 1;
                rt_pool_run(&st->pool, qnt, rt_qgemm_vnni_quant_worker, &qtask);
                if (atomic_load_explicit(&qtask.non_finite, memory_order_relaxed))
                    return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QGEMM q8_vnni activation");
            } else
#endif
            for (int64_t mi = 0; mi < m; ++mi) {
                const float *arow = ap + mi * k;
#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
                if (use_vnni_s8) {
                    if (!rt_qgemm_quant_row_vnni_s8(arow, k, k_stride, a_s8 + mi * k_stride,
                                                    &a_scales[mi], &a_zero[mi], &a_sum[mi], &a_corr[mi])) {
                        return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QGEMM q8_vnni activation");
                    }
                    continue;
                }
#endif
                float asc = 1.0f;
                bool all_zero = false;
                if (!rt_quant_compute_scale_f32(arow, k, 127.0f, &asc, &all_zero)) {
                    return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QGEMM q8_vnni activation");
                }
                a_zero[mi] = all_zero ? 1 : 0;
                a_scales[mi] = all_zero ? 0.0f : asc;
                a_sum[mi] = 0;
                a_corr[mi] = 0;
                if (!all_zero) {
                    uint8_t *au = a_u8 + mi * k;
                    int64_t j = 0;
#if defined(__AVX512F__)
                    {
                        const __m512 vasc = _mm512_set1_ps(asc);
                        const __m512 vmin127 = _mm512_set1_ps(-127.0f);
                        const __m512 vmax127 = _mm512_set1_ps(127.0f);
                        const __m512i v128 = _mm512_set1_epi32(128);
                        for (; j + 16 <= k; j += 16) {
                            __m512i qi = rt_quant_round16_avx512(_mm512_loadu_ps(arow + j), vasc, vmin127, vmax127);
                            __m512i qu = _mm512_add_epi32(qi, v128);
                            _mm_storeu_si128((__m128i *)(void *)(au + j), _mm512_cvtusepi32_epi8(qu));
                        }
                    }
#endif
                    for (; j < k; ++j)
                        au[j] = (uint8_t)(rt_quant_clamp_i32(arow[j], asc, 127) + 128);
                }
            }
        }
    }

    int slot = rt_alloc_slot_ex(st, DT_F32, mn, false, out_h, errbuf, errsz);
    if (slot < 0) {
        return rt_op_err(errcode, NULL, 0, "OOM", "");
    }
    RtSlot *out = &st->slots[slot];

    RtQgemmTask task;
    task.a = (const float *)a->host_ptr;
    task.a_u8 = a_u8;
    task.a_s8 = a_s8;
    task.a_s8_mut = a_s8;
    task.a_sum = a_sum;
    task.a_sum_mut = a_sum;
    task.a_corr = a_corr;
    task.a_scales = a_scales;
    task.a_scales_mut = a_scales;
    task.a_zero = a_zero;
    task.a_zero_mut = a_zero;
    task.qw = (const uint8_t *)qw->host_ptr;
    task.sw = (const float *)sc->host_ptr;
    task.out = (float *)out->host_ptr;
    task.mode = mode;
    task.impl = impl;
    task.m = m;
    task.n = n;
    task.k = k;
    task.a_k_stride = k_stride;
    task.group_size = gsz;
    task.a_split = NULL;
#if defined(__AVX512F__)
    if (mode != RT_QUANT_Q8_0 && mode != RT_QUANT_Q8_VNNI && m == 1 && impl == RT_QGEMM_IMPL_AVX512 &&
        gsz == 32 && k <= 32768 && n >= 8) {
        RtQgemmScratch *qsc = rt_qgemm_scratch_ensure(st, (size_t)k * sizeof(float), 1u);
        if (qsc) {
            rt_q4_presplit_row_avx512((const float *)a->host_ptr, (float *)(void *)qsc->a_buf, k);
            task.a_split = (const float *)(const void *)qsc->a_buf;
        }
    }
#endif
    atomic_init(&task.non_finite, false);
    atomic_init(&task.next_u, 0);

#if defined(__AVX512VNNI__) && defined(__AVX512BW__) && defined(__AVX512F__)
    if (use_fused_m) {
        /* Fused M-split: each thread quantizes its own rows into L1/L2 and computes all N cols. */
        double work = (double)mn * (double)k * 4.0 + (double)mk * 32.0;
        int max_t = rt_qop_threads(work, (m + 7) / 8);
        rt_pool_run(&st->pool, max_t, rt_qgemm_vnni_fused_m_worker, &task);
        if (atomic_load_explicit(&task.non_finite, memory_order_relaxed)) {
            rt_free_slot_idx(st, slot);
            if (out_h) *out_h = 0;
            return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "NaN or Inf in QGEMM q8_vnni activation");
        }
        return true;
    }
#endif
    int max_t = rt_qop_threads((double)mn * (double)k, (n + 7) / 8);
    rt_pool_run(&st->pool, max_t, rt_qgemm_worker, &task);
    return true;
}

/* 14. KV_POOL_ALLOC */
static bool rt_op_kv_pool_alloc(RtState *st, RtDtype dt,
                                int64_t num_blocks, int64_t n_kv_heads,
                                int64_t block_size, int64_t head_dim,
                                uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda)
        return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "KV_POOL_ALLOC is CPU-only");
    if (dt != DT_F32)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "KV_POOL_ALLOC requires f32 dtype");
    if (num_blocks < 1 || n_kv_heads < 1 || head_dim < 1)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "KV_POOL_ALLOC dims must be >= 1");
    if (block_size != 1 && block_size != 2 && block_size != 4 &&
        block_size != 8 && block_size != 16 && block_size != 32 && block_size != 64)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "block_size must be power of 2 in {1..64}");
    int64_t bh = 0, bhs = 0, total = 0, bs = 0;
    if (__builtin_mul_overflow(num_blocks, block_size, &bs) ||
        __builtin_mul_overflow(num_blocks, n_kv_heads, &bh) ||
        __builtin_mul_overflow(bh, block_size, &bhs) ||
        __builtin_mul_overflow(bhs, head_dim, &total))
        return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "KV_POOL_ALLOC size overflow");
    size_t nbytes = 0;
    if (__builtin_mul_overflow((size_t)total, sizeof(float), &nbytes) || nbytes > RT_MAX_SLOT_BYTES)
        return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "KV_POOL_ALLOC exceeds RT_MAX_SLOT_BYTES");

    int slot = rt_alloc_slot_ex(st, DT_F32, total, true, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "OOM", "");
    RtSlot *s = &st->slots[slot];
    s->epoch = 0; /* Root epoch 0: immune to EPOCH_POP */
    s->is_kv_pool = true;
    s->kv_meta.num_blocks = num_blocks;
    s->kv_meta.n_kv_heads = n_kv_heads;
    s->kv_meta.block_size = block_size;
    s->kv_meta.head_dim = head_dim;
    return true;
}

/* 15. KV_POOL_APPLY (Atomic 2-phase pre-validation + parallel commit) */

typedef struct {
    float *k_pool;
    float *v_pool;
    const int32_t *copy_ops;
    int64_t num_copies;
    const float *k_new;
    const float *v_new;
    const int32_t *slot_map;
    int64_t num_tokens;
    int64_t n_kv_heads;
    int64_t block_size;
    int64_t head_dim;
} RtKvApplyTask;

static void rt_kv_copy_worker(void *arg, int tid, int nthreads) {
    RtKvApplyTask *t = (RtKvApplyTask *)arg;
    int64_t c0 = (t->num_copies * tid) / nthreads;
    int64_t c1 = (t->num_copies * (tid + 1)) / nthreads;
    int64_t H = t->n_kv_heads;
    int64_t S = t->block_size;
    int64_t D = t->head_dim;
    for (int64_t c = c0; c < c1; ++c) {
        int64_t src = (int64_t)t->copy_ops[3 * c + 0];
        int64_t dst = (int64_t)t->copy_ops[3 * c + 1];
        int64_t valid = (int64_t)t->copy_ops[3 * c + 2];
        size_t valid_bytes = (size_t)valid * (size_t)D * sizeof(float);
        size_t tail_bytes = (size_t)(S - valid) * (size_t)D * sizeof(float);
        for (int64_t h = 0; h < H; ++h) {
            int64_t src_off = ((src * H + h) * S) * D;
            int64_t dst_off = ((dst * H + h) * S) * D;
            if (valid_bytes > 0) {
                memcpy(t->k_pool + dst_off, t->k_pool + src_off, valid_bytes);
                memcpy(t->v_pool + dst_off, t->v_pool + src_off, valid_bytes);
            }
            if (tail_bytes > 0) {
                memset(t->k_pool + dst_off + valid * D, 0, tail_bytes);
                memset(t->v_pool + dst_off + valid * D, 0, tail_bytes);
            }
        }
    }
}

/* Copy each validated K/V head as one contiguous row; fixed sizes inline SIMD copies. */
static inline void rt_kv_write_range(RtKvApplyTask *t, int tid, int nthreads, int64_t D) {
    int64_t i0 = (t->num_tokens * tid) / nthreads;
    int64_t i1 = (t->num_tokens * (tid + 1)) / nthreads;
    int64_t H = t->n_kv_heads;
    int64_t S = t->block_size;
    size_t head_bytes = (size_t)D * sizeof(float);
    for (int64_t tok = i0; tok < i1; ++tok) {
        int64_t phys = (int64_t)t->slot_map[2 * tok + 0];
        int64_t off = (int64_t)t->slot_map[2 * tok + 1];
        for (int64_t h = 0; h < H; ++h) {
            int64_t dst_off = (((phys * H + h) * S + off) * D);
            int64_t src_off = ((tok * H + h) * D);
            memcpy(t->k_pool + dst_off, t->k_new + src_off, head_bytes);
            memcpy(t->v_pool + dst_off, t->v_new + src_off, head_bytes);
        }
    }
}

static void rt_kv_write_worker(void *arg, int tid, int nthreads) {
    RtKvApplyTask *t = (RtKvApplyTask *)arg;
    if (t->num_tokens <= 8) {
        switch (t->head_dim) {
            case 32: rt_kv_write_range(t, tid, nthreads, 32); return;
            case 64: rt_kv_write_range(t, tid, nthreads, 64); return;
            case 128: rt_kv_write_range(t, tid, nthreads, 128); return;
        }
    }
    rt_kv_write_range(t, tid, nthreads, t->head_dim);
}

static bool rt_op_kv_pool_apply(RtState *st,
                                uint64_t k_pool_h, uint64_t v_pool_h,
                                uint64_t copy_ops_h, int64_t num_copies,
                                uint64_t k_new_h, uint64_t v_new_h,
                                uint64_t slot_map_h, int64_t num_tokens,
                                char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda)
        return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "KV_POOL_APPLY is CPU-only");
    if (num_copies < 0 || num_tokens < 0)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "num_copies and num_tokens must be >= 0");

    RtSlot *kp = rt_lookup_handle(st, k_pool_h);
    RtSlot *vp = rt_lookup_handle(st, v_pool_h);
    if (!kp || !vp)
        return rt_op_err(errcode, errbuf, errsz, "BAD_HANDLE", "invalid k_pool or v_pool handle");
    if (kp->is_cuda || vp->is_cuda)
        return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "KV_POOL_APPLY requires CPU pools");
    if (!kp->is_kv_pool || !vp->is_kv_pool)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "handles must be KV_POOL_ALLOC pools");
    if (kp == vp)
        return rt_op_err(errcode, errbuf, errsz, "ALIAS_ERR", "k_pool and v_pool must be distinct");
    if (kp->dtype != DT_F32 || vp->dtype != DT_F32)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "KV pools must be f32");
    if (kp->kv_meta.num_blocks != vp->kv_meta.num_blocks ||
        kp->kv_meta.n_kv_heads != vp->kv_meta.n_kv_heads ||
        kp->kv_meta.block_size != vp->kv_meta.block_size ||
        kp->kv_meta.head_dim != vp->kv_meta.head_dim)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "k_pool and v_pool metadata mismatch");

    int64_t B = kp->kv_meta.num_blocks;
    int64_t H = kp->kv_meta.n_kv_heads;
    int64_t S = kp->kv_meta.block_size;
    int64_t D = kp->kv_meta.head_dim;

    /* Phase 1a: Validate copy_ops (read-only) */
    const int32_t *copy_ops = NULL;
    if (num_copies == 0) {
        if (copy_ops_h != 0)
            return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "copy_ops_h must be 0 when num_copies == 0");
    } else {
        RtSlot *sc = rt_lookup_handle(st, copy_ops_h);
        if (!sc) return rt_op_err(errcode, errbuf, errsz, "BAD_HANDLE", "invalid copy_ops handle");
        if (sc->is_cuda) return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "copy_ops must be CPU");
        if (sc == kp || sc == vp) return rt_op_err(errcode, errbuf, errsz, "ALIAS_ERR", "copy_ops aliases KV pool");
        if (sc->dtype != DT_I32) return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "copy_ops must be i32");
        int64_t c3 = 0;
        if (__builtin_mul_overflow(num_copies, 3, &c3))
            return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "num_copies*3 overflow");
        if (sc->numel != c3)
            return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "copy_ops numel != num_copies*3");

        size_t nwords = (size_t)((B + 63) / 64);
        uint64_t *src_bits = (uint64_t *)calloc(nwords, sizeof(uint64_t));
        uint64_t *dst_bits = (uint64_t *)calloc(nwords, sizeof(uint64_t));
        if (!src_bits || !dst_bits) {
            free(src_bits); free(dst_bits);
            return rt_op_err(errcode, errbuf, errsz, "OOM", "copy bitset OOM");
        }
        copy_ops = (const int32_t *)sc->host_ptr;
        int64_t vrc = mlops_rc_norm(mlops_kv_validate_copies(copy_ops, c3 * 4, num_copies, B, S, src_bits, (int64_t)(nwords * 8),
                                                             dst_bits, (int64_t)(nwords * 8), (int64_t)nwords));
        free(src_bits);
        free(dst_bits);
        if (vrc == -2) return rt_op_err(errcode, errbuf, errsz, "ALIAS_ERR", "duplicate dst_blk in copy_ops");
        if (vrc == -3) return rt_op_err(errcode, errbuf, errsz, "ALIAS_ERR", "copy_ops dst_set intersects src_set");
        if (vrc < 0) return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "copy_op out of range or src == dst");
    }

    /* Phase 1b: Validate scatter token writes (read-only) */
    const float *k_new = NULL;
    const float *v_new = NULL;
    const int32_t *slot_map = NULL;
    if (num_tokens == 0) {
        if (k_new_h != 0 || v_new_h != 0 || slot_map_h != 0)
            return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "k_new/v_new/slot_map must be 0 when num_tokens == 0");
    } else {
        RtSlot *skn = rt_lookup_handle(st, k_new_h);
        RtSlot *svn = rt_lookup_handle(st, v_new_h);
        RtSlot *ssm = rt_lookup_handle(st, slot_map_h);
        if (!skn || !svn || !ssm)
            return rt_op_err(errcode, errbuf, errsz, "BAD_HANDLE", "invalid k_new/v_new/slot_map handle");
        if (skn->is_cuda || svn->is_cuda || ssm->is_cuda)
            return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "KV_POOL_APPLY inputs must be CPU");
        if (skn == kp || skn == vp || svn == kp || svn == vp || ssm == kp || ssm == vp)
            return rt_op_err(errcode, errbuf, errsz, "ALIAS_ERR", "input aliases KV pool");
        if (skn->dtype != DT_F32 || svn->dtype != DT_F32 || ssm->dtype != DT_I32)
            return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "k_new/v_new must be f32 and slot_map i32");

        int64_t hd = 0, thd = 0, t2 = 0;
        if (__builtin_mul_overflow(H, D, &hd) ||
            __builtin_mul_overflow(num_tokens, hd, &thd) ||
            __builtin_mul_overflow(num_tokens, 2, &t2))
            return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "KV_POOL_APPLY token shape overflow");
        if (skn->numel != thd || svn->numel != thd || ssm->numel != t2)
            return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "k_new/v_new/slot_map shape mismatch");

        slot_map = (const int32_t *)ssm->host_ptr;
        int64_t total_slots = B * S, vrc = 0;
        if (num_tokens <= 64) {
            /* Decode and small-batch fast path: an O(num_tokens^2) scan without any table. */
            vrc = mlops_kv_validate_slots_small(slot_map, t2 * 4, num_tokens, B, S);
        } else if (mlops_kv_validate_slots_small(slot_map, 8, 1, B, S) != 1) {
            vrc = -1; /* a map already out of range at its first entry fails before any O(table) allocation or fill */
        } else if (total_slots <= 16777216) {
            size_t nwords = (size_t)((total_slots + 63) / 64);
            uint64_t *used_bits = (uint64_t *)calloc(nwords, sizeof(uint64_t));
            if (!used_bits)
                return rt_op_err(errcode, errbuf, errsz, "OOM", "slot_map bitset OOM");
            vrc = mlops_kv_validate_slots_bitset(slot_map, t2 * 4, num_tokens, B, S, used_bits, (int64_t)(nwords * 8));
            free(used_bits);
        } else {
            /* Large-pool O(num_tokens) open-addressed hash table for uniqueness */
            size_t cap = 16;
            while (cap < (size_t)num_tokens * 2u) cap <<= 1;
            int64_t *ht = (int64_t *)malloc(cap * sizeof(int64_t));
            if (!ht)
                return rt_op_err(errcode, errbuf, errsz, "OOM", "slot_map hash table OOM");
            memset(ht, 0xff, cap * sizeof(int64_t)); /* every entry -1 = empty */
            vrc = mlops_kv_validate_slots_hash(slot_map, t2 * 4, num_tokens, B, S, ht, (int64_t)(cap * 8), (int64_t)cap);
            free(ht);
        }
        vrc = mlops_rc_norm(vrc);
        if (vrc == -2)
            return rt_op_err(errcode, errbuf, errsz, "ALIAS_ERR", "duplicate (phys_blk, slot_off) in slot_map");
        if (vrc < 0)
            return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "slot_map (phys_blk, slot_off) out of bounds");
        k_new = (const float *)skn->host_ptr;
        v_new = (const float *)svn->host_ptr;
    }

    /* Phase 2: Atomic commit (copies complete before scatter writes begin) */
    RtKvApplyTask task;
    task.k_pool = (float *)kp->host_ptr;
    task.v_pool = (float *)vp->host_ptr;
    task.copy_ops = copy_ops;
    task.num_copies = num_copies;
    task.k_new = k_new;
    task.v_new = v_new;
    task.slot_map = slot_map;
    task.num_tokens = num_tokens;
    task.n_kv_heads = H;
    task.block_size = S;
    task.head_dim = D;

    /* Copies are plain memcpy traffic (K and V): parallelize only blocks big enough to repay a wake. */
    if (num_copies > 0) {
        double copy_work = (double)num_copies * (double)H * (double)S * (double)D * 2.0;
        rt_pool_run(&st->pool, rt_qop_threads(copy_work, num_copies), rt_kv_copy_worker, &task);
    }
    if (num_tokens > 0) {
        double write_work = (double)num_tokens * (double)H * (double)D * 2.0;
        rt_pool_run(&st->pool, rt_qop_threads(write_work, num_tokens), rt_kv_write_worker, &task);
    }
    return true;
}

/* 16. PAGED_ATTN (Unified ragged prefill + decode, GQA, FlashAttention-2 online softmax) */
static inline float rt_dot_f32_vec(const float *a, const float *b, int64_t d) {
    int64_t i = 0;
    float acc = 0.0f;
#if defined(__AVX512F__)
    __m512 vsum = _mm512_setzero_ps();
    for (; i + 16 <= d; i += 16) {
        __m512 va = _mm512_loadu_ps(a + i);
        __m512 vb = _mm512_loadu_ps(b + i);
        vsum = _mm512_add_ps(vsum, _mm512_mul_ps(va, vb));
    }
    acc = rt_avx512_hsum_ps(vsum);
#elif defined(__AVX2__)
    __m256 vsum = _mm256_setzero_ps();
    for (; i + 8 <= d; i += 8) {
        __m256 va = _mm256_loadu_ps(a + i);
        __m256 vb = _mm256_loadu_ps(b + i);
        vsum = _mm256_add_ps(vsum, _mm256_mul_ps(va, vb));
    }
    acc = rt_avx2_hsum_ps(vsum);
#elif defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    return rt_neon_paged_attn_dot_f32(a, b, d);
#endif
    for (; i < d; ++i) acc += a[i] * b[i];
    return acc;
}

typedef struct {
    const float *q;
    const float *k_pool;
    const float *v_pool;
    const int32_t *block_table;
    const int32_t *q_lens;
    const int32_t *seq_lens;
    const int64_t *tok_to_b;
    const int64_t *tok_to_qlocal;
    float *out;
    float *scratch; /* NULL when head_dim <= 256 */
    double *scratch_f64;
    int64_t total_tokens;
    int64_t n_heads;
    int64_t n_kv_heads;
    int64_t block_size;
    int64_t head_dim;
    int64_t max_blocks_per_seq;
    bool causal;
    float scale;
} RtPagedAttnTask;

#if defined(__AVX512F__)
/* Fast AVX-512F expf(x) for finite x <= 0 using Cody-Waite reduction + degree-5 minimax + vscalefps (< 2 ULP). */
static inline __m512 rt_avx512_expf_neg_ps(__m512 x) {
    const __m512 vmin_x = _mm512_set1_ps(-88.3762626647949f);
    const __m512 log2e = _mm512_set1_ps(1.44269504088896341f);
    const __m512 ln2_hi = _mm512_set1_ps(0.693145751953125f);
    const __m512 ln2_lo = _mm512_set1_ps(1.428606765330187045e-6f);
    const __m512 c1 = _mm512_set1_ps(1.0f);
    const __m512 c2 = _mm512_set1_ps(0.5f);
    const __m512 c3 = _mm512_set1_ps(0.1666666716337204f);
    const __m512 c4 = _mm512_set1_ps(0.0416666679084301f);
    const __m512 c5 = _mm512_set1_ps(0.008333333767950535f);
    __mmask16 under = _mm512_cmp_ps_mask(x, vmin_x, _CMP_LT_OQ);
    __m512 xc = _mm512_max_ps(x, vmin_x);
    __m512 n = _mm512_roundscale_ps(_mm512_mul_ps(xc, log2e),
                                    _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
    __m512 r = _mm512_sub_ps(_mm512_sub_ps(xc, _mm512_mul_ps(n, ln2_hi)), _mm512_mul_ps(n, ln2_lo));
    __m512 p = _mm512_add_ps(_mm512_mul_ps(c5, r), c4);
    p = _mm512_add_ps(_mm512_mul_ps(p, r), c3);
    p = _mm512_add_ps(_mm512_mul_ps(p, r), c2);
    p = _mm512_add_ps(_mm512_mul_ps(p, r), c1);
    p = _mm512_add_ps(_mm512_mul_ps(p, r), c1);
    __m512 res = _mm512_scalef_ps(p, n);
    return _mm512_mask_mov_ps(res, under, _mm512_setzero_ps());
}
#endif

static inline void rt_dot4_f32_vec(const float *q, const float *k0, const float *k1,
                                   const float *k2, const float *k3, int64_t d,
                                   float *s0, float *s1, float *s2, float *s3) {
    int64_t i = 0;
    float a0 = 0.0f, a1 = 0.0f, a2 = 0.0f, a3 = 0.0f;
#if defined(__AVX512F__)
    __m512 v0 = _mm512_setzero_ps(), v1 = _mm512_setzero_ps();
    __m512 v2 = _mm512_setzero_ps(), v3 = _mm512_setzero_ps();
    for (; i + 16 <= d; i += 16) {
        __m512 vq = _mm512_loadu_ps(q + i);
        v0 = _mm512_add_ps(v0, _mm512_mul_ps(vq, _mm512_loadu_ps(k0 + i)));
        v1 = _mm512_add_ps(v1, _mm512_mul_ps(vq, _mm512_loadu_ps(k1 + i)));
        v2 = _mm512_add_ps(v2, _mm512_mul_ps(vq, _mm512_loadu_ps(k2 + i)));
        v3 = _mm512_add_ps(v3, _mm512_mul_ps(vq, _mm512_loadu_ps(k3 + i)));
    }
    __m128 sums = rt_avx512_hsum4_ps(v0, v1, v2, v3);
    a0 = _mm_cvtss_f32(sums);
    a1 = _mm_cvtss_f32(_mm_shuffle_ps(sums, sums, _MM_SHUFFLE(1, 1, 1, 1)));
    a2 = _mm_cvtss_f32(_mm_movehl_ps(sums, sums));
    a3 = _mm_cvtss_f32(_mm_shuffle_ps(sums, sums, _MM_SHUFFLE(3, 3, 3, 3)));
#elif defined(__AVX2__)
    __m256 v0 = _mm256_setzero_ps(), v1 = _mm256_setzero_ps();
    __m256 v2 = _mm256_setzero_ps(), v3 = _mm256_setzero_ps();
    for (; i + 8 <= d; i += 8) {
        __m256 vq = _mm256_loadu_ps(q + i);
        v0 = _mm256_add_ps(v0, _mm256_mul_ps(vq, _mm256_loadu_ps(k0 + i)));
        v1 = _mm256_add_ps(v1, _mm256_mul_ps(vq, _mm256_loadu_ps(k1 + i)));
        v2 = _mm256_add_ps(v2, _mm256_mul_ps(vq, _mm256_loadu_ps(k2 + i)));
        v3 = _mm256_add_ps(v3, _mm256_mul_ps(vq, _mm256_loadu_ps(k3 + i)));
    }
    a0 = rt_avx2_hsum_ps(v0);
    a1 = rt_avx2_hsum_ps(v1);
    a2 = rt_avx2_hsum_ps(v2);
    a3 = rt_avx2_hsum_ps(v3);
#elif defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    rt_neon_paged_attn_dot4_f32(q, k0, k1, k2, k3, d, s0, s1, s2, s3);
    return;
#endif
    for (; i < d; ++i) {
        float qv = q[i];
        a0 += qv * k0[i];
        a1 += qv * k1[i];
        a2 += qv * k2[i];
        a3 += qv * k3[i];
    }
    *s0 = a0; *s1 = a1; *s2 = a2; *s3 = a3;
}

static inline void rt_acc_scale_f32(float *acc, float alpha, int64_t d) {
    int64_t i = 0;
#if defined(__AVX512F__)
    __m512 va = _mm512_set1_ps(alpha);
    for (; i + 16 <= d; i += 16) {
        _mm512_storeu_ps(acc + i, _mm512_mul_ps(_mm512_loadu_ps(acc + i), va));
    }
#elif defined(__AVX2__)
    __m256 va = _mm256_set1_ps(alpha);
    for (; i + 8 <= d; i += 8) {
        _mm256_storeu_ps(acc + i, _mm256_mul_ps(_mm256_loadu_ps(acc + i), va));
    }
#elif defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    rt_neon_paged_attn_scale_f32(acc, alpha, d);
    return;
#endif
    for (; i < d; ++i) acc[i] *= alpha;
}

static inline void rt_acc_add4_f32(float *acc, const float *v0, const float *v1,
                                   const float *v2, const float *v3,
                                   float p0, float p1, float p2, float p3, int64_t d) {
    int64_t i = 0;
#if defined(__AVX512F__)
    __m512 vp0 = _mm512_set1_ps(p0), vp1 = _mm512_set1_ps(p1);
    __m512 vp2 = _mm512_set1_ps(p2), vp3 = _mm512_set1_ps(p3);
    for (; i + 16 <= d; i += 16) {
        __m512 vo = _mm512_loadu_ps(acc + i);
        __m512 t01 = _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + i), vp0),
                                   _mm512_mul_ps(_mm512_loadu_ps(v1 + i), vp1));
        __m512 t23 = _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + i), vp2),
                                   _mm512_mul_ps(_mm512_loadu_ps(v3 + i), vp3));
        _mm512_storeu_ps(acc + i, _mm512_add_ps(vo, _mm512_add_ps(t01, t23)));
    }
#elif defined(__AVX2__)
    __m256 vp0 = _mm256_set1_ps(p0), vp1 = _mm256_set1_ps(p1);
    __m256 vp2 = _mm256_set1_ps(p2), vp3 = _mm256_set1_ps(p3);
    for (; i + 8 <= d; i += 8) {
        __m256 vo = _mm256_loadu_ps(acc + i);
        __m256 t01 = _mm256_add_ps(_mm256_mul_ps(_mm256_loadu_ps(v0 + i), vp0),
                                   _mm256_mul_ps(_mm256_loadu_ps(v1 + i), vp1));
        __m256 t23 = _mm256_add_ps(_mm256_mul_ps(_mm256_loadu_ps(v2 + i), vp2),
                                   _mm256_mul_ps(_mm256_loadu_ps(v3 + i), vp3));
        _mm256_storeu_ps(acc + i, _mm256_add_ps(vo, _mm256_add_ps(t01, t23)));
    }
#elif defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    rt_neon_paged_attn_accum4_f32(acc, v0, v1, v2, v3, p0, p1, p2, p3, d);
    return;
#endif
    for (; i < d; ++i) {
        acc[i] += p0 * v0[i] + p1 * v1[i] + p2 * v2[i] + p3 * v3[i];
    }
}

static inline void rt_acc_add1_f32(float *acc, const float *v0, float p0, int64_t d) {
    int64_t i = 0;
#if defined(__AVX512F__)
    __m512 vp0 = _mm512_set1_ps(p0);
    for (; i + 16 <= d; i += 16) {
        _mm512_storeu_ps(acc + i, _mm512_add_ps(_mm512_loadu_ps(acc + i),
                                                _mm512_mul_ps(_mm512_loadu_ps(v0 + i), vp0)));
    }
#elif defined(__AVX2__)
    __m256 vp0 = _mm256_set1_ps(p0);
    for (; i + 8 <= d; i += 8) {
        _mm256_storeu_ps(acc + i, _mm256_add_ps(_mm256_loadu_ps(acc + i),
                                                _mm256_mul_ps(_mm256_loadu_ps(v0 + i), vp0)));
    }
#elif defined(__aarch64__) && defined(ALIEN_ML_RT_NEON_OPS_H)
    rt_neon_paged_attn_accum_f32(acc, v0, p0, d);
    return;
#endif
    for (; i < d; ++i) acc[i] += p0 * v0[i];
}

/* Keep the SIMD score dot and recover an overflowed dot before scaling. */
static inline double rt_paged_score(const float *q, const float *k, int64_t d, float scale) {
    float dot = rt_dot_f32_vec(q, k, d);
    if (isfinite(dot)) return (double)dot * (double)scale;
    double wide = 0.0;
    for (int64_t i = 0; i < d; ++i) wide += (double)q[i] * (double)k[i];
    return wide * (double)scale;
}

/* An unnormalized weighted sum can exceed f32 even when its final mean fits. */
static inline void rt_online_acc_update(double *acc, const float *v, double alpha, double p, int64_t d) {
    for (int64_t i = 0; i < d; ++i) acc[i] = acc[i] * alpha + p * (double)v[i];
}

/* Retry the whole head using wide softmax state and skipping masked V rows. */
static void rt_paged_attn_head_f64(const float *q_row, const float *k_pool, const float *v_pool,
                                  const int32_t *bt_row, int64_t n_kv_heads, int64_t kv_h,
                                  int64_t S, int64_t D, int64_t k_limit, float scale,
                                  double *scratch_f64, float *out_row) {
    double stack_acc[256];
    double *acc = scratch_f64 ? scratch_f64 : stack_acc;
    double m = -INFINITY;
    double l = 0.0;
    for (int64_t kp = 0; kp < k_limit; ++kp) {
        int64_t phys = (int64_t)bt_row[kp / S];
        int64_t kv_off = (((phys * n_kv_heads + kv_h) * S + kp % S) * D);
        double s = rt_paged_score(q_row, k_pool + kv_off, D, scale);
        if (s == -INFINITY) continue;
        if (!isfinite(s)) {
            l = NAN;
            break;
        }
        const float *v = v_pool + kv_off;
        if (l == 0.0) {
            m = s;
            l = 1.0;
            for (int64_t d = 0; d < D; ++d) acc[d] = (double)v[d];
        } else {
            double m_new = s > m ? s : m;
            double alpha = m == m_new ? 1.0 : exp(m - m_new);
            double p = s == m_new ? 1.0 : exp(s - m_new);
            l = l * alpha + p;
            rt_online_acc_update(acc, v, alpha, p, D);
            m = m_new;
        }
    }
    if (l > 0.0) {
        for (int64_t d = 0; d < D; ++d) out_row[d] = (float)(acc[d] / l);
    } else {
        float empty = isnan(l) ? NAN : 0.0f;
        for (int64_t d = 0; d < D; ++d) out_row[d] = empty;
    }
}

/* Check every score: a finite block maximum can hide a negative overflow or mask. */
static inline bool rt_paged_scores_finite(const float *scores, int64_t len, float *blk_max) {
    float m = -INFINITY;
    int64_t i = 0;
#if defined(__AVX512F__)
    if (len >= 16) {
        const __m512i abs_mask = _mm512_set1_epi32(0x7FFFFFFF);
        const __m512i inf_bits = _mm512_set1_epi32(0x7F800000);
        __m512 vmax = _mm512_set1_ps(-INFINITY);
        for (; i + 16 <= len; i += 16) {
            __m512 s = _mm512_loadu_ps(scores + i);
            __m512i mag = _mm512_and_si512(_mm512_castps_si512(s), abs_mask);
            if (_mm512_cmp_epi32_mask(mag, inf_bits, _MM_CMPINT_GE)) return false;
            vmax = _mm512_max_ps(vmax, s);
        }
        m = _mm512_reduce_max_ps(vmax);
        if (m == 0.0f) {
            /* Ties between signed zeros keep the first score, as in the scalar scan. */
            for (int64_t j = 0; j < i; j += 16) {
                __m512 s = _mm512_loadu_ps(scores + j);
                unsigned zeros = _mm512_cmp_ps_mask(s, _mm512_setzero_ps(), _CMP_EQ_OQ);
                if (zeros) {
                    m = scores[j + __builtin_ctz(zeros)];
                    break;
                }
            }
        }
    }
#endif
    for (; i < len; ++i) {
        float s = scores[i];
        if (!isfinite(s)) return false;
        if (s > m) m = s;
    }
    *blk_max = m;
    return true;
}

static inline bool rt_paged_out_finite(const float *out_row, int64_t d, float l) {
    if (!(l > 0.0f) || !isfinite(l)) return false;
    int64_t i = 0;
#if defined(__AVX512F__)
    const __m512i sign_mask = _mm512_set1_epi32(0x7FFFFFFF);
    const __m512 vinf = _mm512_set1_ps(INFINITY);
    for (; i + 16 <= d; i += 16) {
        __m512i bits = _mm512_castps_si512(_mm512_loadu_ps(out_row + i));
        __m512 abs_out = _mm512_castsi512_ps(_mm512_and_si512(bits, sign_mask));
        if (_mm512_cmp_ps_mask(abs_out, vinf, _CMP_LT_OQ) != 0xFFFFu) return false;
    }
#endif
    for (; i < d; ++i) {
        if (!isfinite(out_row[i])) return false;
    }
    return true;
}

/* Compute block softmax weights for finite scores and return their sum (original blk_len >= 16
 * threshold preserved so existing D=17/32/64/128 paths stay bit-identical to baseline). */
static inline float rt_paged_block_exp(const float *scores, float *probs, int64_t blk_len, float m_new) {
    float blk_l = 0.0f;
    int64_t ti = 0;
#if defined(__AVX512F__)
    if (blk_len >= 16) {
        __m512 vm = _mm512_set1_ps(m_new);
        __m512 vl = _mm512_setzero_ps();
        for (; ti + 16 <= blk_len; ti += 16) {
            __m512 vs = _mm512_loadu_ps(scores + ti);
            __m512 vp = rt_avx512_expf_neg_ps(_mm512_sub_ps(vs, vm));
            _mm512_storeu_ps(probs + ti, vp);
            vl = _mm512_add_ps(vl, vp);
        }
        blk_l = rt_avx512_hsum_ps(vl);
    }
#endif
    for (; ti < blk_len; ++ti) {
        float s = scores[ti];
        float p = (s == m_new) ? 1.0f : expf(s - m_new);
        probs[ti] = p;
        blk_l += p;
    }
    return blk_l;
}

#if defined(__AVX512F__)
/* Masked AVX-512 block softmax helper dedicated to the fused D == 32 GQA-2 path. */
static inline float rt_paged_block_exp_d32_avx512(const float *scores, float *probs,
                                                  int64_t blk_len, float m_new) {
    float blk_l = 0.0f;
    int64_t ti = 0;
    if (blk_len >= 2) {
        __m512 vm = _mm512_set1_ps(m_new);
        __m512 vl = _mm512_setzero_ps();
        for (; ti + 16 <= blk_len; ti += 16) {
            __m512 vs = _mm512_loadu_ps(scores + ti);
            __m512 vp = rt_avx512_expf_neg_ps(_mm512_sub_ps(vs, vm));
            _mm512_storeu_ps(probs + ti, vp);
            vl = _mm512_add_ps(vl, vp);
        }
        int64_t rem = blk_len - ti;
        if (rem >= 2) {
            __mmask16 mk = (__mmask16)((1u << (unsigned)rem) - 1u);
            __m512 vs = _mm512_mask_loadu_ps(vm, mk, scores + ti);
            __m512 vp = rt_avx512_expf_neg_ps(_mm512_sub_ps(vs, vm));
            _mm512_mask_storeu_ps(probs + ti, mk, vp);
            vl = _mm512_mask_add_ps(vl, mk, vl, vp);
            ti = blk_len;
        }
        blk_l = rt_avx512_hsum_ps(vl);
    }
    for (; ti < blk_len; ++ti) {
        float s = scores[ti];
        float p = (s == m_new) ? 1.0f : expf(s - m_new);
        probs[ti] = p;
        blk_l += p;
    }
    return blk_l;
}
#endif

/* Single (tok, qh) paged attention head with block-online softmax and register-resident D=32/64/128 fast paths. */
static inline void rt_paged_attn_head(const float *q_row, const float *k_pool, const float *v_pool,
                                      const int32_t *bt_row, int64_t n_kv_heads, int64_t kv_h,
                                      int64_t S, int64_t D, int64_t k_limit, float scale,
                                      float *acc, double *scratch_f64, float *out_row) {
    int64_t nblk = (k_limit + S - 1) / S;
    int64_t kv_stride = S * D;
    float scores[64];
    float probs[64];

#if defined(__AVX512F__)
    if (D == 32) {
        /* Register-resident D == 32 fast path matching the exact addition/multiplication tree of
         * the general path (rt_dot4_f32_vec + rt_paged_scores_finite + rt_paged_block_exp +
         * rt_acc_add4_f32), so outputs are bit-identical to baseline with zero acc load/stores. */
        __m512 vq0 = _mm512_loadu_ps(q_row + 0);
        __m512 vq1 = _mm512_loadu_ps(q_row + 16);
        __m512 va0 = _mm512_setzero_ps(), va1 = _mm512_setzero_ps();
        __m512 vz = _mm512_setzero_ps();
        float m = -INFINITY;
        float l = 0.0f;

        for (int64_t blk = 0; blk < nblk; ++blk) {
            int64_t phys = (int64_t)bt_row[blk];
            int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
            const float *k_blk = k_pool + blk_base;
            const float *v_blk = v_pool + blk_base;
            int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

            if (blk + 1 < nblk) {
                int64_t np = (int64_t)bt_row[blk + 1];
                int64_t nb = (np * n_kv_heads + kv_h) * kv_stride;
                _mm_prefetch((const char *)(k_pool + nb), _MM_HINT_T0);
                _mm_prefetch((const char *)(v_pool + nb), _MM_HINT_T0);
            }

            int64_t ti = 0;
            for (; ti + 4 <= blk_len; ti += 4) {
                const float *k0 = k_blk + (ti + 0) * 32;
                const float *k1 = k_blk + (ti + 1) * 32;
                const float *k2 = k_blk + (ti + 2) * 32;
                const float *k3 = k_blk + (ti + 3) * 32;
                __m512 d0 = _mm512_add_ps(_mm512_add_ps(vz, _mm512_mul_ps(vq0, _mm512_loadu_ps(k0))),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(k0 + 16)));
                __m512 d1 = _mm512_add_ps(_mm512_add_ps(vz, _mm512_mul_ps(vq0, _mm512_loadu_ps(k1))),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(k1 + 16)));
                __m512 d2 = _mm512_add_ps(_mm512_add_ps(vz, _mm512_mul_ps(vq0, _mm512_loadu_ps(k2))),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(k2 + 16)));
                __m512 d3 = _mm512_add_ps(_mm512_add_ps(vz, _mm512_mul_ps(vq0, _mm512_loadu_ps(k3))),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(k3 + 16)));
                _mm_storeu_ps(scores + ti, _mm_mul_ps(rt_avx512_hsum4_ps(d0, d1, d2, d3), _mm_set1_ps(scale)));
            }
            for (; ti < blk_len; ++ti) {
                const float *kp = k_blk + ti * 32;
                __m512 d0 = _mm512_add_ps(_mm512_add_ps(vz, _mm512_mul_ps(vq0, _mm512_loadu_ps(kp))),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(kp + 16)));
                scores[ti] = rt_avx512_hsum_ps(d0) * scale;
            }

            float blk_max;
            if (!rt_paged_scores_finite(scores, blk_len, &blk_max)) goto fallback;

            float m_new;
            if (blk == 0) {
                m_new = blk_max;
            } else {
                m_new = blk_max > m ? blk_max : m;
                float alpha = m == m_new ? 1.0f : expf(m - m_new);
                if (alpha != 1.0f) {
                    __m512 valpha = _mm512_set1_ps(alpha);
                    va0 = _mm512_mul_ps(va0, valpha);
                    va1 = _mm512_mul_ps(va1, valpha);
                }
                l *= alpha;
            }
            m = m_new;
            l += rt_paged_block_exp(scores, probs, blk_len, m_new);

            ti = 0;
            for (; ti + 4 <= blk_len; ti += 4) {
                __m512 vp0 = _mm512_set1_ps(probs[ti + 0]);
                __m512 vp1 = _mm512_set1_ps(probs[ti + 1]);
                __m512 vp2 = _mm512_set1_ps(probs[ti + 2]);
                __m512 vp3 = _mm512_set1_ps(probs[ti + 3]);
                const float *v0 = v_blk + (ti + 0) * 32;
                const float *v1 = v_blk + (ti + 1) * 32;
                const float *v2 = v_blk + (ti + 2) * 32;
                const float *v3 = v_blk + (ti + 3) * 32;
                va0 = _mm512_add_ps(va0, _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + 0), vp0),
                                  _mm512_mul_ps(_mm512_loadu_ps(v1 + 0), vp1)),
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + 0), vp2),
                                  _mm512_mul_ps(_mm512_loadu_ps(v3 + 0), vp3))));
                va1 = _mm512_add_ps(va1, _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + 16), vp0),
                                  _mm512_mul_ps(_mm512_loadu_ps(v1 + 16), vp1)),
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + 16), vp2),
                                  _mm512_mul_ps(_mm512_loadu_ps(v3 + 16), vp3))));
            }
            for (; ti < blk_len; ++ti) {
                __m512 vp0 = _mm512_set1_ps(probs[ti]);
                const float *vr = v_blk + ti * 32;
                va0 = _mm512_add_ps(va0, _mm512_mul_ps(_mm512_loadu_ps(vr + 0), vp0));
                va1 = _mm512_add_ps(va1, _mm512_mul_ps(_mm512_loadu_ps(vr + 16), vp0));
            }
        }
        __m512 vl = _mm512_set1_ps(l);
        _mm512_storeu_ps(out_row + 0,  _mm512_div_ps(va0, vl));
        _mm512_storeu_ps(out_row + 16, _mm512_div_ps(va1, vl));
        if (rt_paged_out_finite(out_row, 32, l)) return;
        goto fallback;
    }
    if (D == 64) {
        __m512 vq0 = _mm512_loadu_ps(q_row + 0);
        __m512 vq1 = _mm512_loadu_ps(q_row + 16);
        __m512 vq2 = _mm512_loadu_ps(q_row + 32);
        __m512 vq3 = _mm512_loadu_ps(q_row + 48);
        __m512 va0 = _mm512_setzero_ps(), va1 = _mm512_setzero_ps();
        __m512 va2 = _mm512_setzero_ps(), va3 = _mm512_setzero_ps();
        float m = -INFINITY;
        float l = 0.0f;

        for (int64_t blk = 0; blk < nblk; ++blk) {
            int64_t phys = (int64_t)bt_row[blk];
            int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
            const float *k_blk = k_pool + blk_base;
            const float *v_blk = v_pool + blk_base;
            int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

            if (blk + 1 < nblk) {
                int64_t np = (int64_t)bt_row[blk + 1];
                int64_t nb = (np * n_kv_heads + kv_h) * kv_stride;
                _mm_prefetch((const char *)(k_pool + nb), _MM_HINT_T0);
                _mm_prefetch((const char *)(v_pool + nb), _MM_HINT_T0);
            }

            int64_t ti = 0;
            for (; ti + 4 <= blk_len; ti += 4) {
                const float *k0 = k_blk + (ti + 0) * 64;
                const float *k1 = k_blk + (ti + 1) * 64;
                const float *k2 = k_blk + (ti + 2) * 64;
                const float *k3 = k_blk + (ti + 3) * 64;
                __m512 d0 = _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k0 + 0)),
                                  _mm512_mul_ps(vq1, _mm512_loadu_ps(k0 + 16))),
                    _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k0 + 32)),
                                  _mm512_mul_ps(vq3, _mm512_loadu_ps(k0 + 48))));
                __m512 d1 = _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k1 + 0)),
                                  _mm512_mul_ps(vq1, _mm512_loadu_ps(k1 + 16))),
                    _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k1 + 32)),
                                  _mm512_mul_ps(vq3, _mm512_loadu_ps(k1 + 48))));
                __m512 d2 = _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k2 + 0)),
                                  _mm512_mul_ps(vq1, _mm512_loadu_ps(k2 + 16))),
                    _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k2 + 32)),
                                  _mm512_mul_ps(vq3, _mm512_loadu_ps(k2 + 48))));
                __m512 d3 = _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k3 + 0)),
                                  _mm512_mul_ps(vq1, _mm512_loadu_ps(k3 + 16))),
                    _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k3 + 32)),
                                  _mm512_mul_ps(vq3, _mm512_loadu_ps(k3 + 48))));
                _mm_storeu_ps(scores + ti, _mm_mul_ps(rt_avx512_hsum4_ps(d0, d1, d2, d3), _mm_set1_ps(scale)));
            }
            for (; ti < blk_len; ++ti) {
                const float *k0 = k_blk + ti * 64;
                __m512 d0 = _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k0 + 0)),
                                  _mm512_mul_ps(vq1, _mm512_loadu_ps(k0 + 16))),
                    _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k0 + 32)),
                                  _mm512_mul_ps(vq3, _mm512_loadu_ps(k0 + 48))));
                scores[ti] = rt_avx512_hsum_ps(d0) * scale;
            }

            float blk_max;
            if (!rt_paged_scores_finite(scores, blk_len, &blk_max)) goto fallback;

            float m_new;
            if (blk == 0) {
                m_new = blk_max;
            } else {
                m_new = blk_max > m ? blk_max : m;
                float alpha = m == m_new ? 1.0f : expf(m - m_new);
                if (alpha != 1.0f) {
                    __m512 valpha = _mm512_set1_ps(alpha);
                    va0 = _mm512_mul_ps(va0, valpha);
                    va1 = _mm512_mul_ps(va1, valpha);
                    va2 = _mm512_mul_ps(va2, valpha);
                    va3 = _mm512_mul_ps(va3, valpha);
                }
                l *= alpha;
            }
            m = m_new;
            l += rt_paged_block_exp(scores, probs, blk_len, m_new);

            ti = 0;
            for (; ti + 4 <= blk_len; ti += 4) {
                __m512 vp0 = _mm512_set1_ps(probs[ti + 0]);
                __m512 vp1 = _mm512_set1_ps(probs[ti + 1]);
                __m512 vp2 = _mm512_set1_ps(probs[ti + 2]);
                __m512 vp3 = _mm512_set1_ps(probs[ti + 3]);
                const float *v0 = v_blk + (ti + 0) * 64;
                const float *v1 = v_blk + (ti + 1) * 64;
                const float *v2 = v_blk + (ti + 2) * 64;
                const float *v3 = v_blk + (ti + 3) * 64;
                va0 = _mm512_add_ps(va0, _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + 0), vp0),
                                  _mm512_mul_ps(_mm512_loadu_ps(v1 + 0), vp1)),
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + 0), vp2),
                                  _mm512_mul_ps(_mm512_loadu_ps(v3 + 0), vp3))));
                va1 = _mm512_add_ps(va1, _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + 16), vp0),
                                  _mm512_mul_ps(_mm512_loadu_ps(v1 + 16), vp1)),
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + 16), vp2),
                                  _mm512_mul_ps(_mm512_loadu_ps(v3 + 16), vp3))));
                va2 = _mm512_add_ps(va2, _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + 32), vp0),
                                  _mm512_mul_ps(_mm512_loadu_ps(v1 + 32), vp1)),
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + 32), vp2),
                                  _mm512_mul_ps(_mm512_loadu_ps(v3 + 32), vp3))));
                va3 = _mm512_add_ps(va3, _mm512_add_ps(
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v0 + 48), vp0),
                                  _mm512_mul_ps(_mm512_loadu_ps(v1 + 48), vp1)),
                    _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(v2 + 48), vp2),
                                  _mm512_mul_ps(_mm512_loadu_ps(v3 + 48), vp3))));
            }
            for (; ti < blk_len; ++ti) {
                __m512 vp0 = _mm512_set1_ps(probs[ti]);
                const float *v0 = v_blk + ti * 64;
                va0 = _mm512_add_ps(va0, _mm512_mul_ps(_mm512_loadu_ps(v0 + 0), vp0));
                va1 = _mm512_add_ps(va1, _mm512_mul_ps(_mm512_loadu_ps(v0 + 16), vp0));
                va2 = _mm512_add_ps(va2, _mm512_mul_ps(_mm512_loadu_ps(v0 + 32), vp0));
                va3 = _mm512_add_ps(va3, _mm512_mul_ps(_mm512_loadu_ps(v0 + 48), vp0));
            }
        }
        __m512 vl = _mm512_set1_ps(l);
        _mm512_storeu_ps(out_row + 0, _mm512_div_ps(va0, vl));
        _mm512_storeu_ps(out_row + 16, _mm512_div_ps(va1, vl));
        _mm512_storeu_ps(out_row + 32, _mm512_div_ps(va2, vl));
        _mm512_storeu_ps(out_row + 48, _mm512_div_ps(va3, vl));
        if (!rt_paged_out_finite(out_row, D, l)) goto fallback;
        return;
    }
    if (D == 128) {
        __m512 vq0 = _mm512_loadu_ps(q_row + 0),   vq1 = _mm512_loadu_ps(q_row + 16);
        __m512 vq2 = _mm512_loadu_ps(q_row + 32),  vq3 = _mm512_loadu_ps(q_row + 48);
        __m512 vq4 = _mm512_loadu_ps(q_row + 64),  vq5 = _mm512_loadu_ps(q_row + 80);
        __m512 vq6 = _mm512_loadu_ps(q_row + 96),  vq7 = _mm512_loadu_ps(q_row + 112);
        __m512 va0 = _mm512_setzero_ps(), va1 = _mm512_setzero_ps();
        __m512 va2 = _mm512_setzero_ps(), va3 = _mm512_setzero_ps();
        __m512 va4 = _mm512_setzero_ps(), va5 = _mm512_setzero_ps();
        __m512 va6 = _mm512_setzero_ps(), va7 = _mm512_setzero_ps();
        float m = -INFINITY;
        float l = 0.0f;

        for (int64_t blk = 0; blk < nblk; ++blk) {
            int64_t phys = (int64_t)bt_row[blk];
            int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
            const float *k_blk = k_pool + blk_base;
            const float *v_blk = v_pool + blk_base;
            int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

            if (blk + 1 < nblk) {
                int64_t np = (int64_t)bt_row[blk + 1];
                int64_t nb = (np * n_kv_heads + kv_h) * kv_stride;
                _mm_prefetch((const char *)(k_pool + nb), _MM_HINT_T0);
                _mm_prefetch((const char *)(v_pool + nb), _MM_HINT_T0);
            }

            int64_t ti = 0;
            for (; ti + 2 <= blk_len; ti += 2) {
                const float *k0 = k_blk + (ti + 0) * 128;
                const float *k1 = k_blk + (ti + 1) * 128;
                __m512 a0 = _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k0 + 0)),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(k0 + 16)));
                __m512 a1 = _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k0 + 32)),
                                          _mm512_mul_ps(vq3, _mm512_loadu_ps(k0 + 48)));
                __m512 a2 = _mm512_add_ps(_mm512_mul_ps(vq4, _mm512_loadu_ps(k0 + 64)),
                                          _mm512_mul_ps(vq5, _mm512_loadu_ps(k0 + 80)));
                __m512 a3 = _mm512_add_ps(_mm512_mul_ps(vq6, _mm512_loadu_ps(k0 + 96)),
                                          _mm512_mul_ps(vq7, _mm512_loadu_ps(k0 + 112)));
                __m512 b0 = _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k1 + 0)),
                                          _mm512_mul_ps(vq1, _mm512_loadu_ps(k1 + 16)));
                __m512 b1 = _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k1 + 32)),
                                          _mm512_mul_ps(vq3, _mm512_loadu_ps(k1 + 48)));
                __m512 b2 = _mm512_add_ps(_mm512_mul_ps(vq4, _mm512_loadu_ps(k1 + 64)),
                                          _mm512_mul_ps(vq5, _mm512_loadu_ps(k1 + 80)));
                __m512 b3 = _mm512_add_ps(_mm512_mul_ps(vq6, _mm512_loadu_ps(k1 + 96)),
                                          _mm512_mul_ps(vq7, _mm512_loadu_ps(k1 + 112)));
                scores[ti + 0] = rt_avx512_hsum_ps(_mm512_add_ps(_mm512_add_ps(a0, a1),
                                                                 _mm512_add_ps(a2, a3))) * scale;
                scores[ti + 1] = rt_avx512_hsum_ps(_mm512_add_ps(_mm512_add_ps(b0, b1),
                                                                 _mm512_add_ps(b2, b3))) * scale;
            }
            for (; ti < blk_len; ++ti) {
                const float *k0 = k_blk + ti * 128;
                __m512 s01 = _mm512_add_ps(_mm512_mul_ps(vq0, _mm512_loadu_ps(k0 + 0)),
                                           _mm512_mul_ps(vq1, _mm512_loadu_ps(k0 + 16)));
                __m512 s23 = _mm512_add_ps(_mm512_mul_ps(vq2, _mm512_loadu_ps(k0 + 32)),
                                           _mm512_mul_ps(vq3, _mm512_loadu_ps(k0 + 48)));
                __m512 s45 = _mm512_add_ps(_mm512_mul_ps(vq4, _mm512_loadu_ps(k0 + 64)),
                                           _mm512_mul_ps(vq5, _mm512_loadu_ps(k0 + 80)));
                __m512 s67 = _mm512_add_ps(_mm512_mul_ps(vq6, _mm512_loadu_ps(k0 + 96)),
                                           _mm512_mul_ps(vq7, _mm512_loadu_ps(k0 + 112)));
                scores[ti] = rt_avx512_hsum_ps(_mm512_add_ps(_mm512_add_ps(s01, s23),
                                                             _mm512_add_ps(s45, s67))) * scale;
            }

            float blk_max;
            if (!rt_paged_scores_finite(scores, blk_len, &blk_max)) goto fallback;

            float m_new;
            if (blk == 0) {
                m_new = blk_max;
            } else {
                m_new = blk_max > m ? blk_max : m;
                float alpha = m == m_new ? 1.0f : expf(m - m_new);
                if (alpha != 1.0f) {
                    __m512 valpha = _mm512_set1_ps(alpha);
                    va0 = _mm512_mul_ps(va0, valpha); va1 = _mm512_mul_ps(va1, valpha);
                    va2 = _mm512_mul_ps(va2, valpha); va3 = _mm512_mul_ps(va3, valpha);
                    va4 = _mm512_mul_ps(va4, valpha); va5 = _mm512_mul_ps(va5, valpha);
                    va6 = _mm512_mul_ps(va6, valpha); va7 = _mm512_mul_ps(va7, valpha);
                }
                l *= alpha;
            }
            m = m_new;
            l += rt_paged_block_exp(scores, probs, blk_len, m_new);

            for (int64_t ti = 0; ti < blk_len; ++ti) {
                __m512 vp0 = _mm512_set1_ps(probs[ti]);
                const float *v0 = v_blk + ti * 128;
                va0 = _mm512_add_ps(va0, _mm512_mul_ps(_mm512_loadu_ps(v0 + 0), vp0));
                va1 = _mm512_add_ps(va1, _mm512_mul_ps(_mm512_loadu_ps(v0 + 16), vp0));
                va2 = _mm512_add_ps(va2, _mm512_mul_ps(_mm512_loadu_ps(v0 + 32), vp0));
                va3 = _mm512_add_ps(va3, _mm512_mul_ps(_mm512_loadu_ps(v0 + 48), vp0));
                va4 = _mm512_add_ps(va4, _mm512_mul_ps(_mm512_loadu_ps(v0 + 64), vp0));
                va5 = _mm512_add_ps(va5, _mm512_mul_ps(_mm512_loadu_ps(v0 + 80), vp0));
                va6 = _mm512_add_ps(va6, _mm512_mul_ps(_mm512_loadu_ps(v0 + 96), vp0));
                va7 = _mm512_add_ps(va7, _mm512_mul_ps(_mm512_loadu_ps(v0 + 112), vp0));
            }
        }
        __m512 vl = _mm512_set1_ps(l);
        _mm512_storeu_ps(out_row + 0,   _mm512_div_ps(va0, vl));
        _mm512_storeu_ps(out_row + 16,  _mm512_div_ps(va1, vl));
        _mm512_storeu_ps(out_row + 32,  _mm512_div_ps(va2, vl));
        _mm512_storeu_ps(out_row + 48,  _mm512_div_ps(va3, vl));
        _mm512_storeu_ps(out_row + 64,  _mm512_div_ps(va4, vl));
        _mm512_storeu_ps(out_row + 80,  _mm512_div_ps(va5, vl));
        _mm512_storeu_ps(out_row + 96,  _mm512_div_ps(va6, vl));
        _mm512_storeu_ps(out_row + 112, _mm512_div_ps(va7, vl));
        if (!rt_paged_out_finite(out_row, D, l)) goto fallback;
        return;
    }
#endif

    memset(acc, 0, (size_t)D * sizeof(float));
    float m = -INFINITY;
    float l = 0.0f;
    for (int64_t blk = 0; blk < nblk; ++blk) {
        int64_t phys = (int64_t)bt_row[blk];
        int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
        const float *k_blk = k_pool + blk_base;
        const float *v_blk = v_pool + blk_base;
        int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

        int64_t ti = 0;
        for (; ti + 4 <= blk_len; ti += 4) {
            float s0, s1, s2, s3;
            rt_dot4_f32_vec(q_row,
                            k_blk + (ti + 0) * D, k_blk + (ti + 1) * D,
                            k_blk + (ti + 2) * D, k_blk + (ti + 3) * D,
                            D, &s0, &s1, &s2, &s3);
            scores[ti + 0] = s0 * scale;
            scores[ti + 1] = s1 * scale;
            scores[ti + 2] = s2 * scale;
            scores[ti + 3] = s3 * scale;
        }
        for (; ti < blk_len; ++ti) {
            scores[ti] = rt_dot_f32_vec(q_row, k_blk + ti * D, D) * scale;
        }

        float blk_max;
        if (!rt_paged_scores_finite(scores, blk_len, &blk_max)) goto fallback;

        float m_new;
        if (blk == 0) {
            m_new = blk_max;
        } else {
            m_new = blk_max > m ? blk_max : m;
            float alpha = m == m_new ? 1.0f : expf(m - m_new);
            if (alpha != 1.0f) rt_acc_scale_f32(acc, alpha, D);
            l *= alpha;
        }
        m = m_new;
        l += rt_paged_block_exp(scores, probs, blk_len, m_new);

        ti = 0;
        for (; ti + 4 <= blk_len; ti += 4) {
            rt_acc_add4_f32(acc,
                            v_blk + (ti + 0) * D, v_blk + (ti + 1) * D,
                            v_blk + (ti + 2) * D, v_blk + (ti + 3) * D,
                            probs[ti + 0], probs[ti + 1], probs[ti + 2], probs[ti + 3], D);
        }
        for (; ti < blk_len; ++ti) {
            rt_acc_add1_f32(acc, v_blk + ti * D, probs[ti], D);
        }
    }
    for (int64_t d = 0; d < D; ++d) {
        out_row[d] = acc[d] / l;
    }
    if (rt_paged_out_finite(out_row, D, l)) return;

fallback:
    rt_paged_attn_head_f64(q_row, k_pool, v_pool, bt_row, n_kv_heads, kv_h,
                           S, D, k_limit, scale, scratch_f64, out_row);
}

#if defined(__AVX512F__)
/* Fused 4-GQA-head block-online paged attention for D=64 (4x KV cache bandwidth reduction). */
static inline void rt_paged_attn_gqa4_d64_avx512(const float *q_base, const float *k_pool, const float *v_pool,
                                                 const int32_t *bt_row, int64_t n_kv_heads, int64_t kv_h,
                                                 int64_t S, int64_t k_limit, float scale, float *out_base) {
    int64_t nblk = (k_limit + S - 1) / S;
    int64_t kv_stride = S * 64;
    _Alignas(64) float acc4[4][64];
    memset(acc4, 0, sizeof(acc4));
    float m[4] = { -INFINITY, -INFINITY, -INFINITY, -INFINITY };
    float l[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
    uint8_t bad[4] = { 0 };
    _Alignas(64) float scores[4][64];
    _Alignas(64) float probs[4][64];

    const float *q0 = q_base + 0 * 64, *q1 = q_base + 1 * 64;
    const float *q2 = q_base + 2 * 64, *q3 = q_base + 3 * 64;
    __m512 q00 = _mm512_loadu_ps(q0 + 0), q01 = _mm512_loadu_ps(q0 + 16), q02 = _mm512_loadu_ps(q0 + 32), q03 = _mm512_loadu_ps(q0 + 48);
    __m512 q10 = _mm512_loadu_ps(q1 + 0), q11 = _mm512_loadu_ps(q1 + 16), q12 = _mm512_loadu_ps(q1 + 32), q13 = _mm512_loadu_ps(q1 + 48);
    __m512 q20 = _mm512_loadu_ps(q2 + 0), q21 = _mm512_loadu_ps(q2 + 16), q22 = _mm512_loadu_ps(q2 + 32), q23 = _mm512_loadu_ps(q2 + 48);
    __m512 q30 = _mm512_loadu_ps(q3 + 0), q31 = _mm512_loadu_ps(q3 + 16), q32 = _mm512_loadu_ps(q3 + 32), q33 = _mm512_loadu_ps(q3 + 48);

    for (int64_t blk = 0; blk < nblk; ++blk) {
        int64_t phys = (int64_t)bt_row[blk];
        int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
        const float *k_blk = k_pool + blk_base;
        const float *v_blk = v_pool + blk_base;
        int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

        if (blk + 1 < nblk) {
            int64_t np = (int64_t)bt_row[blk + 1];
            int64_t nb = (np * n_kv_heads + kv_h) * kv_stride;
            _mm_prefetch((const char *)(k_pool + nb), _MM_HINT_T0);
            _mm_prefetch((const char *)(v_pool + nb), _MM_HINT_T0);
        }

        /* Phase 1: Stream each K row ONCE across all 4 Q heads. */
        for (int64_t ti = 0; ti < blk_len; ++ti) {
            const float *kr = k_blk + ti * 64;
            __m512 vk0 = _mm512_loadu_ps(kr + 0);
            __m512 vk1 = _mm512_loadu_ps(kr + 16);
            __m512 vk2 = _mm512_loadu_ps(kr + 32);
            __m512 vk3 = _mm512_loadu_ps(kr + 48);
            __m512 d0 = _mm512_add_ps(_mm512_add_ps(_mm512_mul_ps(q00, vk0), _mm512_mul_ps(q01, vk1)),
                                      _mm512_add_ps(_mm512_mul_ps(q02, vk2), _mm512_mul_ps(q03, vk3)));
            __m512 d1 = _mm512_add_ps(_mm512_add_ps(_mm512_mul_ps(q10, vk0), _mm512_mul_ps(q11, vk1)),
                                      _mm512_add_ps(_mm512_mul_ps(q12, vk2), _mm512_mul_ps(q13, vk3)));
            __m512 d2 = _mm512_add_ps(_mm512_add_ps(_mm512_mul_ps(q20, vk0), _mm512_mul_ps(q21, vk1)),
                                      _mm512_add_ps(_mm512_mul_ps(q22, vk2), _mm512_mul_ps(q23, vk3)));
            __m512 d3 = _mm512_add_ps(_mm512_add_ps(_mm512_mul_ps(q30, vk0), _mm512_mul_ps(q31, vk1)),
                                      _mm512_add_ps(_mm512_mul_ps(q32, vk2), _mm512_mul_ps(q33, vk3)));
            scores[0][ti] = rt_avx512_hsum_ps(d0) * scale;
            scores[1][ti] = rt_avx512_hsum_ps(d1) * scale;
            scores[2][ti] = rt_avx512_hsum_ps(d2) * scale;
            scores[3][ti] = rt_avx512_hsum_ps(d3) * scale;
        }

        /* Phase 2: Online softmax update + rescale per head. */
        for (int g = 0; g < 4; ++g) {
            float blk_max;
            if (bad[g] || !rt_paged_scores_finite(scores[g], blk_len, &blk_max)) {
                bad[g] = 1;
                memset(probs[g], 0, (size_t)blk_len * sizeof(float));
                continue;
            }
            float m_new;
            if (blk == 0) {
                m_new = blk_max;
            } else {
                m_new = blk_max > m[g] ? blk_max : m[g];
                float alpha = m[g] == m_new ? 1.0f : expf(m[g] - m_new);
                if (alpha != 1.0f) {
                    __m512 va = _mm512_set1_ps(alpha);
                    _mm512_store_ps(acc4[g] + 0,  _mm512_mul_ps(_mm512_load_ps(acc4[g] + 0),  va));
                    _mm512_store_ps(acc4[g] + 16, _mm512_mul_ps(_mm512_load_ps(acc4[g] + 16), va));
                    _mm512_store_ps(acc4[g] + 32, _mm512_mul_ps(_mm512_load_ps(acc4[g] + 32), va));
                    _mm512_store_ps(acc4[g] + 48, _mm512_mul_ps(_mm512_load_ps(acc4[g] + 48), va));
                }
                l[g] *= alpha;
            }
            m[g] = m_new;
            l[g] += rt_paged_block_exp(scores[g], probs[g], blk_len, m_new);
        }

        /* Phase 3: Stream each V row ONCE across all 4 head accumulators (register-resident). */
        __m512 a00 = _mm512_load_ps(acc4[0] + 0), a01 = _mm512_load_ps(acc4[0] + 16), a02 = _mm512_load_ps(acc4[0] + 32), a03 = _mm512_load_ps(acc4[0] + 48);
        __m512 a10 = _mm512_load_ps(acc4[1] + 0), a11 = _mm512_load_ps(acc4[1] + 16), a12 = _mm512_load_ps(acc4[1] + 32), a13 = _mm512_load_ps(acc4[1] + 48);
        __m512 a20 = _mm512_load_ps(acc4[2] + 0), a21 = _mm512_load_ps(acc4[2] + 16), a22 = _mm512_load_ps(acc4[2] + 32), a23 = _mm512_load_ps(acc4[2] + 48);
        __m512 a30 = _mm512_load_ps(acc4[3] + 0), a31 = _mm512_load_ps(acc4[3] + 16), a32 = _mm512_load_ps(acc4[3] + 32), a33 = _mm512_load_ps(acc4[3] + 48);
        for (int64_t ti = 0; ti < blk_len; ++ti) {
            const float *vr = v_blk + ti * 64;
            __m512 vv0 = _mm512_loadu_ps(vr + 0);
            __m512 vv1 = _mm512_loadu_ps(vr + 16);
            __m512 vv2 = _mm512_loadu_ps(vr + 32);
            __m512 vv3 = _mm512_loadu_ps(vr + 48);
            __m512 p0 = _mm512_set1_ps(probs[0][ti]);
            a00 = _mm512_add_ps(a00, _mm512_mul_ps(vv0, p0));
            a01 = _mm512_add_ps(a01, _mm512_mul_ps(vv1, p0));
            a02 = _mm512_add_ps(a02, _mm512_mul_ps(vv2, p0));
            a03 = _mm512_add_ps(a03, _mm512_mul_ps(vv3, p0));
            __m512 p1 = _mm512_set1_ps(probs[1][ti]);
            a10 = _mm512_add_ps(a10, _mm512_mul_ps(vv0, p1));
            a11 = _mm512_add_ps(a11, _mm512_mul_ps(vv1, p1));
            a12 = _mm512_add_ps(a12, _mm512_mul_ps(vv2, p1));
            a13 = _mm512_add_ps(a13, _mm512_mul_ps(vv3, p1));
            __m512 p2 = _mm512_set1_ps(probs[2][ti]);
            a20 = _mm512_add_ps(a20, _mm512_mul_ps(vv0, p2));
            a21 = _mm512_add_ps(a21, _mm512_mul_ps(vv1, p2));
            a22 = _mm512_add_ps(a22, _mm512_mul_ps(vv2, p2));
            a23 = _mm512_add_ps(a23, _mm512_mul_ps(vv3, p2));
            __m512 p3 = _mm512_set1_ps(probs[3][ti]);
            a30 = _mm512_add_ps(a30, _mm512_mul_ps(vv0, p3));
            a31 = _mm512_add_ps(a31, _mm512_mul_ps(vv1, p3));
            a32 = _mm512_add_ps(a32, _mm512_mul_ps(vv2, p3));
            a33 = _mm512_add_ps(a33, _mm512_mul_ps(vv3, p3));
        }
        _mm512_store_ps(acc4[0] + 0, a00); _mm512_store_ps(acc4[0] + 16, a01); _mm512_store_ps(acc4[0] + 32, a02); _mm512_store_ps(acc4[0] + 48, a03);
        _mm512_store_ps(acc4[1] + 0, a10); _mm512_store_ps(acc4[1] + 16, a11); _mm512_store_ps(acc4[1] + 32, a12); _mm512_store_ps(acc4[1] + 48, a13);
        _mm512_store_ps(acc4[2] + 0, a20); _mm512_store_ps(acc4[2] + 16, a21); _mm512_store_ps(acc4[2] + 32, a22); _mm512_store_ps(acc4[2] + 48, a23);
        _mm512_store_ps(acc4[3] + 0, a30); _mm512_store_ps(acc4[3] + 16, a31); _mm512_store_ps(acc4[3] + 32, a32); _mm512_store_ps(acc4[3] + 48, a33);
    }

    for (int g = 0; g < 4; ++g) {
        float *o = out_base + g * 64;
        if (!bad[g]) {
            __m512 vl = _mm512_set1_ps(l[g]);
            _mm512_storeu_ps(o + 0,  _mm512_div_ps(_mm512_load_ps(acc4[g] + 0),  vl));
            _mm512_storeu_ps(o + 16, _mm512_div_ps(_mm512_load_ps(acc4[g] + 16), vl));
            _mm512_storeu_ps(o + 32, _mm512_div_ps(_mm512_load_ps(acc4[g] + 32), vl));
            _mm512_storeu_ps(o + 48, _mm512_div_ps(_mm512_load_ps(acc4[g] + 48), vl));
            if (rt_paged_out_finite(o, 64, l[g])) continue;
        }
        rt_paged_attn_head_f64(q_base + g * 64, k_pool, v_pool, bt_row, n_kv_heads, kv_h,
                               S, 64, k_limit, scale, NULL, o);
    }
}

/* Fused 4-GQA-head block-online paged attention for D=128 (4x KV cache bandwidth reduction). */
static inline void rt_paged_attn_gqa4_d128_avx512(const float *q_base, const float *k_pool, const float *v_pool,
                                                  const int32_t *bt_row, int64_t n_kv_heads, int64_t kv_h,
                                                  int64_t S, int64_t k_limit, float scale, float *out_base) {
    int64_t nblk = (k_limit + S - 1) / S;
    int64_t kv_stride = S * 128;
    _Alignas(64) float acc4[4][128];
    memset(acc4, 0, sizeof(acc4));
    float m[4] = { -INFINITY, -INFINITY, -INFINITY, -INFINITY };
    float l[4] = { 0.0f, 0.0f, 0.0f, 0.0f };
    uint8_t bad[4] = { 0 };
    _Alignas(64) float scores[4][64];
    _Alignas(64) float probs[4][64];

    const float *q0 = q_base + 0 * 128, *q1 = q_base + 1 * 128;
    const float *q2 = q_base + 2 * 128, *q3 = q_base + 3 * 128;

    for (int64_t blk = 0; blk < nblk; ++blk) {
        int64_t phys = (int64_t)bt_row[blk];
        int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
        const float *k_blk = k_pool + blk_base;
        const float *v_blk = v_pool + blk_base;
        int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

        if (blk + 1 < nblk) {
            int64_t np = (int64_t)bt_row[blk + 1];
            int64_t nb = (np * n_kv_heads + kv_h) * kv_stride;
            _mm_prefetch((const char *)(k_pool + nb), _MM_HINT_T0);
            _mm_prefetch((const char *)(v_pool + nb), _MM_HINT_T0);
        }

        for (int64_t ti = 0; ti < blk_len; ++ti) {
            const float *kr = k_blk + ti * 128;
            __m512 d0 = _mm512_setzero_ps(), d1 = _mm512_setzero_ps();
            __m512 d2 = _mm512_setzero_ps(), d3 = _mm512_setzero_ps();
            for (int64_t c = 0; c < 128; c += 32) {
                __m512 vka = _mm512_loadu_ps(kr + c);
                __m512 vkb = _mm512_loadu_ps(kr + c + 16);
                d0 = _mm512_add_ps(d0, _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(q0 + c), vka), _mm512_mul_ps(_mm512_loadu_ps(q0 + c + 16), vkb)));
                d1 = _mm512_add_ps(d1, _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(q1 + c), vka), _mm512_mul_ps(_mm512_loadu_ps(q1 + c + 16), vkb)));
                d2 = _mm512_add_ps(d2, _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(q2 + c), vka), _mm512_mul_ps(_mm512_loadu_ps(q2 + c + 16), vkb)));
                d3 = _mm512_add_ps(d3, _mm512_add_ps(_mm512_mul_ps(_mm512_loadu_ps(q3 + c), vka), _mm512_mul_ps(_mm512_loadu_ps(q3 + c + 16), vkb)));
            }
            scores[0][ti] = rt_avx512_hsum_ps(d0) * scale;
            scores[1][ti] = rt_avx512_hsum_ps(d1) * scale;
            scores[2][ti] = rt_avx512_hsum_ps(d2) * scale;
            scores[3][ti] = rt_avx512_hsum_ps(d3) * scale;
        }

        for (int g = 0; g < 4; ++g) {
            float blk_max;
            if (bad[g] || !rt_paged_scores_finite(scores[g], blk_len, &blk_max)) {
                bad[g] = 1;
                memset(probs[g], 0, (size_t)blk_len * sizeof(float));
                continue;
            }
            float m_new;
            if (blk == 0) {
                m_new = blk_max;
            } else {
                m_new = blk_max > m[g] ? blk_max : m[g];
                float alpha = m[g] == m_new ? 1.0f : expf(m[g] - m_new);
                if (alpha != 1.0f) {
                    __m512 va = _mm512_set1_ps(alpha);
                    for (int64_t c = 0; c < 128; c += 16)
                        _mm512_store_ps(acc4[g] + c, _mm512_mul_ps(_mm512_load_ps(acc4[g] + c), va));
                }
                l[g] *= alpha;
            }
            m[g] = m_new;
            l[g] += rt_paged_block_exp(scores[g], probs[g], blk_len, m_new);
        }

        for (int64_t c = 0; c < 128; c += 64) {
            __m512 a00 = _mm512_load_ps(acc4[0] + c + 0), a01 = _mm512_load_ps(acc4[0] + c + 16), a02 = _mm512_load_ps(acc4[0] + c + 32), a03 = _mm512_load_ps(acc4[0] + c + 48);
            __m512 a10 = _mm512_load_ps(acc4[1] + c + 0), a11 = _mm512_load_ps(acc4[1] + c + 16), a12 = _mm512_load_ps(acc4[1] + c + 32), a13 = _mm512_load_ps(acc4[1] + c + 48);
            __m512 a20 = _mm512_load_ps(acc4[2] + c + 0), a21 = _mm512_load_ps(acc4[2] + c + 16), a22 = _mm512_load_ps(acc4[2] + c + 32), a23 = _mm512_load_ps(acc4[2] + c + 48);
            __m512 a30 = _mm512_load_ps(acc4[3] + c + 0), a31 = _mm512_load_ps(acc4[3] + c + 16), a32 = _mm512_load_ps(acc4[3] + c + 32), a33 = _mm512_load_ps(acc4[3] + c + 48);
            for (int64_t ti = 0; ti < blk_len; ++ti) {
                const float *vr = v_blk + ti * 128 + c;
                __m512 vv0 = _mm512_loadu_ps(vr + 0), vv1 = _mm512_loadu_ps(vr + 16);
                __m512 vv2 = _mm512_loadu_ps(vr + 32), vv3 = _mm512_loadu_ps(vr + 48);
                __m512 p0 = _mm512_set1_ps(probs[0][ti]);
                a00 = _mm512_add_ps(a00, _mm512_mul_ps(vv0, p0)); a01 = _mm512_add_ps(a01, _mm512_mul_ps(vv1, p0));
                a02 = _mm512_add_ps(a02, _mm512_mul_ps(vv2, p0)); a03 = _mm512_add_ps(a03, _mm512_mul_ps(vv3, p0));
                __m512 p1 = _mm512_set1_ps(probs[1][ti]);
                a10 = _mm512_add_ps(a10, _mm512_mul_ps(vv0, p1)); a11 = _mm512_add_ps(a11, _mm512_mul_ps(vv1, p1));
                a12 = _mm512_add_ps(a12, _mm512_mul_ps(vv2, p1)); a13 = _mm512_add_ps(a13, _mm512_mul_ps(vv3, p1));
                __m512 p2 = _mm512_set1_ps(probs[2][ti]);
                a20 = _mm512_add_ps(a20, _mm512_mul_ps(vv0, p2)); a21 = _mm512_add_ps(a21, _mm512_mul_ps(vv1, p2));
                a22 = _mm512_add_ps(a22, _mm512_mul_ps(vv2, p2)); a23 = _mm512_add_ps(a23, _mm512_mul_ps(vv3, p2));
                __m512 p3 = _mm512_set1_ps(probs[3][ti]);
                a30 = _mm512_add_ps(a30, _mm512_mul_ps(vv0, p3)); a31 = _mm512_add_ps(a31, _mm512_mul_ps(vv1, p3));
                a32 = _mm512_add_ps(a32, _mm512_mul_ps(vv2, p3)); a33 = _mm512_add_ps(a33, _mm512_mul_ps(vv3, p3));
            }
            _mm512_store_ps(acc4[0] + c + 0, a00); _mm512_store_ps(acc4[0] + c + 16, a01); _mm512_store_ps(acc4[0] + c + 32, a02); _mm512_store_ps(acc4[0] + c + 48, a03);
            _mm512_store_ps(acc4[1] + c + 0, a10); _mm512_store_ps(acc4[1] + c + 16, a11); _mm512_store_ps(acc4[1] + c + 32, a12); _mm512_store_ps(acc4[1] + c + 48, a13);
            _mm512_store_ps(acc4[2] + c + 0, a20); _mm512_store_ps(acc4[2] + c + 16, a21); _mm512_store_ps(acc4[2] + c + 32, a22); _mm512_store_ps(acc4[2] + c + 48, a23);
            _mm512_store_ps(acc4[3] + c + 0, a30); _mm512_store_ps(acc4[3] + c + 16, a31); _mm512_store_ps(acc4[3] + c + 32, a32); _mm512_store_ps(acc4[3] + c + 48, a33);
        }
    }

    for (int g = 0; g < 4; ++g) {
        float *o = out_base + g * 128;
        if (!bad[g]) {
            __m512 vl = _mm512_set1_ps(l[g]);
            for (int64_t c = 0; c < 128; c += 16)
                _mm512_storeu_ps(o + c, _mm512_div_ps(_mm512_load_ps(acc4[g] + c), vl));
            if (rt_paged_out_finite(o, 128, l[g])) continue;
        }
        rt_paged_attn_head_f64(q_base + g * 128, k_pool, v_pool, bt_row, n_kv_heads, kv_h,
                               S, 128, k_limit, scale, NULL, o);
    }
}

/* Fused 2-head GQA paged attention kernel for D == 32: keeps both Q heads and both 32-lane
 * accumulators in 8 ZMM registers, reads each K/V block once for both heads, and packs both
 * heads' softmax exponentials into a single 16-lane AVX-512 exp call whenever blk_len <= 8. */
static inline void rt_paged_attn_gqa2_d32_avx512(const float *q_base, const float *k_pool, const float *v_pool,
                                                 const int32_t *bt_row, int64_t n_kv_heads, int64_t kv_h,
                                                 int64_t S, int64_t k_limit, float scale, float *out_base) {
    int64_t nblk = (k_limit + S - 1) / S;
    int64_t kv_stride = S * 32;
    __m512 q00 = _mm512_loadu_ps(q_base + 0),  q01 = _mm512_loadu_ps(q_base + 16);
    __m512 q10 = _mm512_loadu_ps(q_base + 32), q11 = _mm512_loadu_ps(q_base + 48);
    __m512 a00 = _mm512_setzero_ps(), a01 = _mm512_setzero_ps();
    __m512 a10 = _mm512_setzero_ps(), a11 = _mm512_setzero_ps();
    float m0 = -INFINITY, m1 = -INFINITY;
    float l0 = 0.0f, l1 = 0.0f;
    bool fb0 = false, fb1 = false;
    _Alignas(64) float sc0[64], sc1[64], pr0[64], pr1[64];

    for (int64_t blk = 0; blk < nblk; ++blk) {
        int64_t phys = (int64_t)bt_row[blk];
        int64_t blk_base = (phys * n_kv_heads + kv_h) * kv_stride;
        const float *k_blk = k_pool + blk_base;
        const float *v_blk = v_pool + blk_base;
        int64_t blk_len = (blk + 1 < nblk) ? S : (k_limit - blk * S);

        if (blk + 1 < nblk) {
            int64_t np = (int64_t)bt_row[blk + 1];
            int64_t nb = (np * n_kv_heads + kv_h) * kv_stride;
            _mm_prefetch((const char *)(k_pool + nb), _MM_HINT_T0);
            _mm_prefetch((const char *)(v_pool + nb), _MM_HINT_T0);
        }

        int64_t ti = 0;
        for (; ti + 4 <= blk_len; ti += 4) {
            const float *k0 = k_blk + (ti + 0) * 32;
            const float *k1 = k_blk + (ti + 1) * 32;
            const float *k2 = k_blk + (ti + 2) * 32;
            const float *k3 = k_blk + (ti + 3) * 32;
            __m512 k0a = _mm512_loadu_ps(k0), k0b = _mm512_loadu_ps(k0 + 16);
            __m512 k1a = _mm512_loadu_ps(k1), k1b = _mm512_loadu_ps(k1 + 16);
            __m512 k2a = _mm512_loadu_ps(k2), k2b = _mm512_loadu_ps(k2 + 16);
            __m512 k3a = _mm512_loadu_ps(k3), k3b = _mm512_loadu_ps(k3 + 16);
            __m128 vscale = _mm_set1_ps(scale);
            _mm_storeu_ps(sc0 + ti, _mm_mul_ps(rt_avx512_hsum4_ps(
                _mm512_fmadd_ps(q01, k0b, _mm512_mul_ps(q00, k0a)),
                _mm512_fmadd_ps(q01, k1b, _mm512_mul_ps(q00, k1a)),
                _mm512_fmadd_ps(q01, k2b, _mm512_mul_ps(q00, k2a)),
                _mm512_fmadd_ps(q01, k3b, _mm512_mul_ps(q00, k3a))), vscale));
            _mm_storeu_ps(sc1 + ti, _mm_mul_ps(rt_avx512_hsum4_ps(
                _mm512_fmadd_ps(q11, k0b, _mm512_mul_ps(q10, k0a)),
                _mm512_fmadd_ps(q11, k1b, _mm512_mul_ps(q10, k1a)),
                _mm512_fmadd_ps(q11, k2b, _mm512_mul_ps(q10, k2a)),
                _mm512_fmadd_ps(q11, k3b, _mm512_mul_ps(q10, k3a))), vscale));
        }
        for (; ti < blk_len; ++ti) {
            const float *kp = k_blk + ti * 32;
            __m512 ka = _mm512_loadu_ps(kp), kb = _mm512_loadu_ps(kp + 16);
            sc0[ti] = rt_avx512_hsum_ps(_mm512_fmadd_ps(q01, kb, _mm512_mul_ps(q00, ka))) * scale;
            sc1[ti] = rt_avx512_hsum_ps(_mm512_fmadd_ps(q11, kb, _mm512_mul_ps(q10, ka))) * scale;
        }

        float bm0 = -INFINITY, bm1 = -INFINITY;
        for (int64_t j = 0; j < blk_len; ++j) {
            if (!fb0) {
                float s = sc0[j];
                if (!isfinite(s)) fb0 = true;
                else if (s > bm0) bm0 = s;
            }
            if (!fb1) {
                float s = sc1[j];
                if (!isfinite(s)) fb1 = true;
                else if (s > bm1) bm1 = s;
            }
        }

        float bl0 = 0.0f, bl1 = 0.0f;
        float al0 = 1.0f, al1 = 1.0f;
        float mn0 = m0, mn1 = m1;
        if (!fb0) {
            mn0 = (bm0 > m0) ? bm0 : m0;
            al0 = (m0 == -INFINITY) ? 0.0f : ((m0 == mn0) ? 1.0f : expf(m0 - mn0));
            if (al0 != 1.0f) {
                __m512 va = _mm512_set1_ps(al0);
                a00 = _mm512_mul_ps(a00, va);
                a01 = _mm512_mul_ps(a01, va);
            }
        }
        if (!fb1) {
            mn1 = (bm1 > m1) ? bm1 : m1;
            al1 = (m1 == -INFINITY) ? 0.0f : ((m1 == mn1) ? 1.0f : expf(m1 - mn1));
            if (al1 != 1.0f) {
                __m512 va = _mm512_set1_ps(al1);
                a10 = _mm512_mul_ps(a10, va);
                a11 = _mm512_mul_ps(a11, va);
            }
        }

        if (!fb0 && !fb1 && blk_len <= 8) {
            /* Pack both heads' scores (lanes 0..blk_len-1 and 8..8+blk_len-1) into one exp call. */
            _Alignas(64) float diff16[16];
            for (int64_t j = 0; j < blk_len; ++j) {
                diff16[j]     = sc0[j] - mn0;
                diff16[8 + j] = sc1[j] - mn1;
            }
            for (int64_t j = blk_len; j < 8; ++j) {
                diff16[j] = 0.0f;
                diff16[8 + j] = 0.0f;
            }
            _Alignas(64) float exp16[16];
            _mm512_store_ps(exp16, rt_avx512_expf_neg_ps(_mm512_load_ps(diff16)));
            for (int64_t j = 0; j < blk_len; ++j) {
                float p0 = exp16[j], p1 = exp16[8 + j];
                bl0 += p0;
                bl1 += p1;
                const float *vr = v_blk + j * 32;
                __m512 vv0 = _mm512_loadu_ps(vr + 0), vv1 = _mm512_loadu_ps(vr + 16);
                __m512 vp0 = _mm512_set1_ps(p0), vp1 = _mm512_set1_ps(p1);
                a00 = _mm512_fmadd_ps(vp0, vv0, a00); a01 = _mm512_fmadd_ps(vp0, vv1, a01);
                a10 = _mm512_fmadd_ps(vp1, vv0, a10); a11 = _mm512_fmadd_ps(vp1, vv1, a11);
            }
            l0 = l0 * al0 + bl0; m0 = mn0;
            l1 = l1 * al1 + bl1; m1 = mn1;
        } else {
            if (!fb0) bl0 = rt_paged_block_exp_d32_avx512(sc0, pr0, blk_len, mn0);
            if (!fb1) bl1 = rt_paged_block_exp_d32_avx512(sc1, pr1, blk_len, mn1);
            for (int64_t j = 0; j < blk_len; ++j) {
                const float *vr = v_blk + j * 32;
                __m512 vv0 = _mm512_loadu_ps(vr + 0), vv1 = _mm512_loadu_ps(vr + 16);
                if (!fb0) {
                    __m512 vp0 = _mm512_set1_ps(pr0[j]);
                    a00 = _mm512_fmadd_ps(vp0, vv0, a00); a01 = _mm512_fmadd_ps(vp0, vv1, a01);
                }
                if (!fb1) {
                    __m512 vp1 = _mm512_set1_ps(pr1[j]);
                    a10 = _mm512_fmadd_ps(vp1, vv0, a10); a11 = _mm512_fmadd_ps(vp1, vv1, a11);
                }
            }
            if (!fb0) { l0 = l0 * al0 + bl0; m0 = mn0; }
            if (!fb1) { l1 = l1 * al1 + bl1; m1 = mn1; }
        }
    }

    if (!fb0) {
        __m512 vl0 = _mm512_set1_ps(l0);
        _mm512_storeu_ps(out_base + 0,  _mm512_div_ps(a00, vl0));
        _mm512_storeu_ps(out_base + 16, _mm512_div_ps(a01, vl0));
        if (!rt_paged_out_finite(out_base, 32, l0)) fb0 = true;
    }
    if (fb0) {
        rt_paged_attn_head_f64(q_base, k_pool, v_pool, bt_row, n_kv_heads, kv_h,
                               S, 32, k_limit, scale, NULL, out_base);
    }
    if (!fb1) {
        __m512 vl1 = _mm512_set1_ps(l1);
        _mm512_storeu_ps(out_base + 32, _mm512_div_ps(a10, vl1));
        _mm512_storeu_ps(out_base + 48, _mm512_div_ps(a11, vl1));
        if (!rt_paged_out_finite(out_base + 32, 32, l1)) fb1 = true;
    }
    if (fb1) {
        rt_paged_attn_head_f64(q_base + 32, k_pool, v_pool, bt_row, n_kv_heads, kv_h,
                               S, 32, k_limit, scale, NULL, out_base + 32);
    }
}
#endif

static void rt_paged_attn_worker(void *arg, int tid, int nthreads) {
    RtPagedAttnTask *t = (RtPagedAttnTask *)arg;
    int64_t n_heads = t->n_heads;
    int64_t n_kv_heads = t->n_kv_heads;
    int64_t gqa_ratio = n_heads / n_kv_heads;
    int64_t S = t->block_size;
    int64_t D = t->head_dim;
    int64_t max_blk = t->max_blocks_per_seq;
    float scale = t->scale;
    float stack_acc[256];
    float *acc = t->scratch ? (t->scratch + (size_t)tid * (size_t)D) : stack_acc;
    double *scratch_f64 = t->scratch_f64 ? (t->scratch_f64 + (size_t)tid * (size_t)D) : NULL;

    int64_t total_kv_work = t->total_tokens * n_kv_heads;
    /* rt_op_paged_attn never runs more threads than KV work items under GQA, so the path (and every
     * output bit) depends only on the shapes, never on the thread count. */
    if (gqa_ratio > 1) {
        int64_t w0 = (total_kv_work * tid) / nthreads;
        int64_t w1 = (total_kv_work * (tid + 1)) / nthreads;
        for (int64_t w = w0; w < w1; ++w) {
            int64_t tok = w / n_kv_heads;
            int64_t kv_h = w % n_kv_heads;
            int64_t b = t->tok_to_b[tok];
            int64_t qlocal = t->tok_to_qlocal[tok];
            int64_t sl = (int64_t)t->seq_lens[b];
            int64_t ql = (int64_t)t->q_lens[b];
            int64_t q_abs = sl - ql + qlocal;
            int64_t k_limit = t->causal ? (q_abs + 1) : sl;
            const int32_t *bt_row = t->block_table + b * max_blk;
            int64_t qh0 = kv_h * gqa_ratio;
            int64_t g = 0;
#if defined(__AVX512F__)
            if (D == 32) {
                for (; g + 2 <= gqa_ratio; g += 2) {
                    int64_t qh = qh0 + g;
                    rt_paged_attn_gqa2_d32_avx512(t->q + (tok * n_heads + qh) * 32,
                                                  t->k_pool, t->v_pool, bt_row,
                                                  n_kv_heads, kv_h, S, k_limit, scale,
                                                  t->out + (tok * n_heads + qh) * 32);
                }
            } else if (D == 64) {
                for (; g + 4 <= gqa_ratio; g += 4) {
                    int64_t qh = qh0 + g;
                    rt_paged_attn_gqa4_d64_avx512(t->q + (tok * n_heads + qh) * 64,
                                                  t->k_pool, t->v_pool, bt_row,
                                                  n_kv_heads, kv_h, S, k_limit, scale,
                                                  t->out + (tok * n_heads + qh) * 64);
                }
            } else if (D == 128) {
                for (; g + 4 <= gqa_ratio; g += 4) {
                    int64_t qh = qh0 + g;
                    rt_paged_attn_gqa4_d128_avx512(t->q + (tok * n_heads + qh) * 128,
                                                   t->k_pool, t->v_pool, bt_row,
                                                   n_kv_heads, kv_h, S, k_limit, scale,
                                                   t->out + (tok * n_heads + qh) * 128);
                }
            }
#endif
            for (; g < gqa_ratio; ++g) {
                int64_t qh = qh0 + g;
                const float *q_row = t->q + (tok * n_heads + qh) * D;
                float *out_row = t->out + (tok * n_heads + qh) * D;
                rt_paged_attn_head(q_row, t->k_pool, t->v_pool, bt_row,
                                   n_kv_heads, kv_h, S, D, k_limit, scale, acc, scratch_f64, out_row);
            }
        }
        return;
    }

    int64_t total_work = t->total_tokens * n_heads;
    int64_t w0 = (total_work * tid) / nthreads;
    int64_t w1 = (total_work * (tid + 1)) / nthreads;
    for (int64_t w = w0; w < w1; ++w) {
        int64_t tok = w / n_heads;
        int64_t qh = w % n_heads;
        int64_t kv_h = qh / gqa_ratio;
        int64_t b = t->tok_to_b[tok];
        int64_t qlocal = t->tok_to_qlocal[tok];
        int64_t sl = (int64_t)t->seq_lens[b];
        int64_t ql = (int64_t)t->q_lens[b];
        int64_t q_abs = sl - ql + qlocal;
        int64_t k_limit = t->causal ? (q_abs + 1) : sl;
        const float *q_row = t->q + (tok * n_heads + qh) * D;
        const int32_t *bt_row = t->block_table + b * max_blk;
        float *out_row = t->out + (tok * n_heads + qh) * D;
        rt_paged_attn_head(q_row, t->k_pool, t->v_pool, bt_row,
                           n_kv_heads, kv_h, S, D, k_limit, scale, acc, scratch_f64, out_row);
    }
}

static bool rt_op_paged_attn(RtState *st,
                             const RtSlot *q, const RtSlot *kp, const RtSlot *vp,
                             const RtSlot *bt, const RtSlot *qlens, const RtSlot *seqlens,
                             int64_t batch, int64_t n_heads, int64_t n_kv_heads,
                             int64_t max_blocks_per_seq, int64_t causal, float scale,
                             uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda ||
        (q && q->is_cuda) || (kp && kp->is_cuda) || (vp && vp->is_cuda) ||
        (bt && bt->is_cuda) || (qlens && qlens->is_cuda) || (seqlens && seqlens->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "UNSUPPORTED_BACKEND", "PAGED_ATTN is CPU-only");
    if (!q || !kp || !vp || !bt || !qlens || !seqlens)
        return rt_op_err(errcode, errbuf, errsz, "BAD_HANDLE", "invalid PAGED_ATTN input handle");
    if (!kp->is_kv_pool || !vp->is_kv_pool)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "k_pool and v_pool must be KV_POOL_ALLOC slots");
    if (q->dtype != DT_F32 || kp->dtype != DT_F32 || vp->dtype != DT_F32 ||
        bt->dtype != DT_I32 || qlens->dtype != DT_I32 || seqlens->dtype != DT_I32)
        return rt_op_err(errcode, errbuf, errsz, "BAD_DTYPE", "PAGED_ATTN expects f32 Q/K/V and i32 metadata");
    if (kp->kv_meta.num_blocks != vp->kv_meta.num_blocks ||
        kp->kv_meta.n_kv_heads != vp->kv_meta.n_kv_heads ||
        kp->kv_meta.block_size != vp->kv_meta.block_size ||
        kp->kv_meta.head_dim != vp->kv_meta.head_dim)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "k_pool and v_pool metadata mismatch");
    if (!isfinite(scale))
        return rt_op_err(errcode, errbuf, errsz, "NON_FINITE", "PAGED_ATTN scale must be finite");
    if (batch < 1 || n_heads < 1 || n_kv_heads < 1 ||
        (n_heads % n_kv_heads) != 0 || n_kv_heads != kp->kv_meta.n_kv_heads ||
        max_blocks_per_seq < 1 || (causal != 0 && causal != 1) || !(scale > 0.0f))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "invalid PAGED_ATTN parameters");

    int64_t B = kp->kv_meta.num_blocks;
    int64_t S = kp->kv_meta.block_size;
    int64_t D = kp->kv_meta.head_dim;

    int64_t bt_numel = 0, max_seq_cap = 0;
    if (__builtin_mul_overflow(batch, max_blocks_per_seq, &bt_numel) ||
        __builtin_mul_overflow(max_blocks_per_seq, S, &max_seq_cap))
        return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "PAGED_ATTN block_table size overflow");
    if (qlens->numel != batch || seqlens->numel != batch || bt->numel != bt_numel)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "PAGED_ATTN metadata shape mismatch");

    const int32_t *ql_p = (const int32_t *)qlens->host_ptr;
    const int32_t *sl_p = (const int32_t *)seqlens->host_ptr;
    const int32_t *bt_p = (const int32_t *)bt->host_ptr;

    /* pb = {batch, B, S, max_blocks_per_seq, max_seq_cap | total_tokens, attn_work bits} */
    int64_t pb[7] = {batch, B, S, max_blocks_per_seq, max_seq_cap, 0, 0};
    int64_t prc = mlops_rc_norm(mlops_paged_attn_validate(ql_p, batch * 4, sl_p, batch * 4, bt_p, bt_numel * 4, pb,
                                                          (int64_t)sizeof pb));
    if (prc == -2) return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "total_tokens overflow");
    if (prc == -3) return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "in-range block_table entry out of bounds");
    if (prc < 0) return rt_op_err(errcode, errbuf, errsz, "BAD_ARGS", "invalid q_lens/seq_lens entry");
    int64_t total_tokens = pb[5];
    double attn_work = 0.0;
    memcpy(&attn_work, &pb[6], sizeof attn_work);

    int64_t th = 0, q_numel = 0;
    if (__builtin_mul_overflow(total_tokens, n_heads, &th) ||
        __builtin_mul_overflow(th, D, &q_numel))
        return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "PAGED_ATTN Q/output numel overflow");
    if (q->numel != q_numel)
        return rt_op_err(errcode, errbuf, errsz, "BAD_SHAPE", "Q numel != total_tokens * n_heads * head_dim");

    int64_t stack_t2b[256];
    int64_t stack_t2q[256];
    int64_t *tok_to_b = NULL;
    int64_t *tok_to_qlocal = NULL;
    bool heap_tokmap = false;
    if (total_tokens <= 256) {
        tok_to_b = stack_t2b;
        tok_to_qlocal = stack_t2q;
    } else {
        tok_to_b = (int64_t *)malloc((size_t)total_tokens * sizeof(int64_t));
        tok_to_qlocal = (int64_t *)malloc((size_t)total_tokens * sizeof(int64_t));
        heap_tokmap = true;
        if (!tok_to_b || !tok_to_qlocal) {
            free(tok_to_b); free(tok_to_qlocal);
            return rt_op_err(errcode, errbuf, errsz, "OOM", "PAGED_ATTN token map OOM");
        }
    }
    int64_t cursor = 0;
    for (int64_t b = 0; b < batch; ++b) {
        int64_t ql = (int64_t)ql_p[b];
        for (int64_t j = 0; j < ql; ++j) {
            tok_to_b[cursor] = b;
            tok_to_qlocal[cursor] = j;
            cursor++;
        }
    }

    /* Score + value FMAs per (query, key, lane). Decode attention (one query row, every KV head) is a
     * serial step between bandwidth-bound GEMVs, so it splits across KV heads from 64K FMAs on (32K per
     * thread); each (token, KV head) unit is still computed whole by one thread, so outputs never
     * depend on the thread count. */
    int64_t par_units = (n_heads / n_kv_heads > 1) ? total_tokens * n_kv_heads : th;
    double attn_fmas = attn_work * (double)n_heads * (double)D * 2.0;
    int max_t = rt_qop_threads(attn_fmas, par_units);
    if (max_t == 1 && attn_fmas >= 65536.0 && par_units >= 2) {
        double want = attn_fmas / 32768.0;
        int64_t tw = want >= (double)RT_POOL_MAX_THREADS ? RT_POOL_MAX_THREADS : (int64_t)want;
        max_t = (int)(tw < par_units ? tw : par_units);
        if (max_t < 1) max_t = 1;
    }
    float *scratch = NULL;
    double *scratch_f64 = NULL;
    /* Wide heads (D > 256) need per-thread scratch; small totals live on this stack frame. */
    float stack_scratch[2048];
    double stack_scratch_f64[2048];
    bool heap_scratch = false;
    if (D > 256 && (int64_t)max_t * D <= 2048) {
        scratch = stack_scratch;
        scratch_f64 = stack_scratch_f64;
    } else if (D > 256) {
        heap_scratch = true;
        size_t sc_cnt, sc_bytes, sc_f64_bytes;
        if (__builtin_mul_overflow((size_t)max_t, (size_t)D, &sc_cnt) ||
            __builtin_mul_overflow(sc_cnt, sizeof(*scratch), &sc_bytes) ||
            __builtin_mul_overflow(sc_cnt, sizeof(*scratch_f64), &sc_f64_bytes)) {
            if (heap_tokmap) { free(tok_to_b); free(tok_to_qlocal); }
            return rt_op_err(errcode, errbuf, errsz, "OVERFLOW", "PAGED_ATTN scratch overflow");
        }
        scratch = (float *)malloc(sc_bytes);
        scratch_f64 = (double *)malloc(sc_f64_bytes);
        if (!scratch || !scratch_f64) {
            free(scratch);
            free(scratch_f64);
            if (heap_tokmap) { free(tok_to_b); free(tok_to_qlocal); }
            return rt_op_err(errcode, errbuf, errsz, "OOM", "PAGED_ATTN scratch OOM");
        }
    }

    int slot = rt_alloc_slot_ex(st, DT_F32, q_numel, false, out_h, errbuf, errsz);
    if (slot < 0) {
        if (heap_scratch) { free(scratch); free(scratch_f64); }
        if (heap_tokmap) { free(tok_to_b); free(tok_to_qlocal); }
        return rt_op_err(errcode, NULL, 0, "OOM", "");
    }
    RtSlot *out = &st->slots[slot];

    RtPagedAttnTask task;
    task.q = (const float *)q->host_ptr;
    task.k_pool = (const float *)kp->host_ptr;
    task.v_pool = (const float *)vp->host_ptr;
    task.block_table = bt_p;
    task.q_lens = ql_p;
    task.seq_lens = sl_p;
    task.tok_to_b = tok_to_b;
    task.tok_to_qlocal = tok_to_qlocal;
    task.out = (float *)out->host_ptr;
    task.scratch = scratch;
    task.scratch_f64 = scratch_f64;
    task.total_tokens = total_tokens;
    task.n_heads = n_heads;
    task.n_kv_heads = n_kv_heads;
    task.block_size = S;
    task.head_dim = D;
    task.max_blocks_per_seq = max_blocks_per_seq;
    task.causal = (causal != 0);
    task.scale = scale;

    rt_pool_run(&st->pool, max_t, rt_paged_attn_worker, &task);

    if (heap_scratch) { free(scratch); free(scratch_f64); }
    if (heap_tokmap) { free(tok_to_b); free(tok_to_qlocal); }
    return true;
}

static inline int64_t rt_read_idx_elem(const RtSlot *s, int64_t i) {
    return (s->dtype == DT_I32) ? (int64_t)((const int32_t *)s->host_ptr)[i]
                                : ((const int64_t *)s->host_ptr)[i];
}

/* 13. Fused CSR EmbeddingBag forward (sum / mean / weighted sum, matches torch.nn.functional.embedding_bag) */
static bool rt_op_embedding_bag(RtState *st, const RtSlot *table, const RtSlot *values,
                                const RtSlot *offsets, const RtSlot *weights,
                                int64_t V, int64_t B, int64_t D, int mode,
                                uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (table && table->is_cuda) || (values && values->is_cuda) ||
        (offsets && offsets->is_cuda) || (weights && weights->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t vd = 0, bd = 0;
    if (!table || !values || !offsets ||
        (table->dtype != DT_F32 && table->dtype != DT_F64 && table->dtype != DT_F16 && table->dtype != DT_BF16) ||
        (values->dtype != DT_I32 && values->dtype != DT_I64) ||
        (offsets->dtype != DT_I32 && offsets->dtype != DT_I64) ||
        (weights && (weights->dtype != table->dtype || weights->numel < values->numel)) ||
        (weights && mode != 0) ||
        (mode != 0 && mode != 1) ||
        V < 0 || B < 0 || D < 0 || B >= offsets->numel ||
        __builtin_mul_overflow(V, D, &vd) || __builtin_mul_overflow(B, D, &bd) ||
        table->numel < vd)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid embedding_bag args");

    /* Validate the offsets and every referenced value index up front so D == 0 and V == 0 fail closed on OOB. */
    int64_t vrc = rt_csr_check(offsets, B, values->numel, values, V);
    if (vrc < 0)
        return rt_op_err(errcode, errbuf, errsz, "OOB", vrc == -1 ? "embedding_bag offset out of bounds"
                         : vrc == -3 ? "embedding_bag non-monotonic or OOB offset" : "embedding_bag value index out of bounds");

    int slot = rt_alloc_slot(st, table->dtype, bd, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (bd == 0) return true;

    if (table->dtype == DT_F32) {
        const float *tp = (const float *)table->host_ptr;
        const float *wp = weights ? (const float *)weights->host_ptr : NULL;
        float *op = (float *)out->host_ptr;
        for (int64_t b = 0; b < B; ++b) {
            int64_t s0 = rt_read_idx_elem(offsets, b);
            int64_t s1 = rt_read_idx_elem(offsets, b + 1);
            float *dst = op + b * D;
            for (int64_t k = s0; k < s1; ++k) {
                const float *src = tp + rt_read_idx_elem(values, k) * D;
                int64_t d = 0;
                if (!wp) {
#if defined(__AVX512F__)
                    for (; d + 16 <= D; d += 16) {
                        __m512 acc = _mm512_loadu_ps(dst + d);
                        __m512 row = _mm512_loadu_ps(src + d);
                        _mm512_storeu_ps(dst + d, _mm512_add_ps(acc, row));
                    }
#endif
                    for (; d < D; ++d) dst[d] += src[d];
                } else {
                    float w = wp[k];
#if defined(__AVX512F__)
                    __m512 wv = _mm512_set1_ps(w);
                    for (; d + 16 <= D; d += 16) {
                        __m512 acc = _mm512_loadu_ps(dst + d);
                        __m512 row = _mm512_loadu_ps(src + d);
                        _mm512_storeu_ps(dst + d, _mm512_add_ps(acc, _mm512_mul_ps(row, wv)));
                    }
#endif
                    for (; d < D; ++d) dst[d] += src[d] * w;
                }
            }
            if (mode == 1 && (s1 - s0) > 1) {
                float inv = 1.0f / (float)(s1 - s0);
                int64_t d = 0;
#if defined(__AVX512F__)
                __m512 iv = _mm512_set1_ps(inv);
                for (; d + 16 <= D; d += 16)
                    _mm512_storeu_ps(dst + d, _mm512_mul_ps(_mm512_loadu_ps(dst + d), iv));
#endif
                for (; d < D; ++d) dst[d] *= inv;
            }
        }
    } else if (table->dtype == DT_F16 || table->dtype == DT_BF16) {
        const uint16_t *tp = (const uint16_t *)table->host_ptr, *wp = weights ? (const uint16_t *)weights->host_ptr : NULL;
        uint16_t *op = (uint16_t *)out->host_ptr;
        bool bf = (table->dtype == DT_BF16);
        float sbuf[256], *acc = (D <= 256) ? sbuf : (float *)malloc((size_t)D * sizeof(float));
        if (!acc) { rt_free_slot_idx(st, slot); *out_h = 0; return rt_op_err(errcode, errbuf, errsz, "ERR_OOM", "oom"); }
        for (int64_t b = 0; b < B; ++b) {
            int64_t s0 = rt_read_idx_elem(offsets, b), s1 = rt_read_idx_elem(offsets, b + 1);
            if (s0 == s1) continue;
            memset(acc, 0, (size_t)D * sizeof(float));
            for (int64_t k = s0; k < s1; ++k) {
                const uint16_t *src = tp + rt_read_idx_elem(values, k) * D;
                float w = wp ? (bf ? rt_bf16_to_f32(wp[k]) : rt_f16_to_f32(wp[k])) : 1.0f;
                for (int64_t d = 0; d < D; ++d) {
                    float v = bf ? rt_bf16_to_f32(src[d]) : rt_f16_to_f32(src[d]);
                    acc[d] += wp ? (v * w) : v;
                }
            }
            if (mode == 1 && (s1 - s0) > 1) { float inv = 1.0f / (float)(s1 - s0); for (int64_t d = 0; d < D; ++d) acc[d] *= inv; }
            uint16_t *dst = op + b * D;
            for (int64_t d = 0; d < D; ++d) dst[d] = bf ? rt_f32_to_bf16(acc[d]) : rt_f32_to_f16(acc[d]);
        }
        if (acc != sbuf) free(acc);
    } else {
        const double *tp = (const double *)table->host_ptr;
        const double *wp = weights ? (const double *)weights->host_ptr : NULL;
        double *op = (double *)out->host_ptr;
        for (int64_t b = 0; b < B; ++b) {
            int64_t s0 = rt_read_idx_elem(offsets, b);
            int64_t s1 = rt_read_idx_elem(offsets, b + 1);
            double *dst = op + b * D;
            for (int64_t k = s0; k < s1; ++k) {
                const double *src = tp + rt_read_idx_elem(values, k) * D;
                if (!wp) {
                    for (int64_t d = 0; d < D; ++d) dst[d] += src[d];
                } else {
                    double w = wp[k];
                    for (int64_t d = 0; d < D; ++d) dst[d] += src[d] * w;
                }
            }
            if (mode == 1 && (s1 - s0) > 1) {
                double inv = 1.0 / (double)(s1 - s0);
                for (int64_t d = 0; d < D; ++d) dst[d] *= inv;
            }
        }
    }
    return true;
}

/* 14. Fused CSR EmbeddingBag backward directly into [V, D] gradient table */
static bool rt_op_embedding_bag_bwd(RtState *st, const RtSlot *grad_out, const RtSlot *values,
                                    const RtSlot *offsets, const RtSlot *weights,
                                    int64_t V, int64_t B, int64_t D, int mode,
                                    uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (grad_out && grad_out->is_cuda) || (values && values->is_cuda) ||
        (offsets && offsets->is_cuda) || (weights && weights->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t vd = 0, bd = 0;
    if (!grad_out || !values || !offsets ||
        (grad_out->dtype != DT_F32 && grad_out->dtype != DT_F64) ||
        (values->dtype != DT_I32 && values->dtype != DT_I64) ||
        (offsets->dtype != DT_I32 && offsets->dtype != DT_I64) ||
        (weights && (weights->dtype != grad_out->dtype || weights->numel < values->numel)) ||
        (weights && mode != 0) ||
        (mode != 0 && mode != 1) ||
        V < 0 || B < 0 || D < 0 || B >= offsets->numel ||
        __builtin_mul_overflow(V, D, &vd) || __builtin_mul_overflow(B, D, &bd) ||
        grad_out->numel < bd)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid embedding_bag_bwd args");

    int64_t L = values->numel;
    /* Validate the offsets and every referenced value index up front so V == 0 and D == 0 fail closed on OOB. */
    int64_t vrc = rt_csr_check(offsets, B, L, values, V);
    if (vrc < 0)
        return rt_op_err(errcode, errbuf, errsz, "OOB", vrc == -1 ? "embedding_bag_bwd offset out of bounds"
                         : vrc == -3 ? "embedding_bag_bwd non-monotonic or OOB offset" : "embedding_bag_bwd index out of bounds");

    int slot = rt_alloc_slot(st, grad_out->dtype, vd, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (vd == 0 || L == 0) return true;

    if (grad_out->dtype == DT_F32) {
        const float *gp = (const float *)grad_out->host_ptr;
        const float *wp = weights ? (const float *)weights->host_ptr : NULL;
        float *op = (float *)out->host_ptr;
        for (int64_t b = 0; b < B; ++b) {
            int64_t s0 = rt_read_idx_elem(offsets, b);
            int64_t s1 = rt_read_idx_elem(offsets, b + 1);
            if (s0 >= s1) continue;
            const float *gsrc = gp + b * D;
            float mean_scale = (mode == 1) ? (1.0f / (float)(s1 - s0)) : 1.0f;
            for (int64_t k = s0; k < s1; ++k) {
                int64_t r = rt_read_idx_elem(values, k);
                if (r < 0 || r >= V) {
                    rt_free_slot_idx(st, slot); *out_h = 0;
                    return rt_op_err(errcode, errbuf, errsz, "OOB", "embedding_bag_bwd index out of bounds");
                }
                float scale = wp ? wp[k] : mean_scale;
                float *dst = op + r * D;
                int64_t d = 0;
                if (scale == 1.0f) {
#if defined(__AVX512F__)
                    for (; d + 16 <= D; d += 16)
                        _mm512_storeu_ps(dst + d, _mm512_add_ps(_mm512_loadu_ps(dst + d), _mm512_loadu_ps(gsrc + d)));
#endif
                    for (; d < D; ++d) dst[d] += gsrc[d];
                } else {
#if defined(__AVX512F__)
                    __m512 sv = _mm512_set1_ps(scale);
                    for (; d + 16 <= D; d += 16)
                        _mm512_storeu_ps(dst + d, _mm512_add_ps(_mm512_loadu_ps(dst + d), _mm512_mul_ps(_mm512_loadu_ps(gsrc + d), sv)));
#endif
                    for (; d < D; ++d) dst[d] += gsrc[d] * scale;
                }
            }
        }
    } else {
        const double *gp = (const double *)grad_out->host_ptr;
        const double *wp = weights ? (const double *)weights->host_ptr : NULL;
        double *op = (double *)out->host_ptr;
        for (int64_t b = 0; b < B; ++b) {
            int64_t s0 = rt_read_idx_elem(offsets, b);
            int64_t s1 = rt_read_idx_elem(offsets, b + 1);
            if (s0 >= s1) continue;
            const double *gsrc = gp + b * D;
            double mean_scale = (mode == 1) ? (1.0 / (double)(s1 - s0)) : 1.0;
            for (int64_t k = s0; k < s1; ++k) {
                int64_t r = rt_read_idx_elem(values, k);
                if (r < 0 || r >= V) {
                    rt_free_slot_idx(st, slot); *out_h = 0;
                    return rt_op_err(errcode, errbuf, errsz, "OOB", "embedding_bag_bwd index out of bounds");
                }
                double scale = wp ? wp[k] : mean_scale;
                double *dst = op + r * D;
                for (int64_t d = 0; d < D; ++d) dst[d] += gsrc[d] * scale;
            }
        }
    }
    return true;
}

/* 15a. Fused RowWiseAdagrad state update: new_sum_sq[v] = sum_sq[v] + mean_d((g[v,d] + wd*w[v,d])^2) */
static bool rt_op_rowwise_adagrad_state(RtState *st, const RtSlot *weight, const RtSlot *grad,
                                        const RtSlot *sum_sq, int64_t V, int64_t D, double wd,
                                        uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (weight && weight->is_cuda) || (grad && grad->is_cuda) || (sum_sq && sum_sq->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t vd = 0;
    if (!weight || !grad || !sum_sq ||
        (weight->dtype != DT_F32 && weight->dtype != DT_F64) ||
        grad->dtype != weight->dtype || sum_sq->dtype != weight->dtype ||
        V < 0 || D <= 0 || __builtin_mul_overflow(V, D, &vd) ||
        weight->numel < vd || grad->numel < vd || sum_sq->numel < V)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid rowwise_adagrad_state args");
    int slot = rt_alloc_slot_ex(st, weight->dtype, V, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (weight->dtype == DT_F32) {
        const float *wp = (const float *)weight->host_ptr;
        const float *gp = (const float *)grad->host_ptr;
        const float *sp = (const float *)sum_sq->host_ptr;
        float *op = (float *)out->host_ptr;
        float wdf = (float)wd;
        float df = (float)D;
        for (int64_t v = 0; v < V; ++v) {
            const float *gr = gp + v * D;
            float acc = 0.0f;
            if (wdf == 0.0f) {
                int64_t d = 0;
#if defined(__AVX512F__)
                __m512 sumv = _mm512_setzero_ps();
                for (; d + 16 <= D; d += 16) {
                    __m512 gv = _mm512_loadu_ps(gr + d);
                    sumv = _mm512_add_ps(sumv, _mm512_mul_ps(gv, gv));
                }
                acc = _mm512_reduce_add_ps(sumv);
#else
                /* Same canonical order as the AVX-512 build (16 lane partials, then the fixed
                 * _mm512_reduce_add_ps tree) so every build and CUDA kernel 3 agree bit for bit. */
                float lane[16] = {0};
                for (; d + 16 <= D; d += 16)
                    for (int j = 0; j < 16; ++j) lane[j] += gr[d + j] * gr[d + j];
                for (int j = 0; j < 8; ++j) lane[j] = lane[j + 8] + lane[j];
                for (int j = 0; j < 4; ++j) lane[j] = lane[j + 4] + lane[j];
                acc = (lane[0] + lane[2]) + (lane[1] + lane[3]);
#endif
                for (; d < D; ++d) acc += gr[d] * gr[d];
            } else {
                const float *wr = wp + v * D;
                for (int64_t d = 0; d < D; ++d) {
                    float ge = gr[d] + wdf * wr[d];
                    acc += ge * ge;
                }
            }
            op[v] = (acc == 0.0f) ? sp[v] : (sp[v] + acc / df);
        }
    } else {
        const double *wp = (const double *)weight->host_ptr;
        const double *gp = (const double *)grad->host_ptr;
        const double *sp = (const double *)sum_sq->host_ptr;
        double *op = (double *)out->host_ptr;
        double dd = (double)D;
        for (int64_t v = 0; v < V; ++v) {
            const double *gr = gp + v * D;
            const double *wr = wp + v * D;
            double acc = 0.0;
            for (int64_t d = 0; d < D; ++d) {
                double ge = (wd == 0.0) ? gr[d] : (gr[d] + wd * wr[d]);
                acc += ge * ge;
            }
            op[v] = (acc == 0.0) ? sp[v] : (sp[v] + acc / dd);
        }
    }
    return true;
}

/* 15b. Fused RowWiseAdagrad param update: new_w[v,d] = w[v,d] - lr * g_eff / (sqrt(new_sum_sq[v]) + eps) */
static bool rt_op_rowwise_adagrad_param(RtState *st, const RtSlot *weight, const RtSlot *grad,
                                        const RtSlot *new_sum_sq, int64_t V, int64_t D,
                                        double lr, double wd, double eps,
                                        uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (weight && weight->is_cuda) || (grad && grad->is_cuda) || (new_sum_sq && new_sum_sq->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t vd = 0;
    if (!weight || !grad || !new_sum_sq ||
        (weight->dtype != DT_F32 && weight->dtype != DT_F64) ||
        grad->dtype != weight->dtype || new_sum_sq->dtype != weight->dtype ||
        V < 0 || D <= 0 || __builtin_mul_overflow(V, D, &vd) ||
        weight->numel < vd || grad->numel < vd || new_sum_sq->numel < V)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid rowwise_adagrad_param args");
    int slot = rt_alloc_slot_ex(st, weight->dtype, vd, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (weight->dtype == DT_F32) {
        const float *wp = (const float *)weight->host_ptr;
        const float *gp = (const float *)grad->host_ptr;
        const float *sp = (const float *)new_sum_sq->host_ptr;
        float *op = (float *)out->host_ptr;
        float lrf = (float)lr, wdf = (float)wd, epsf = (float)eps;
        bool scalars_ok = isfinite(lrf) && isfinite(epsf) && epsf > 0.0f;
        for (int64_t v = 0; v < V; ++v) {
            const float *wr = wp + v * D;
            const float *gr = gp + v * D;
            float *dst = op + v * D;
            float sv_raw = sp[v];
            /* Skip a zero-gradient row before sqrtf and lrf / denom, as the f64 path does: computing
             * them first raised FE_OVERFLOW (a tiny eps) on a row the skip then copies unchanged.
             * isfinite precedes the ordered >=, which raises FE_INVALID on a quiet-NaN sum. */
            if (wdf == 0.0f && scalars_ok && isfinite(sv_raw) && sv_raw >= 0.0f) {
                bool nonzero = false;
                for (int64_t d = 0; d < D; ++d) {
                    if (gr[d] != 0.0f) { nonzero = true; break; }
                }
                if (!nonzero) {
                    memcpy(dst, wr, (size_t)D * sizeof(float));
                    continue;
                }
            }
            float denom = sqrtf(sv_raw) + epsf;
            float scale = lrf / denom;
            bool fast_scale = isfinite(scale) && (lrf == 0.0f || scale != 0.0f);
            if (wdf == 0.0f) {
                if (fast_scale) {
                    int64_t d = 0;
#if defined(__AVX512F__)
                    __m512 sv = _mm512_set1_ps(scale);
                    for (; d + 16 <= D; d += 16) {
                        __m512 wv = _mm512_loadu_ps(wr + d);
                        __m512 gv = _mm512_loadu_ps(gr + d);
                        _mm512_storeu_ps(dst + d, _mm512_sub_ps(wv, _mm512_mul_ps(gv, sv)));
                    }
#endif
                    for (; d < D; ++d) dst[d] = wr[d] - gr[d] * scale;
                } else {
                    for (int64_t d = 0; d < D; ++d) dst[d] = wr[d] - lrf * (gr[d] / denom);
                }
            } else if (fast_scale) {
                for (int64_t d = 0; d < D; ++d) {
                    float ge = gr[d] + wdf * wr[d];
                    dst[d] = wr[d] - ge * scale;
                }
            } else {
                for (int64_t d = 0; d < D; ++d) {
                    float ge = gr[d] + wdf * wr[d];
                    dst[d] = wr[d] - lrf * (ge / denom);
                }
            }
        }
    } else {
        const double *wp = (const double *)weight->host_ptr;
        const double *gp = (const double *)grad->host_ptr;
        const double *sp = (const double *)new_sum_sq->host_ptr;
        double *op = (double *)out->host_ptr;
        bool scalars_ok = isfinite(lr) && isfinite(eps) && eps > 0.0;
        for (int64_t v = 0; v < V; ++v) {
            const double *wr = wp + v * D;
            const double *gr = gp + v * D;
            double *dst = op + v * D;
            double sv_raw = sp[v];
            if (wd == 0.0 && scalars_ok && isfinite(sv_raw) && sv_raw >= 0.0) {
                bool nonzero = false;
                for (int64_t d = 0; d < D; ++d) {
                    if (gr[d] != 0.0) { nonzero = true; break; }
                }
                if (!nonzero) {
                    memcpy(dst, wr, (size_t)D * sizeof(double));
                    continue;
                }
            }
            double denom = sqrt(sv_raw) + eps;
            double scale = lr / denom;
            if (isfinite(scale) && (lr == 0.0 || scale != 0.0)) {
                for (int64_t d = 0; d < D; ++d) {
                    double ge = (wd == 0.0) ? gr[d] : (gr[d] + wd * wr[d]);
                    dst[d] = wr[d] - ge * scale;
                }
            } else {
                for (int64_t d = 0; d < D; ++d) {
                    double ge = (wd == 0.0) ? gr[d] : (gr[d] + wd * wr[d]);
                    dst[d] = wr[d] - lr * (ge / denom);
                }
            }
        }
    }
    return true;
}

/* 16. Jagged CSR [L, D] -> Padded Dense [B, max_len, D] */
static bool rt_op_jagged_to_padded(RtState *st, const RtSlot *values, const RtSlot *offsets,
                                   int64_t B, int64_t max_len, int64_t D, const AlienArg *pad_val,
                                   uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (values && values->is_cuda) || (offsets && offsets->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t bm = 0, bmd = 0;
    /* The pad scalar was parsed for the declared dtype; reading it as another
     * dtype's union member would silently reinterpret its bits. */
    if (!values || !offsets || !pad_val ||
        (values->dtype != DT_F32 && values->dtype != DT_F64 && values->dtype != DT_I32 && values->dtype != DT_I64) ||
        pad_val->dtype != (int32_t)values->dtype ||
        (offsets->dtype != DT_I32 && offsets->dtype != DT_I64) ||
        B < 0 || max_len < 0 || D <= 0 || B >= offsets->numel ||
        (values->numel % D) != 0 ||
        __builtin_mul_overflow(B, max_len, &bm) || __builtin_mul_overflow(bm, D, &bmd))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid jagged_to_padded args");
    int64_t orc = rt_csr_check(offsets, B, values->numel / D, NULL, 0);
    if (orc < 0)
        return rt_op_err(errcode, errbuf, errsz, "OOB", orc == -3 ? "jagged_to_padded non-monotonic or OOB offset"
                                                                  : "jagged_to_padded offset out of bounds");
    int slot = rt_alloc_slot_ex(st, values->dtype, bmd, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (bmd == 0) return true;
    /* Fill padding value across output, then copy valid prefix per batch element. */
    if (values->dtype == DT_F32) {
        float pv = pad_val->val.f32;
        float *op = (float *)out->host_ptr;
        for (int64_t i = 0; i < bmd; ++i) op[i] = pv;
    } else if (values->dtype == DT_F64) {
        double pv = pad_val->val.f64;
        double *op = (double *)out->host_ptr;
        for (int64_t i = 0; i < bmd; ++i) op[i] = pv;
    } else if (values->dtype == DT_I32) {
        int32_t pv = pad_val->val.i32;
        int32_t *op = (int32_t *)out->host_ptr;
        for (int64_t i = 0; i < bmd; ++i) op[i] = pv;
    } else {
        int64_t pv = pad_val->val.i64;
        int64_t *op = (int64_t *)out->host_ptr;
        for (int64_t i = 0; i < bmd; ++i) op[i] = pv;
    }
    size_t row_bytes = (size_t)D * rt_dtype_size(values->dtype);
    const uint8_t *vp = (const uint8_t *)values->host_ptr;
    uint8_t *op_b = (uint8_t *)out->host_ptr;
    for (int64_t b = 0; b < B; ++b) {
        int64_t s0 = rt_read_idx_elem(offsets, b);
        int64_t s1 = rt_read_idx_elem(offsets, b + 1);
        int64_t cnt = s1 - s0;
        if (cnt > max_len) cnt = max_len;
        if (cnt > 0) {
            memcpy(op_b + (size_t)(b * max_len) * row_bytes,
                   vp + (size_t)s0 * row_bytes,
                   (size_t)cnt * row_bytes);
        }
    }
    return true;
}

/* 17. Padded Dense [B, max_len, D] -> Jagged CSR [L, D] (exact dual / VJP of jagged_to_padded) */
static bool rt_op_padded_to_jagged(RtState *st, const RtSlot *dense, const RtSlot *offsets,
                                   int64_t B, int64_t max_len, int64_t D, int64_t L,
                                   uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (dense && dense->is_cuda) || (offsets && offsets->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t bm = 0, bmd = 0, ld = 0;
    if (!dense || !offsets ||
        (dense->dtype != DT_F32 && dense->dtype != DT_F64 && dense->dtype != DT_I32 && dense->dtype != DT_I64) ||
        (offsets->dtype != DT_I32 && offsets->dtype != DT_I64) ||
        B < 0 || max_len < 0 || D <= 0 || L < 0 || B >= offsets->numel ||
        __builtin_mul_overflow(B, max_len, &bm) || __builtin_mul_overflow(bm, D, &bmd) ||
        __builtin_mul_overflow(L, D, &ld) || dense->numel < bmd)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid padded_to_jagged args");
    int64_t orc = rt_csr_check(offsets, B, L, NULL, 0);
    if (orc < 0)
        return rt_op_err(errcode, errbuf, errsz, "OOB", orc == -3 ? "padded_to_jagged non-monotonic or OOB offset"
                                                                  : "padded_to_jagged offset out of bounds");
    int slot = rt_alloc_slot(st, dense->dtype, ld, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (ld == 0) return true;
    size_t row_bytes = (size_t)D * rt_dtype_size(dense->dtype);
    const uint8_t *dp = (const uint8_t *)dense->host_ptr;
    uint8_t *op_b = (uint8_t *)out->host_ptr;
    for (int64_t b = 0; b < B; ++b) {
        int64_t s0 = rt_read_idx_elem(offsets, b);
        int64_t s1 = rt_read_idx_elem(offsets, b + 1);
        int64_t cnt = s1 - s0;
        if (cnt > max_len) cnt = max_len;
        if (cnt > 0) {
            memcpy(op_b + (size_t)s0 * row_bytes,
                   dp + (size_t)(b * max_len) * row_bytes,
                   (size_t)cnt * row_bytes);
        }
    }
    return true;
}

typedef struct {
    double key;
    int64_t ikey;
    bool is_int;
    bool is_nan;
    int64_t idx;
} RtSortItem;

static bool rt_sort_item_less(const RtSortItem *a, const RtSortItem *b, bool descending) {
    if (a->is_int) {
        if (a->ikey != b->ikey) return descending ? (a->ikey > b->ikey) : (a->ikey < b->ikey);
        return a->idx < b->idx;
    }
    /* Match PyTorch argsort(stable=True): NaN is treated as +infinity (last in asc, first in desc). */
    if (a->is_nan != b->is_nan) return descending ? a->is_nan : !a->is_nan;
    if (!a->is_nan && a->key != b->key) return descending ? (a->key > b->key) : (a->key < b->key);
    return a->idx < b->idx;
}

static void rt_mergesort_items(RtSortItem *arr, RtSortItem *tmp, int64_t n, bool descending) {
    for (int64_t width = 1; width < n; width *= 2) {
        for (int64_t i = 0; i < n; i += 2 * width) {
            int64_t mid = (i + width < n) ? (i + width) : n;
            int64_t end = (i + 2 * width < n) ? (i + 2 * width) : n;
            int64_t l = i, r = mid, k = i;
            while (l < mid && r < end) {
                if (rt_sort_item_less(&arr[l], &arr[r], descending)) tmp[k++] = arr[l++];
                else tmp[k++] = arr[r++];
            }
            while (l < mid) tmp[k++] = arr[l++];
            while (r < end) tmp[k++] = arr[r++];
            memcpy(arr + i, tmp + i, (size_t)(end - i) * sizeof(RtSortItem));
        }
    }
}

/* 18. Stable Argsort along axis [outer, axis_len, inner] -> i64 indices (matches torch.argsort(stable=True)) */
static bool rt_op_argsort(RtState *st, const RtSlot *in, int64_t outer, int64_t axis_len,
                          int64_t inner, bool descending,
                          uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (in && in->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    int64_t oa = 0, total = 0;
    if (!in ||
        (in->dtype != DT_F32 && in->dtype != DT_F64 && in->dtype != DT_I32 && in->dtype != DT_I64) ||
        outer < 0 || axis_len < 0 || inner < 0 ||
        __builtin_mul_overflow(outer, axis_len, &oa) || __builtin_mul_overflow(oa, inner, &total) ||
        in->numel < total)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid argsort args");
    int slot = rt_alloc_slot_ex(st, DT_I64, total, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    if (total == 0) return true;
    RtSortItem *items = (RtSortItem *)malloc((size_t)axis_len * sizeof(RtSortItem));
    RtSortItem *tmp = (RtSortItem *)malloc((size_t)axis_len * sizeof(RtSortItem));
    if (!items || !tmp) {
        free(items); free(tmp);
        rt_free_slot_idx(st, slot); *out_h = 0;
        return rt_op_err(errcode, errbuf, errsz, "ALLOC_FAIL", "argsort scratch OOM");
    }
    int64_t *op = (int64_t *)out->host_ptr;
    for (int64_t o = 0; o < outer; ++o) {
        int64_t base = o * axis_len * inner;
        for (int64_t inr = 0; inr < inner; ++inr) {
            for (int64_t a = 0; a < axis_len; ++a) {
                int64_t idx = base + a * inner + inr;
                double v = 0.0;
                int64_t iv = 0;
                bool is_int = false;
                bool nanp = false;
                if (in->dtype == DT_F32) {
                    float f = ((const float *)in->host_ptr)[idx];
                    nanp = isnan(f); v = (double)f;
                } else if (in->dtype == DT_F64) {
                    double d = ((const double *)in->host_ptr)[idx];
                    nanp = isnan(d); v = d;
                } else if (in->dtype == DT_I32) {
                    is_int = true; iv = (int64_t)((const int32_t *)in->host_ptr)[idx];
                } else {
                    is_int = true; iv = ((const int64_t *)in->host_ptr)[idx];
                }
                items[a].key = v;
                items[a].ikey = iv;
                items[a].is_int = is_int;
                items[a].is_nan = nanp;
                items[a].idx = a;
            }
            if (axis_len > 1) rt_mergesort_items(items, tmp, axis_len, descending);
            for (int64_t a = 0; a < axis_len; ++a) {
                op[base + a * inner + inr] = items[a].idx;
            }
        }
    }
    free(items); free(tmp);
    return true;
}

/* 19. Bucketize against sorted 1D boundaries -> i64 bucket indices (matches torch.bucketize) */
static bool rt_op_bucketize(RtState *st, const RtSlot *in, const RtSlot *boundaries, bool right,
                            uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (in && in->is_cuda) || (boundaries && boundaries->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!in || !boundaries ||
        (in->dtype != DT_F32 && in->dtype != DT_F64 && in->dtype != DT_I32 && in->dtype != DT_I64) ||
        boundaries->dtype != in->dtype)
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid bucketize args");
    int slot = rt_alloc_slot_ex(st, DT_I64, in->numel, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    RtSlot *out = &st->slots[slot];
    int64_t nb = boundaries->numel;
    int64_t *op = (int64_t *)out->host_ptr;
    for (int64_t i = 0; i < in->numel; ++i) {
        int64_t lo = 0, hi = nb;
        /* Float searches use torch's negated compares (!(b > x) / !(b >= x)) rather than
         * b <= x / b < x: they agree on ordered values, but only the negated form matches
         * torch.bucketize on NaN boundaries (a NaN x still lands at nb). They are spelled with
         * the quiet isgreater / isgreaterequal: the relational > / >= are signaling compares that
         * raised FE_INVALID on a quiet-NaN boundary, though no result is a NaN. */
        if (in->dtype == DT_F32) {
            float x = ((const float *)in->host_ptr)[i];
            const float *bp = (const float *)boundaries->host_ptr;
            if (isnan(x)) { op[i] = nb; continue; }
            while (lo < hi) {
                int64_t mid = lo + (hi - lo) / 2;
                if (right ? !isgreater(bp[mid], x) : !isgreaterequal(bp[mid], x)) lo = mid + 1; else hi = mid;
            }
        } else if (in->dtype == DT_F64) {
            double x = ((const double *)in->host_ptr)[i];
            const double *bp = (const double *)boundaries->host_ptr;
            if (isnan(x)) { op[i] = nb; continue; }
            while (lo < hi) {
                int64_t mid = lo + (hi - lo) / 2;
                if (right ? !isgreater(bp[mid], x) : !isgreaterequal(bp[mid], x)) lo = mid + 1; else hi = mid;
            }
        } else if (in->dtype == DT_I32) {
            int32_t x = ((const int32_t *)in->host_ptr)[i];
            const int32_t *bp = (const int32_t *)boundaries->host_ptr;
            while (lo < hi) {
                int64_t mid = lo + (hi - lo) / 2;
                if (right ? (bp[mid] <= x) : (bp[mid] < x)) lo = mid + 1; else hi = mid;
            }
        } else {
            int64_t x = ((const int64_t *)in->host_ptr)[i];
            const int64_t *bp = (const int64_t *)boundaries->host_ptr;
            while (lo < hi) {
                int64_t mid = lo + (hi - lo) / 2;
                if (right ? (bp[mid] <= x) : (bp[mid] < x)) lo = mid + 1; else hi = mid;
            }
        }
        op[i] = lo;
    }
    return true;
}

static inline bool rt_elem_eq(RtDtype dt, const uint8_t *base, int64_t i, int64_t j) {
    if (dt == DT_F32) {
        const float *p = (const float *)base;
        return p[i] == p[j];
    }
    if (dt == DT_F64) {
        const double *p = (const double *)base;
        return p[i] == p[j];
    }
    if (dt == DT_I32) {
        const int32_t *p = (const int32_t *)base;
        return p[i] == p[j];
    }
    const int64_t *p = (const int64_t *)base;
    return p[i] == p[j];
}

/* 20. 1D UniqueConsecutive (matches torch.unique_consecutive) */
static bool rt_op_unique_consecutive(RtState *st, const RtSlot *in,
                                     uint64_t *out_h, char *errcode, char *errbuf, size_t errsz) {
    if (st->is_cuda || (in && in->is_cuda))
        return rt_op_err(errcode, errbuf, errsz, "ERR_INVALID_ARG", "CPU op not supported on CUDA backend");
    if (!in || (in->dtype != DT_F32 && in->dtype != DT_F64 && in->dtype != DT_I32 && in->dtype != DT_I64))
        return rt_op_err(errcode, errbuf, errsz, "BAD_ARG", "invalid unique_consecutive args");
    int64_t n = in->numel;
    size_t es = rt_dtype_size(in->dtype);
    int64_t uniq = 0;
    const uint8_t *ip = (const uint8_t *)in->host_ptr;
    for (int64_t i = 0; i < n; ++i) {
        if (i == 0 || !rt_elem_eq(in->dtype, ip, i, i - 1)) uniq++;
    }
    int slot = rt_alloc_slot_ex(st, in->dtype, uniq, false, out_h, errbuf, errsz);
    if (slot < 0) return rt_op_err(errcode, NULL, 0, "ALLOC_FAIL", "");
    uint8_t *op = (uint8_t *)st->slots[slot].host_ptr;
    int64_t k = 0;
    for (int64_t i = 0; i < n; ++i) {
        if (i == 0 || !rt_elem_eq(in->dtype, ip, i, i - 1)) {
            memcpy(op + (size_t)k * es, ip + (size_t)i * es, es);
            k++;
        }
    }
    return true;
}

#include "rt_hstu_ops.h"

#endif /* ALIEN_ML_RT_OPS_H */
