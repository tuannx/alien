/* Thin C-ABI / POSIX logging boundary shim for mock_libcublas.so; all pure GEMM / GemmEx /
 * StridedBatched / IEEE-754 F16-BF16-F32-F64 / validation logic lives in zero-UND
 * --lib --freestanding --hidden ext/ml/kernels/mock_libcublas_fs.aln. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "rt_device_abi.h"

#if defined(__SANITIZE_ADDRESS__)
#define MOCK_CUBLAS_ASAN 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer)
#define MOCK_CUBLAS_ASAN 1
#endif
#endif
#ifdef MOCK_CUBLAS_ASAN
#if defined(__has_include)
#if __has_include(<sanitizer/asan_interface.h>)
#include <sanitizer/asan_interface.h>
#else
void *__asan_region_is_poisoned(void *beg, size_t size);
#endif
#else
#include <sanitizer/asan_interface.h>
#endif
#endif
#if defined(__GNUC__) || defined(__clang__)
#define MOCK_CUBLAS_HIDDEN __attribute__((visibility("hidden")))
#else
#define MOCK_CUBLAS_HIDDEN
#endif

#define CUBLAS_STATUS_NOT_INITIALIZED 1
#define CUBLAS_STATUS_ALLOC_FAILED 3
#define CUBLAS_STATUS_INVALID_VALUE 7
#define CUBLAS_STATUS_EXECUTION_FAILED 13
#define CUBLAS_STATUS_NOT_SUPPORTED 15
#define MOCK_STREAM_MAGIC UINT64_C(0x4d4f434b53545231)

struct cublasContext { CUstream stream; };
typedef void (*MockHostFn)(const void *ctx);
typedef struct {
    unsigned int flags, pad; uint64_t magic;
    CUresult (*enqueue_host)(CUstream, MockHostFn, const void *, size_t);
} MockStreamAbi;
typedef struct {
    int32_t transa, transb, m, n, k, lda, ldb, ldc, batch_count, atype, btype, ctype, compute_type, flags;
    int64_t stride_a, stride_b, stride_c;
    const void *handle, *alpha_p, *beta_p, *A, *B;
    void *C;
    uint64_t alpha_v, beta_v;
} MockGemmDesc;

_Static_assert(CUBLAS_STATUS_SUCCESS == 0 && CUBLAS_STATUS_NOT_INITIALIZED == 1 &&
               CUBLAS_STATUS_INVALID_VALUE == 7 && CUBLAS_STATUS_NOT_SUPPORTED == 15 &&
               CUBLAS_OP_N == 0 && CUBLAS_OP_T == 1 && CUBLAS_OP_C == 2 && CUBLAS_PEDANTIC_MATH == 2 &&
               CUDA_R_32F == 0 && CUDA_R_64F == 1 && CUDA_R_16F == 2 && CUDA_R_16BF == 14 &&
               CUBLAS_COMPUTE_32F == 68 && CUBLAS_COMPUTE_32F_PEDANTIC == 69 && CUBLAS_COMPUTE_64F == 70 &&
               offsetof(struct cublasContext, stream) == 0,
               "cuBLAS enum constants must match mock_libcublas_fs.aln");
_Static_assert(sizeof(MockGemmDesc) == 144 && sizeof(MockGemmDesc) <= 160 &&
               offsetof(MockGemmDesc, transa) == 0 && offsetof(MockGemmDesc, transb) == 4 &&
               offsetof(MockGemmDesc, m) == 8 && offsetof(MockGemmDesc, n) == 12 && offsetof(MockGemmDesc, k) == 16 &&
               offsetof(MockGemmDesc, lda) == 20 && offsetof(MockGemmDesc, ldb) == 24 && offsetof(MockGemmDesc, ldc) == 28 &&
               offsetof(MockGemmDesc, batch_count) == 32 && offsetof(MockGemmDesc, atype) == 36 &&
               offsetof(MockGemmDesc, btype) == 40 && offsetof(MockGemmDesc, ctype) == 44 &&
               offsetof(MockGemmDesc, compute_type) == 48 && offsetof(MockGemmDesc, flags) == 52 &&
               offsetof(MockGemmDesc, stride_a) == 56 && offsetof(MockGemmDesc, stride_b) == 64 &&
               offsetof(MockGemmDesc, stride_c) == 72 && offsetof(MockGemmDesc, handle) == 80 &&
               offsetof(MockGemmDesc, alpha_p) == 88 && offsetof(MockGemmDesc, beta_p) == 96 &&
               offsetof(MockGemmDesc, A) == 104 && offsetof(MockGemmDesc, B) == 112 &&
               offsetof(MockGemmDesc, C) == 120 && offsetof(MockGemmDesc, alpha_v) == 128 &&
               offsetof(MockGemmDesc, beta_v) == 136, "MockGemmDesc layout must match mock_libcublas_fs.aln");

MOCK_CUBLAS_HIDDEN extern int32_t mock_cublas_fs_validate(MockGemmDesc *desc);
MOCK_CUBLAS_HIDDEN extern void mock_cublas_fs_snapshot_scalars(MockGemmDesc *desc);
MOCK_CUBLAS_HIDDEN extern void mock_cublas_fs_exec_host(const void *desc);
MOCK_CUBLAS_HIDDEN extern int32_t mock_cublas_fs_set_stream(void *handle, void *stream);
MOCK_CUBLAS_HIDDEN extern int32_t mock_cublas_fs_set_math_mode(const void *handle, int32_t mode, const char *fail_env);
#ifdef MOCK_CUBLAS_ASAN
MOCK_CUBLAS_HIDDEN extern void mock_cublas_fs_batch_meta(const void *desc, int32_t b, uint64_t *out);
MOCK_CUBLAS_HIDDEN extern void mock_cublas_fs_exec_batch_idx(const void *desc, int32_t b);
static void mock_cublas_asan_touch(const void *p, size_t n) {
    if (!p || n == 0) return;
    void *bad = __asan_region_is_poisoned((void *)p, n);
    if (bad) { volatile unsigned char v = *(const volatile unsigned char *)bad; (void)v; }
}
static void mock_cublas_asan_mat(const void *m, int rows, int cols, int ld, size_t esz) {
    if (!m || rows <= 0 || cols <= 0 || esz == 0) return;
    if (ld == rows) mock_cublas_asan_touch(m, (size_t)rows * (size_t)cols * esz);
    else for (int j = 0; j < cols; j++) mock_cublas_asan_touch((const unsigned char *)m + (size_t)j * (size_t)ld * esz, (size_t)rows * esz);
}
#endif

static void mock_cublas_log(const char *msg) {
    const char *p = getenv("ALIEN_ML_MOCK_CUBLAS_LOG");
    if (!p || p[0] == '\0') return;
    int fd = open(p, O_WRONLY | O_CREAT | O_APPEND | O_NOFOLLOW | O_CLOEXEC, 0600);
    if (fd < 0) return;
    size_t len = strlen(msg);
    if (len > 0) { ssize_t r1 = write(fd, msg, len); (void)r1; }
    ssize_t r2 = write(fd, "\n", 1); (void)r2;
    close(fd);
}

static void mock_gemm_host(const void *ctx) {
#ifdef MOCK_CUBLAS_ASAN
    const MockGemmDesc *d = (const MockGemmDesc *)ctx;
    if (!d || d->batch_count <= 0 || d->m <= 0 || d->n <= 0) return;
    size_t ssz = (d->compute_type == CUBLAS_COMPUTE_64F) ? sizeof(double) : sizeof(float);
    for (int b = 0; b < d->batch_count; b++) {
        if (d->alpha_p) mock_cublas_asan_touch(d->alpha_p, ssz);
        if (d->beta_p) mock_cublas_asan_touch(d->beta_p, ssz);
        uint64_t meta[7] = {0};
        mock_cublas_fs_batch_meta(d, b, meta);
        mock_cublas_asan_mat((const void *)(uintptr_t)meta[2], d->m, d->n, d->ldc, (size_t)meta[5]);
        if (meta[6]) {
            int ar = (d->transa == CUBLAS_OP_N) ? d->m : d->k, ac = (d->transa == CUBLAS_OP_N) ? d->k : d->m;
            int br = (d->transb == CUBLAS_OP_N) ? d->k : d->n, bc = (d->transb == CUBLAS_OP_N) ? d->n : d->k;
            mock_cublas_asan_mat((const void *)(uintptr_t)meta[0], ar, ac, d->lda, (size_t)meta[3]);
            mock_cublas_asan_mat((const void *)(uintptr_t)meta[1], br, bc, d->ldb, (size_t)meta[4]);
        }
        mock_cublas_fs_exec_batch_idx(d, b);
    }
#else
    mock_cublas_fs_exec_host(ctx);
#endif
}

static cublasStatus_t mock_gemm_dispatch(const char *fn, MockGemmDesc *d, int allow_capture) {
    char buf[192];
    if (d->flags == 0) snprintf(buf, sizeof(buf), "%s m=%d n=%d k=%d", fn, d->m, d->n, d->k);
    else if (d->flags == 1) snprintf(buf, sizeof(buf), "%s m=%d n=%d k=%d atype=%d btype=%d ctype=%d", fn, d->m, d->n, d->k, d->atype, d->btype, d->ctype);
    else if (d->flags == 2) snprintf(buf, sizeof(buf), "%s m=%d n=%d k=%d batch=%d", fn, d->m, d->n, d->k, d->batch_count);
    else snprintf(buf, sizeof(buf), "%s m=%d n=%d k=%d batch=%d atype=%d btype=%d ctype=%d", fn, d->m, d->n, d->k, d->batch_count, d->atype, d->btype, d->ctype);
    mock_cublas_log(buf);
    int32_t rc = mock_cublas_fs_validate(d);
    if (rc >= 0) return (cublasStatus_t)rc;
    if (allow_capture) {
        const struct cublasContext *h = (const struct cublasContext *)d->handle;
        const MockStreamAbi *ms = (const MockStreamAbi *)(const void *)h->stream;
        if (ms && ms->magic == MOCK_STREAM_MAGIC && ms->enqueue_host) {
            /* Only cublasSgemm_v2 and cublasGemmStridedBatchedEx use hooked streams;
             * touch scalars under ASan before snapshotting into desc->alpha_v/beta_v. */
#ifdef MOCK_CUBLAS_ASAN
            size_t ssz = (d->compute_type == CUBLAS_COMPUTE_64F) ? sizeof(double) : sizeof(float);
            mock_cublas_asan_touch(d->alpha_p, ssz);
            mock_cublas_asan_touch(d->beta_p, ssz);
#endif
            mock_cublas_fs_snapshot_scalars(d);
            return ms->enqueue_host(h->stream, mock_gemm_host, d, sizeof(*d)) == CUDA_SUCCESS
                ? CUBLAS_STATUS_SUCCESS : CUBLAS_STATUS_EXECUTION_FAILED;
        }
    }
    mock_gemm_host(d);
    return CUBLAS_STATUS_SUCCESS;
}

cublasStatus_t cublasCreate_v2(cublasHandle_t *handle) {
    mock_cublas_log("cublasCreate_v2");
    if (!handle) return CUBLAS_STATUS_INVALID_VALUE;
    struct cublasContext *h = (struct cublasContext *)calloc(1, sizeof(*h));
    if (!h) return CUBLAS_STATUS_ALLOC_FAILED;
    *handle = h;
    return CUBLAS_STATUS_SUCCESS;
}
cublasStatus_t cublasDestroy_v2(cublasHandle_t handle) {
    mock_cublas_log("cublasDestroy_v2");
    if (!handle) return CUBLAS_STATUS_NOT_INITIALIZED;
    free(handle);
    return CUBLAS_STATUS_SUCCESS;
}
cublasStatus_t cublasSetStream_v2(cublasHandle_t handle, CUstream streamId) {
    mock_cublas_log("cublasSetStream_v2");
    return (cublasStatus_t)mock_cublas_fs_set_stream(handle, streamId);
}
cublasStatus_t cublasSetMathMode(cublasHandle_t handle, cublasMath_t mode) {
    mock_cublas_log("cublasSetMathMode");
    return (cublasStatus_t)mock_cublas_fs_set_math_mode(handle, (int32_t)mode, getenv("ALIEN_ML_MOCK_CUBLAS_FAIL_MATH"));
}
cublasStatus_t cublasSgemm_v2(cublasHandle_t h, cublasOperation_t ta, cublasOperation_t tb, int m, int n, int k,
                              const float *a, const float *A, int lda, const float *B, int ldb,
                              const float *b, float *C, int ldc) {
    MockGemmDesc d = {(int32_t)ta, (int32_t)tb, m, n, k, lda, ldb, ldc, 1, CUDA_R_32F, CUDA_R_32F, CUDA_R_32F, CUBLAS_COMPUTE_32F, 0, 0, 0, 0, h, a, b, A, B, C, 0, 0};
    return mock_gemm_dispatch("cublasSgemm_v2", &d, 1);
}
cublasStatus_t cublasDgemm_v2(cublasHandle_t h, cublasOperation_t ta, cublasOperation_t tb, int m, int n, int k,
                              const double *a, const double *A, int lda, const double *B, int ldb,
                              const double *b, double *C, int ldc) {
    MockGemmDesc d = {(int32_t)ta, (int32_t)tb, m, n, k, lda, ldb, ldc, 1, CUDA_R_64F, CUDA_R_64F, CUDA_R_64F, CUBLAS_COMPUTE_64F, 0, 0, 0, 0, h, a, b, A, B, C, 0, 0};
    return mock_gemm_dispatch("cublasDgemm_v2", &d, 0);
}
cublasStatus_t cublasSgemmStridedBatched(cublasHandle_t h, cublasOperation_t ta, cublasOperation_t tb, int m, int n, int k,
                                         const float *a, const float *A, int lda, long long int sA, const float *B, int ldb,
                                         long long int sB, const float *b, float *C, int ldc, long long int sC, int bc) {
    MockGemmDesc d = {(int32_t)ta, (int32_t)tb, m, n, k, lda, ldb, ldc, bc, CUDA_R_32F, CUDA_R_32F, CUDA_R_32F, CUBLAS_COMPUTE_32F, 2, (int64_t)sA, (int64_t)sB, (int64_t)sC, h, a, b, A, B, C, 0, 0};
    return mock_gemm_dispatch("cublasSgemmStridedBatched", &d, 0);
}
cublasStatus_t cublasDgemmStridedBatched(cublasHandle_t h, cublasOperation_t ta, cublasOperation_t tb, int m, int n, int k,
                                         const double *a, const double *A, int lda, long long int sA, const double *B, int ldb,
                                         long long int sB, const double *b, double *C, int ldc, long long int sC, int bc) {
    MockGemmDesc d = {(int32_t)ta, (int32_t)tb, m, n, k, lda, ldb, ldc, bc, CUDA_R_64F, CUDA_R_64F, CUDA_R_64F, CUBLAS_COMPUTE_64F, 2, (int64_t)sA, (int64_t)sB, (int64_t)sC, h, a, b, A, B, C, 0, 0};
    return mock_gemm_dispatch("cublasDgemmStridedBatched", &d, 0);
}
cublasStatus_t cublasGemmEx(cublasHandle_t h, cublasOperation_t ta, cublasOperation_t tb, int m, int n, int k,
                            const void *a, const void *A, cudaDataType_t At, int lda, const void *B, cudaDataType_t Bt,
                            int ldb, const void *b, void *C, cudaDataType_t Ct, int ldc,
                            cublasComputeType_t comp, cublasGemmAlgo_t algo) {
    (void)algo;
    MockGemmDesc d = {(int32_t)ta, (int32_t)tb, m, n, k, lda, ldb, ldc, 1, (int32_t)At, (int32_t)Bt, (int32_t)Ct, (int32_t)comp, 1, 0, 0, 0, h, a, b, A, B, C, 0, 0};
    return mock_gemm_dispatch("cublasGemmEx", &d, 0);
}
cublasStatus_t cublasGemmStridedBatchedEx(cublasHandle_t h, cublasOperation_t ta, cublasOperation_t tb, int m, int n, int k,
                                          const void *a, const void *A, cudaDataType_t At, int lda, long long int sA,
                                          const void *B, cudaDataType_t Bt, int ldb, long long int sB, const void *b,
                                          void *C, cudaDataType_t Ct, int ldc, long long int sC, int bc,
                                          cublasComputeType_t comp, cublasGemmAlgo_t algo) {
    (void)algo;
    MockGemmDesc d = {(int32_t)ta, (int32_t)tb, m, n, k, lda, ldb, ldc, bc, (int32_t)At, (int32_t)Bt, (int32_t)Ct, (int32_t)comp, 3, (int64_t)sA, (int64_t)sB, (int64_t)sC, h, a, b, A, B, C, 0, 0};
    return mock_gemm_dispatch("cublasGemmStridedBatchedEx", &d, 1);
}
int mock_cublas_probe_bmm_ex_dtypes(int atype, int btype, int ctype) {
    cublasHandle_t ch = NULL;
    cublasStatus_t cr = cublasCreate_v2(&ch);
    if (cr != CUBLAS_STATUS_SUCCESS || !ch) return -(100 + (cr ? (int)cr : (int)CUBLAS_STATUS_NOT_INITIALIZED));
    float a[4] = {0}, b[4] = {0}, c[4] = {0}, alpha = 1.0f, beta = 0.0f;
    cublasStatus_t st = cublasGemmStridedBatchedEx(ch, CUBLAS_OP_N, CUBLAS_OP_N, 2, 2, 2, &alpha, a, (cudaDataType_t)atype, 2, 4,
                                                   b, (cudaDataType_t)btype, 2, 4, &beta, c, (cudaDataType_t)ctype, 2, 4, 1, CUBLAS_COMPUTE_32F, CUBLAS_GEMM_DEFAULT_TENSOR_OP);
    cublasStatus_t dr = cublasDestroy_v2(ch);
    if (dr != CUBLAS_STATUS_SUCCESS) return -(200 + (int)dr);
    return (int)st;
}
