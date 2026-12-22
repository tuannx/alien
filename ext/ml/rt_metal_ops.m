/* -------------------------------------------------------------------------
 * Apple Silicon Metal GPU backend implementation for Alien-ML (see rt_metal_ops.h).
 * RtMetalCtx is single-threaded and pooled buffers returned by rt_metal_alloc
 * are uninitialized. Compiles with -fobjc-arc or MRC on macOS arm64;
 * unavailable C11 stubs elsewhere. Handle/slot/pool/rounding and 15-op
 * validation/planning run in freestanding Typed Alien-S
 * (ext/ml/kernels/rt_vk_metal_leaves.aln).
 * ------------------------------------------------------------------------- */

#define RT_METAL_NO_INLINE_STUBS 1
#include "rt_metal_ops.h"

#if defined(__APPLE__) && RT_METAL_HAVE_GENERATED_MSL

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdio.h>
#include <stdlib.h>

#if defined(__has_feature) && __has_feature(objc_arc)
#define RT_MTL_IS_ARC 1
#define RT_MTL_RETAIN_PTR(obj) ((__bridge_retained void *)(obj))
#define RT_MTL_BORROW_DEV(ptr) ((__bridge id<MTLDevice>)(ptr))
#define RT_MTL_BORROW_QUEUE(ptr) ((__bridge id<MTLCommandQueue>)(ptr))
#define RT_MTL_BORROW_LIB(ptr) ((__bridge id<MTLLibrary>)(ptr))
#define RT_MTL_BORROW_PSO(ptr) ((__bridge id<MTLComputePipelineState>)(ptr))
#define RT_MTL_BORROW_BUF(ptr) ((__bridge id<MTLBuffer>)(ptr))
#define RT_MTL_RELEASE_PTR(ptr) do { if ((ptr) != NULL) { id _t = (__bridge_transfer id)(ptr); (void)_t; (ptr) = NULL; } } while (0)
#define RT_MTL_MRC_REL(obj) ((void)0)
#else
#define RT_MTL_IS_ARC 0
#define RT_MTL_RETAIN_PTR(obj) ((void *)[(obj) retain])
#define RT_MTL_BORROW_DEV(ptr) ((id<MTLDevice>)(ptr))
#define RT_MTL_BORROW_QUEUE(ptr) ((id<MTLCommandQueue>)(ptr))
#define RT_MTL_BORROW_LIB(ptr) ((id<MTLLibrary>)(ptr))
#define RT_MTL_BORROW_PSO(ptr) ((id<MTLComputePipelineState>)(ptr))
#define RT_MTL_BORROW_BUF(ptr) ((id<MTLBuffer>)(ptr))
#define RT_MTL_RELEASE_PTR(ptr) do { if ((ptr) != NULL) { [(id)(ptr) release]; (ptr) = NULL; } } while (0)
#define RT_MTL_MRC_REL(obj) ([(obj) release])
#endif

enum {
    RT_METAL_K_GEMM_F32 = 0, RT_METAL_K_GEMM_F16 = 1, RT_METAL_K_GEMV_F32 = 2, RT_METAL_K_GEMV_F16 = 3,
    RT_METAL_K_Q8_0_GEMV = 4, RT_METAL_K_Q4_G32_GEMV = 5, RT_METAL_K_RMSNORM_F32 = 6, RT_METAL_K_ROPE_F32 = 7,
    RT_METAL_K_SOFTMAX_F32 = 8, RT_METAL_K_SDPA_F32 = 9, RT_METAL_K_SWIGLU_F32 = 10, RT_METAL_K_ADD_F32 = 11,
    RT_METAL_K_EMBED_F32 = 12, RT_METAL_K_CAST_F32_F16 = 13, RT_METAL_K_CAST_F16_F32 = 14, RT_METAL_K_COPY_F32 = 15,
    RT_METAL_K_GEMM_F32_SG = 16, RT_METAL_K_GEMM_F16_SG = 17
};

_Static_assert(RT_METAL_K_GEMM_F32_SG == RT_METAL_BASE_KERNEL_COUNT &&
               RT_METAL_K_GEMM_F16_SG + 1 == RT_METAL_KERNEL_COUNT, "metal kernel table mismatch");

#define RT_METAL_SLOT_BITS 12
#define RT_METAL_MAX_SLOTS (1u << RT_METAL_SLOT_BITS)
#define RT_METAL_GEN_MASK  ((UINT64_C(1) << (60 - RT_METAL_SLOT_BITS)) - 1u)
#define RT_METAL_POOL_MAX_ENTRIES 128
#define RT_METAL_POOL_MAX_BYTES   (256ULL * 1024ULL * 1024ULL)
#define RT_METAL_POOL_MAX_SINGLE  (64ULL * 1024ULL * 1024ULL)
/* 16-byte minimum allocation (rounded to pow2/4 KiB page) keeps tiny FP16/FP32 buffers safe from vector OOB reads. */
#define RT_METAL_MIN_ALLOC_BYTES  16u

typedef struct {
    void *buf_cf;
    size_t logical_bytes;
    size_t alloc_bytes;
    uint64_t gen;
    bool in_use;
} RtMetalSlot;

typedef struct {
    void *buf_cf;
    size_t alloc_bytes;
} RtMetalPoolEntry;

_Static_assert(sizeof(void *) == 8 && sizeof(size_t) == 8 && sizeof(bool) == 1, "metal LP64 pin");
_Static_assert(sizeof(RtMetalSlot) < 65536u && offsetof(RtMetalSlot, in_use) < 256u &&
               offsetof(RtMetalSlot, gen) < 256u && offsetof(RtMetalSlot, buf_cf) < 256u, "metal slot layout pin");
_Static_assert(sizeof(RtMetalPoolEntry) < 65536u && offsetof(RtMetalPoolEntry, alloc_bytes) < 256u, "metal pool pin");
_Static_assert(RT_METAL_MAX_DIM == 4294966783u && RT_METAL_POOL_MAX_ENTRIES == 128 &&
               RT_METAL_POOL_MAX_SINGLE == 67108864ULL && RT_METAL_POOL_MAX_BYTES == 268435456ULL, "metal const pin");
_Static_assert(RT_METAL_ERR_INVALID_ARG == -2 && RT_METAL_ERR_OVERFLOW == -7, "metal err pin");

#ifdef ALIEN_ML_HAVE_C1_DAEMON_LEAVES
extern int64_t mtl_as_round_alloc(int64_t nbytes);
extern int64_t mtl_as_resolve_slot(int64_t handle, const uint8_t *slots, int64_t slen, int64_t layout_pk);
extern int64_t mtl_as_alloc_slot(const uint8_t *slots, int64_t slen, int64_t stride, int64_t off_in_use);
extern int64_t mtl_as_make_handle(int64_t idx, int64_t old_gen);
extern int64_t mtl_as_pool_find(const uint8_t *pool, int64_t plen, int64_t cnt, int64_t layout_pk, int64_t alloc_bytes);
extern int64_t mtl_as_pool_can_admit(int64_t alloc_bytes, int64_t pool_len, int64_t cached_bytes);
extern int64_t mtl_as_plan_op(const uint8_t *req, int64_t rlen, uint8_t *out, int64_t olen);
#else
static inline int64_t mtl_as_round_alloc(int64_t n) { (void)n; return 0; }
static inline int64_t mtl_as_resolve_slot(int64_t h, const uint8_t *s, int64_t l, int64_t pk) { (void)h; (void)s; (void)l; (void)pk; return -1; }
static inline int64_t mtl_as_alloc_slot(const uint8_t *s, int64_t l, int64_t st, int64_t o) { (void)s; (void)l; (void)st; (void)o; return -1; }
static inline int64_t mtl_as_make_handle(int64_t i, int64_t g) { (void)i; (void)g; return 0; }
static inline int64_t mtl_as_pool_find(const uint8_t *p, int64_t l, int64_t c, int64_t pk, int64_t a) { (void)p; (void)l; (void)c; (void)pk; (void)a; return -1; }
static inline int64_t mtl_as_pool_can_admit(int64_t a, int64_t l, int64_t c) { (void)a; (void)l; (void)c; return 0; }
static inline int64_t mtl_as_plan_op(const uint8_t *r, int64_t rl, uint8_t *o, int64_t ol) { (void)r; (void)rl; (void)o; (void)ol; return RT_METAL_ERR_UNAVAILABLE; }
#endif

#define RT_MTL_SLOT_PK ((int64_t)(sizeof(RtMetalSlot) | ((uint64_t)offsetof(RtMetalSlot, in_use) << 16) | \
    ((uint64_t)offsetof(RtMetalSlot, gen) << 24) | ((uint64_t)offsetof(RtMetalSlot, buf_cf) << 32)))
#define RT_MTL_POOL_PK ((int64_t)(sizeof(RtMetalPoolEntry) | ((uint64_t)offsetof(RtMetalPoolEntry, alloc_bytes) << 16)))

/* Pure-C struct holding retained CF/void* pointers so ARC compiles cleanly. */
struct RtMetalCtx {
    void *device_cf;
    void *queue_cf;
    void *library_cf;
    void *dummy_buf_cf;
    void *pipelines_cf[RT_METAL_KERNEL_COUNT];
    char device_name[128];
    char last_err[256];
    uint64_t max_buffer_bytes;
    uint64_t active_handles;
    uint64_t live_bytes;
    uint64_t pool_cached_bytes;
    uint64_t pool_hits;
    uint64_t pool_misses;
    uint64_t dispatches;
    bool unified_memory;
    bool sg_available;
    bool sg_enabled;
    uint32_t sdpa_split; /* 0 = rt_metal_sdpa_auto_split, else forced 1 / 2 / 4 */
    size_t pool_len;
    RtMetalPoolEntry pool[RT_METAL_POOL_MAX_ENTRIES];
    RtMetalSlot slots[RT_METAL_MAX_SLOTS];
};

/* Mirrors MSL CopyParams: 4 x uint then 6 x ulong (8-byte aligned, 64 bytes). */
typedef struct {
    uint32_t n0, n1, n2, pad;
    uint64_t src_off, src_s0, src_s1;
    uint64_t dst_off, dst_s0, dst_s1;
} RtMetalCopyParams;
_Static_assert(sizeof(RtMetalCopyParams) == 64, "RtMetalCopyParams must match MSL CopyParams");

static void rt_metal_set_err(RtMetalCtx *ctx, const char *msg) {
    if (ctx) snprintf(ctx->last_err, sizeof(ctx->last_err), "%s", msg ? msg : "");
}

/* Handles carry 60 meaningful bits; mtl_as_resolve_slot rejects forged handles with top 4 bits set. */
static RtMetalSlot *rt_metal_resolve(RtMetalCtx *ctx, uint64_t handle) {
    if (!ctx) return NULL;
    int64_t idx = mtl_as_resolve_slot((int64_t)handle, (const uint8_t *)ctx->slots, (int64_t)sizeof(ctx->slots), RT_MTL_SLOT_PK);
    return idx >= 0 ? &ctx->slots[idx] : NULL;
}

static RtMetalStatus rt_metal_commit_and_wait(RtMetalCtx *ctx, id<MTLCommandBuffer> cmd) {
    [cmd commit]; [cmd waitUntilCompleted];
    if (cmd.status != MTLCommandBufferStatusCompleted || cmd.error != nil) {
        const char *d = cmd.error ? cmd.error.localizedDescription.UTF8String : "command failed";
        rt_metal_set_err(ctx, d ? d : "Metal command buffer failed");
        return RT_METAL_ERR_EXEC;
    }
    ctx->dispatches++;
    return RT_METAL_OK;
}

static void rt_metal_strict_math(MTLCompileOptions *opts) {
#if defined(__MAC_15_0) && __MAC_OS_X_VERSION_MAX_ALLOWED >= __MAC_15_0
    if (@available(macOS 15.0, *)) { opts.mathMode = MTLMathModeSafe; }
    else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
        opts.fastMathEnabled = NO;
#pragma clang diagnostic pop
    }
#else
    opts.fastMathEnabled = NO;
#endif
}

static bool rt_metal_device_has_sg(id<MTLDevice> dev) {
    if (@available(macOS 11.0, *))
        return [dev supportsFamily:MTLGPUFamilyApple7] || [dev supportsFamily:MTLGPUFamilyMac2];
    return false;
}

bool rt_metal_is_available(void) {
#ifndef ALIEN_ML_HAVE_C1_DAEMON_LEAVES
    return false;
#endif
    @autoreleasepool {
        id<MTLDevice> d = MTLCreateSystemDefaultDevice();
        bool ok = (d != nil);
        RT_MTL_MRC_REL(d);
        return ok;
    }
}

RtMetalStatus rt_metal_init(RtMetalCtx **out_ctx, char *errbuf, size_t errsz) {
    if (!out_ctx) return RT_METAL_ERR_INVALID_ARG;
    *out_ctx = NULL;
#ifndef ALIEN_ML_HAVE_C1_DAEMON_LEAVES
    if (errbuf && errsz > 0) snprintf(errbuf, errsz, "Metal backend built without C1 Alien-S leaves");
    return RT_METAL_ERR_UNAVAILABLE;
#endif
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (dev == nil) { if (errbuf && errsz > 0) snprintf(errbuf, errsz, "No Metal GPU device available"); return RT_METAL_ERR_UNAVAILABLE; }
        id<MTLCommandQueue> queue = [dev newCommandQueue];
        if (queue == nil) { RT_MTL_MRC_REL(dev); if (errbuf && errsz > 0) snprintf(errbuf, errsz, "Failed to create MTLCommandQueue"); return RT_METAL_ERR_OOM; }
        bool sg_compiled = false; NSError *err = nil;
        NSString *src = [NSString stringWithUTF8String:rt_metal_msl_source()];
        id<MTLLibrary> lib = nil;
        for (int attempt = rt_metal_device_has_sg(dev) ? 0 : 1; attempt < 2 && lib == nil; ++attempt) {
            MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
            rt_metal_strict_math(opts);
            if (attempt == 1) opts.preprocessorMacros = @{ @"ALIEN_NO_SIMDGROUP_MATRIX" : @"1" };
            err = nil; lib = [dev newLibraryWithSource:src options:opts error:&err];
            RT_MTL_MRC_REL(opts);
            sg_compiled = (lib != nil && attempt == 0);
        }
        if (lib == nil) {
            const char *m = err ? err.localizedDescription.UTF8String : "MSL compile failed";
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s", m ? m : "MSL compile failed");
            RT_MTL_MRC_REL(queue); RT_MTL_MRC_REL(dev); return RT_METAL_ERR_COMPILE;
        }
        RtMetalCtx *ctx = (RtMetalCtx *)calloc(1, sizeof(RtMetalCtx));
        if (!ctx) {
            RT_MTL_MRC_REL(lib); RT_MTL_MRC_REL(queue); RT_MTL_MRC_REL(dev);
            if (errbuf && errsz > 0) snprintf(errbuf, errsz, "Out of host memory for RtMetalCtx");
            return RT_METAL_ERR_OOM;
        }
        ctx->device_cf = RT_MTL_RETAIN_PTR(dev); ctx->queue_cf = RT_MTL_RETAIN_PTR(queue); ctx->library_cf = RT_MTL_RETAIN_PTR(lib);
        RT_MTL_MRC_REL(lib); RT_MTL_MRC_REL(queue); RT_MTL_MRC_REL(dev);
        id<MTLDevice> cdev = RT_MTL_BORROW_DEV(ctx->device_cf);
        id<MTLLibrary> clib = RT_MTL_BORROW_LIB(ctx->library_cf);
        ctx->max_buffer_bytes = (uint64_t)cdev.maxBufferLength;
        ctx->unified_memory = cdev.hasUnifiedMemory ? true : false;
        const char *dn = cdev.name.UTF8String;
        snprintf(ctx->device_name, sizeof(ctx->device_name), "%s", dn ? dn : "Apple Metal GPU");
        id<MTLBuffer> dummy = [cdev newBufferWithLength:RT_METAL_MIN_ALLOC_BYTES options:MTLResourceStorageModeShared];
        if (dummy == nil) { if (errbuf && errsz > 0) snprintf(errbuf, errsz, "Failed to allocate Metal dummy buffer"); rt_metal_destroy(ctx); return RT_METAL_ERR_OOM; }
        ctx->dummy_buf_cf = RT_MTL_RETAIN_PTR(dummy); RT_MTL_MRC_REL(dummy);
        for (int i = 0; i < RT_METAL_KERNEL_COUNT; ++i) {
            bool optional = i >= RT_METAL_BASE_KERNEL_COUNT;
            if (optional && !sg_compiled) continue;
            const char *kname = rt_metal_kernel_name(i);
            id<MTLFunction> fn = [clib newFunctionWithName:[NSString stringWithUTF8String:kname]];
            if (fn == nil) {
                if (optional) { sg_compiled = false; continue; }
                if (errbuf && errsz > 0) snprintf(errbuf, errsz, "Missing MSL function: %s", kname);
                rt_metal_destroy(ctx); return RT_METAL_ERR_COMPILE;
            }
            NSError *perr = nil;
            id<MTLComputePipelineState> pso = [cdev newComputePipelineStateWithFunction:fn error:&perr];
            RT_MTL_MRC_REL(fn);
            if (pso == nil) {
                if (optional) { sg_compiled = false; continue; }
                const char *pm = perr ? perr.localizedDescription.UTF8String : "pipeline failed";
                if (errbuf && errsz > 0) snprintf(errbuf, errsz, "%s: %s", kname, pm ? pm : "");
                rt_metal_destroy(ctx); return RT_METAL_ERR_COMPILE;
            }
            NSUInteger need_tg = optional ? 128u : 256u;
            if (pso.threadExecutionWidth != 32u || pso.maxTotalThreadsPerThreadgroup < need_tg) {
                if (optional) { RT_MTL_MRC_REL(pso); sg_compiled = false; continue; }
                if (errbuf && errsz > 0) snprintf(errbuf, errsz, "Metal GPU unsupported for %s (simdWidth=%lu maxTG=%lu)",
                    kname, (unsigned long)pso.threadExecutionWidth, (unsigned long)pso.maxTotalThreadsPerThreadgroup);
                RT_MTL_MRC_REL(pso); rt_metal_destroy(ctx); return RT_METAL_ERR_UNAVAILABLE;
            }
            ctx->pipelines_cf[i] = RT_MTL_RETAIN_PTR(pso); RT_MTL_MRC_REL(pso);
        }
        if (!sg_compiled) { RT_MTL_RELEASE_PTR(ctx->pipelines_cf[RT_METAL_K_GEMM_F32_SG]); RT_MTL_RELEASE_PTR(ctx->pipelines_cf[RT_METAL_K_GEMM_F16_SG]); }
        const char *no_sg = getenv("ALIEN_METAL_NO_SIMDGROUP");
        ctx->sg_available = sg_compiled;
        ctx->sg_enabled = sg_compiled && !(no_sg && strcmp(no_sg, "1") == 0);
        *out_ctx = ctx;
        return RT_METAL_OK;
    }
}

RtMetalStatus rt_metal_pool_trim(RtMetalCtx *ctx) {
    if (!ctx) return RT_METAL_ERR_INVALID_ARG;
    @autoreleasepool {
        for (size_t i = 0; i < ctx->pool_len; ++i) { RT_MTL_RELEASE_PTR(ctx->pool[i].buf_cf); ctx->pool[i].alloc_bytes = 0; }
        ctx->pool_len = 0; ctx->pool_cached_bytes = 0;
    }
    return RT_METAL_OK;
}

void rt_metal_destroy(RtMetalCtx *ctx) {
    if (!ctx) return;
    @autoreleasepool {
        for (uint32_t i = 0; i < RT_METAL_MAX_SLOTS; ++i)
            if (ctx->slots[i].in_use) { RT_MTL_RELEASE_PTR(ctx->slots[i].buf_cf); ctx->slots[i].in_use = false; ctx->slots[i].logical_bytes = ctx->slots[i].alloc_bytes = 0; }
        ctx->active_handles = 0; ctx->live_bytes = 0;
        rt_metal_pool_trim(ctx);
        for (int i = 0; i < RT_METAL_KERNEL_COUNT; ++i) RT_MTL_RELEASE_PTR(ctx->pipelines_cf[i]);
        RT_MTL_RELEASE_PTR(ctx->dummy_buf_cf); RT_MTL_RELEASE_PTR(ctx->library_cf);
        RT_MTL_RELEASE_PTR(ctx->queue_cf); RT_MTL_RELEASE_PTR(ctx->device_cf);
    }
    free(ctx);
}

RtMetalStatus rt_metal_info(const RtMetalCtx *ctx, RtMetalInfo *o) {
    if (!ctx || !o) return RT_METAL_ERR_INVALID_ARG;
    memset(o, 0, sizeof(*o));
    snprintf(o->device_name, sizeof(o->device_name), "%s", ctx->device_name);
    o->max_buffer_bytes = ctx->max_buffer_bytes; o->unified_memory = ctx->unified_memory;
    o->available = (ctx->device_cf != NULL); o->active_handles = ctx->active_handles;
    o->live_bytes = ctx->live_bytes; o->pool_cached_buffers = (uint64_t)ctx->pool_len;
    o->pool_cached_bytes = ctx->pool_cached_bytes; o->pool_hits = ctx->pool_hits;
    o->pool_misses = ctx->pool_misses; o->dispatches = ctx->dispatches;
    o->simdgroup_matrix = ctx->sg_available; o->simdgroup_enabled = ctx->sg_enabled;
    return RT_METAL_OK;
}

RtMetalStatus rt_metal_sync(RtMetalCtx *ctx) {
    if (!ctx) return RT_METAL_ERR_INVALID_ARG;
    /* All ops currently waitUntilCompleted; fence on queue to be explicit. */
    @autoreleasepool {
        id<MTLCommandBuffer> cmd = [RT_MTL_BORROW_QUEUE(ctx->queue_cf) commandBuffer];
        if (cmd == nil) return RT_METAL_ERR_EXEC;
        [cmd commit];
        [cmd waitUntilCompleted];
        return (cmd.status == MTLCommandBufferStatusCompleted) ? RT_METAL_OK : RT_METAL_ERR_EXEC;
    }
}

const char *rt_metal_last_error(const RtMetalCtx *ctx) { return ctx ? ctx->last_err : "NULL Metal context"; }
uint64_t rt_metal_active_handles(const RtMetalCtx *ctx) { return ctx ? ctx->active_handles : 0; }

RtMetalStatus rt_metal_alloc(RtMetalCtx *ctx, size_t nbytes, uint64_t *out_handle) {
    if (!ctx || !out_handle) return RT_METAL_ERR_INVALID_ARG;
    *out_handle = 0;
    /* Round up to pow2 (<= 4 KiB) or 4 KiB page multiple without overflow. */
    size_t alloc_bytes = (size_t)mtl_as_round_alloc((int64_t)nbytes);
    if (alloc_bytes == 0 || (uint64_t)alloc_bytes > ctx->max_buffer_bytes) {
        rt_metal_set_err(ctx, "Requested Metal buffer exceeds device maxBufferLength");
        return RT_METAL_ERR_OOM;
    }
    int64_t fi = mtl_as_alloc_slot((const uint8_t *)ctx->slots, (int64_t)sizeof(ctx->slots),
                                  (int64_t)sizeof(RtMetalSlot), (int64_t)offsetof(RtMetalSlot, in_use));
    if (fi < 0) {
        rt_metal_set_err(ctx, "Metal handle table exhausted");
        return RT_METAL_ERR_OOM;
    }
    void *buf_cf = NULL;
    /* Check pool for an exact size-class match first. */
    int64_t pi = mtl_as_pool_find((const uint8_t *)ctx->pool, (int64_t)sizeof(ctx->pool),
                                  (int64_t)ctx->pool_len, RT_MTL_POOL_PK, (int64_t)alloc_bytes);
    if (pi >= 0) {
        buf_cf = ctx->pool[pi].buf_cf;
        ctx->pool_cached_bytes -= alloc_bytes;
        ctx->pool[pi] = ctx->pool[--ctx->pool_len];
        ctx->pool_hits++;
    } else {
        @autoreleasepool {
            id<MTLBuffer> buf = [RT_MTL_BORROW_DEV(ctx->device_cf) newBufferWithLength:alloc_bytes
                                                                               options:MTLResourceStorageModeShared];
            if (buf == nil) {
                rt_metal_set_err(ctx, "MTLDevice newBufferWithLength failed");
                return RT_METAL_ERR_OOM;
            }
            buf_cf = RT_MTL_RETAIN_PTR(buf);
            RT_MTL_MRC_REL(buf);
        }
        ctx->pool_misses++;
    }
    RtMetalSlot *s = &ctx->slots[fi];
    uint64_t h = (uint64_t)mtl_as_make_handle(fi, (int64_t)s->gen);
    s->gen = (h >> RT_METAL_SLOT_BITS) & RT_METAL_GEN_MASK;
    s->buf_cf = buf_cf;
    s->logical_bytes = nbytes;
    s->alloc_bytes = alloc_bytes;
    s->in_use = true;
    ctx->active_handles++;
    ctx->live_bytes += (uint64_t)alloc_bytes;
    *out_handle = h;
    return RT_METAL_OK;
}

RtMetalStatus rt_metal_free(RtMetalCtx *ctx, uint64_t handle) {
    RtMetalSlot *s = rt_metal_resolve(ctx, handle);
    if (!s) return RT_METAL_ERR_BAD_HANDLE;
    void *buf_cf = s->buf_cf; size_t ab = s->alloc_bytes;
    s->buf_cf = NULL; s->logical_bytes = s->alloc_bytes = 0; s->in_use = false;
    ctx->active_handles--; ctx->live_bytes -= (uint64_t)ab;
    if (mtl_as_pool_can_admit((int64_t)ab, (int64_t)ctx->pool_len, (int64_t)ctx->pool_cached_bytes)) {
        ctx->pool[ctx->pool_len++] = (RtMetalPoolEntry){ buf_cf, ab };
        ctx->pool_cached_bytes += (uint64_t)ab;
    } else { @autoreleasepool { RT_MTL_RELEASE_PTR(buf_cf); } }
    return RT_METAL_OK;
}

RtMetalStatus rt_metal_upload(RtMetalCtx *ctx, uint64_t h, const void *src, size_t n) {
    RtMetalSlot *s = rt_metal_resolve(ctx, h);
    if (!s) return RT_METAL_ERR_BAD_HANDLE;
    if (n > s->logical_bytes || (n > 0 && !src)) return RT_METAL_ERR_INVALID_ARG;
    if (n > 0) memcpy([RT_MTL_BORROW_BUF(s->buf_cf) contents], src, n);
    return RT_METAL_OK;
}

RtMetalStatus rt_metal_download(RtMetalCtx *ctx, uint64_t h, void *dst, size_t n) {
    RtMetalSlot *s = rt_metal_resolve(ctx, h);
    if (!s) return RT_METAL_ERR_BAD_HANDLE;
    if (n > s->logical_bytes || (n > 0 && !dst)) return RT_METAL_ERR_INVALID_ARG;
    if (n > 0) memcpy(dst, [RT_MTL_BORROW_BUF(s->buf_cf) contents], n);
    return RT_METAL_OK;
}

/* Shared Alien-S planner bridge: resolves handles, validates via mtl_as_plan_op, handles zero-fill. */
static inline uint32_t rt_mtl_f32_bits(float f) { uint32_t b = 0; memcpy(&b, &f, 4); return b; }

static int rt_mtl_prep(RtMetalCtx *ctx, int k, int nb, const uint64_t hs[4], int opt_idx,
                       const uint64_t ps[9], void *bptrs[4], uint8_t out[80], RtMetalStatus *err_st) {
    uint64_t req[24] = { (uint64_t)k };
    for (int i = 0; i < nb; ++i) {
        if (i == opt_idx && hs[i] == 0u) bptrs[i] = ctx ? ctx->dummy_buf_cf : NULL;
        else {
            RtMetalSlot *s = rt_metal_resolve(ctx, hs[i]);
            if (!s) { *err_st = RT_METAL_ERR_BAD_HANDLE; return -1; }
            bptrs[i] = s->buf_cf; req[5 + i] = (uint64_t)s->logical_bytes;
        }
        req[1 + i] = hs[i];
    }
    memcpy(&req[12], ps, 9u * sizeof(uint64_t));
    memset(out, 0, 80);
    int64_t rc = mtl_as_plan_op((const uint8_t *)req, (int64_t)sizeof(req), out, 80);
    if (rc < 0) { *err_st = (RtMetalStatus)rc; return -1; }
    if (rc == 1) { *err_st = RT_METAL_OK; return 1; }
    if (rc == 2) {
        uint64_t zb = 0; memcpy(&zb, out + 64, 8);
        memset([RT_MTL_BORROW_BUF(bptrs[nb - 1]) contents], 0, (size_t)zb);
        *err_st = RT_METAL_OK; return 1;
    }
    return 0;
}

static RtMetalStatus rt_metal_encode(RtMetalCtx *ctx, int kidx, RtMetalSlot *const *bufs, int nbufs,
                                     const void *params, size_t psz, MTLSize grid, MTLSize tg) {
    @autoreleasepool {
        id<MTLCommandBuffer> cmd = [RT_MTL_BORROW_QUEUE(ctx->queue_cf) commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        if (!cmd || !enc) return RT_METAL_ERR_EXEC;
        [enc setComputePipelineState:RT_MTL_BORROW_PSO(ctx->pipelines_cf[kidx])];
        for (int i = 0; i < nbufs; ++i) [enc setBuffer:RT_MTL_BORROW_BUF(bufs[i]->buf_cf) offset:0 atIndex:(NSUInteger)i];
        [enc setBytes:params length:psz atIndex:(NSUInteger)nbufs];
        [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
        [enc endEncoding];
        return rt_metal_commit_and_wait(ctx, cmd);
    }
}

#define RT_MTL_BEGIN_ENC(KIDX, NB, BPTRS, PARAMS, PSZ) \
    @autoreleasepool { \
        id<MTLCommandBuffer> cmd = [RT_MTL_BORROW_QUEUE(ctx->queue_cf) commandBuffer]; \
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder]; \
        if (!cmd || !enc) return RT_METAL_ERR_EXEC; \
        [enc setComputePipelineState:RT_MTL_BORROW_PSO(ctx->pipelines_cf[(KIDX)])]; \
        for (int _i = 0; _i < (NB); ++_i) [enc setBuffer:RT_MTL_BORROW_BUF((BPTRS)[_i]) offset:0 atIndex:(NSUInteger)_i]; \
        [enc setBytes:(PARAMS) length:(PSZ) atIndex:(NSUInteger)(NB)];

#define RT_MTL_END_TAIL \
        [enc endEncoding]; \
        return rt_metal_commit_and_wait(ctx, cmd); \
    }

static MTLSize rt_metal_grid_1d(uint64_t n) {
    return MTLSizeMake((NSUInteger)((n - 1u) / 256u + 1u), 1, 1);
}

static RtMetalStatus rt_metal_gemm_impl(RtMetalCtx *ctx, int kidx, int sg_kidx, uint64_t h_a, uint64_t h_b,
                                        uint64_t h_c, uint32_t M, uint32_t N, uint32_t K, bool ta, bool tb) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { h_a, h_b, h_c, 0 }, ps[9] = { M, N, K, ta ? 1u : 0u, tb ? 1u : 0u };
    if (rt_mtl_prep(ctx, kidx, 3, hs, -1, ps, bp, out, &st) != 0) return st;
    bool use_sg = ctx->sg_enabled && M >= 16u && N >= 16u && K >= 16u &&
                  ctx->pipelines_cf[sg_kidx] != NULL;
    uint32_t tile = use_sg ? 64u : 16u;
    MTLSize tg = use_sg ? MTLSizeMake(128, 1, 1) : MTLSizeMake(16, 16, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((N - 1u) / tile + 1u),
                               (NSUInteger)((M - 1u) / tile + 1u), 1);
    RT_MTL_BEGIN_ENC(use_sg ? sg_kidx : kidx, 3, bp, out, 20u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_gemm_f32(RtMetalCtx *ctx, uint64_t a, uint64_t b, uint64_t c, uint32_t M, uint32_t N, uint32_t K, bool ta, bool tb) {
    return rt_metal_gemm_impl(ctx, RT_METAL_K_GEMM_F32, RT_METAL_K_GEMM_F32_SG, a, b, c, M, N, K, ta, tb);
}
RtMetalStatus rt_metal_gemm_f16(RtMetalCtx *ctx, uint64_t a, uint64_t b, uint64_t c, uint32_t M, uint32_t N, uint32_t K, bool ta, bool tb) {
    return rt_metal_gemm_impl(ctx, RT_METAL_K_GEMM_F16, RT_METAL_K_GEMM_F16_SG, a, b, c, M, N, K, ta, tb);
}

static RtMetalStatus rt_metal_gemv_impl(RtMetalCtx *ctx, int kidx, uint64_t a, uint64_t b, uint64_t y, uint32_t N, uint32_t K, bool tb) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { a, b, y, 0 }, ps[9] = { N, K, tb ? 1u : 0u };
    if (rt_mtl_prep(ctx, kidx, 3, hs, -1, ps, bp, out, &st) != 0) return st;
    MTLSize tg = MTLSizeMake(128, 1, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((N - 1u) / 4u + 1u), 1, 1);
    RT_MTL_BEGIN_ENC(kidx, 3, bp, out, 16u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_gemv_f32(RtMetalCtx *ctx, uint64_t a, uint64_t b, uint64_t y, uint32_t N, uint32_t K, bool tb) {
    return rt_metal_gemv_impl(ctx, RT_METAL_K_GEMV_F32, a, b, y, N, K, tb);
}
RtMetalStatus rt_metal_gemv_f16(RtMetalCtx *ctx, uint64_t a, uint64_t b, uint64_t y, uint32_t N, uint32_t K, bool tb) {
    return rt_metal_gemv_impl(ctx, RT_METAL_K_GEMV_F16, a, b, y, N, K, tb);
}

RtMetalStatus rt_metal_q8_0_gemv(RtMetalCtx *ctx, uint64_t a, uint64_t w, uint64_t s, uint64_t y, uint32_t N, uint32_t K) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { a, w, s, y }, ps[9] = { N, K };
    if (rt_mtl_prep(ctx, RT_METAL_K_Q8_0_GEMV, 4, hs, -1, ps, bp, out, &st) != 0) return st;
    MTLSize tg = MTLSizeMake(128, 1, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((N - 1u) / 8u + 1u), 1, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_Q8_0_GEMV, 4, bp, out, 16u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_q4_g32_gemv(RtMetalCtx *ctx, uint64_t a, uint64_t w, uint64_t s, uint64_t y, uint32_t N, uint32_t K, uint32_t gs) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { a, w, s, y }, ps[9] = { N, K, gs };
    if (rt_mtl_prep(ctx, RT_METAL_K_Q4_G32_GEMV, 4, hs, -1, ps, bp, out, &st) != 0) return st;
    MTLSize tg = MTLSizeMake(128, 1, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((N - 1u) / 8u + 1u), 1, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_Q4_G32_GEMV, 4, bp, out, 16u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_rmsnorm_f32(RtMetalCtx *ctx, uint64_t x, uint64_t w, uint64_t y, uint32_t rows, uint32_t D, float eps) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { x, w, y, 0 }, ps[9] = { rows, D, rt_mtl_f32_bits(eps) };
    if (rt_mtl_prep(ctx, RT_METAL_K_RMSNORM_F32, 3, hs, 1, ps, bp, out, &st) != 0) return st;
    MTLSize tg = MTLSizeMake(256, 1, 1);
    MTLSize grid = MTLSizeMake(rows, 1, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_RMSNORM_F32, 3, bp, out, 16u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_rope_f32(RtMetalCtx *ctx, uint64_t x, uint64_t c, uint64_t s, uint64_t y, uint32_t r, uint32_t S, uint32_t D, bool bwd) {
    return rt_metal_rope_ex_f32(ctx, x, c, s, y, r, S, D, 0u, bwd);
}

RtMetalStatus rt_metal_rope_ex_f32(RtMetalCtx *ctx, uint64_t x, uint64_t c, uint64_t s, uint64_t y,
                                   uint32_t rows, uint32_t S, uint32_t D, uint32_t pos_off, bool bwd) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { x, c, s, y }, ps[9] = { rows, S, D, pos_off, bwd ? 1u : 0u };
    if (rt_mtl_prep(ctx, RT_METAL_K_ROPE_F32, 4, hs, -1, ps, bp, out, &st) != 0) return st;
    uint64_t total = 0; memcpy(&total, out + 72, 8);
    MTLSize tg = MTLSizeMake(256, 1, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((total - 1u) / 256u + 1u), 1, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_ROPE_F32, 4, bp, out, 20u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_softmax_f32(RtMetalCtx *ctx, uint64_t x, uint64_t y, uint32_t rows, uint32_t D) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { x, y, 0, 0 }, ps[9] = { rows, D };
    if (rt_mtl_prep(ctx, RT_METAL_K_SOFTMAX_F32, 2, hs, -1, ps, bp, out, &st) != 0) return st;
    MTLSize tg = MTLSizeMake(256, 1, 1);
    MTLSize grid = MTLSizeMake(rows, 1, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_SOFTMAX_F32, 2, bp, out, 8u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_causal_sdpa_f32(RtMetalCtx *ctx, uint64_t q, uint64_t k, uint64_t v, uint64_t o,
                                       uint32_t B, uint32_t H, uint32_t Hkv, uint32_t Sq, uint32_t Sk,
                                       uint32_t D, float scale, bool causal) {
    return rt_metal_sdpa_strided_f32(ctx, q, k, v, o, B, H, Hkv, Sq, Sk, Sk, D, scale, causal);
}

RtMetalStatus rt_metal_sdpa_strided_f32(RtMetalCtx *ctx, uint64_t q, uint64_t k, uint64_t v, uint64_t o,
                                        uint32_t B, uint32_t H, uint32_t Hkv, uint32_t Sq, uint32_t Sk,
                                        uint32_t Skc, uint32_t D, float scale, bool causal) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { q, k, v, o }, ps[9] = { B, H, Hkv, Sq, Sk, Skc, D, rt_mtl_f32_bits(scale), causal ? 1u : 0u };
    if (rt_mtl_prep(ctx, RT_METAL_K_SDPA_F32, 4, hs, -1, ps, bp, out, &st) != 0) return st;
    uint64_t bh_kv = 0, nrows = 0; memcpy(&bh_kv, out + 64, 8); memcpy(&nrows, out + 72, 8);
    uint32_t split = ctx->sdpa_split ? ctx->sdpa_split : rt_metal_sdpa_auto_split(nrows, bh_kv);
    uint32_t rows_per_tg = 4u / split;
    memcpy(out + 36, &split, 4);
    MTLSize tg = MTLSizeMake(128, 1, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((nrows - 1u) / rows_per_tg + 1u), (NSUInteger)bh_kv, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_SDPA_F32, 4, bp, out, 40u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_swiglu_f32(RtMetalCtx *ctx, uint64_t g, uint64_t u, uint64_t o, uint32_t n) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { g, u, o, 0 }, ps[9] = { n };
    if (rt_mtl_prep(ctx, RT_METAL_K_SWIGLU_F32, 3, hs, -1, ps, bp, out, &st) != 0) return st;
    MTLSize tg = MTLSizeMake(256, 1, 1);
    MTLSize grid = MTLSizeMake((NSUInteger)((n - 1u) / 256u + 1u), 1, 1);
    RT_MTL_BEGIN_ENC(RT_METAL_K_SWIGLU_F32, 3, bp, out, 4u)
    [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    RT_MTL_END_TAIL
}

RtMetalStatus rt_metal_add_f32(RtMetalCtx *ctx, uint64_t a, uint64_t b, uint64_t o, uint32_t n) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { a, b, o, 0 }, ps[9] = { n };
    if (rt_mtl_prep(ctx, RT_METAL_K_ADD_F32, 3, hs, -1, ps, bp, out, &st) != 0) return st;
    RtMetalSlot *sl[3] = { rt_metal_resolve(ctx, a), rt_metal_resolve(ctx, b), rt_metal_resolve(ctx, o) };
    return rt_metal_encode(ctx, RT_METAL_K_ADD_F32, sl, 3, out, 4u, rt_metal_grid_1d(n), MTLSizeMake(256, 1, 1));
}

static RtMetalStatus rt_metal_cast_impl(RtMetalCtx *ctx, int kidx, uint64_t x, uint64_t y, uint32_t n) {
    void *bp[4] = {0}; uint8_t out[80]; RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { x, y, 0, 0 }, ps[9] = { n };
    if (rt_mtl_prep(ctx, kidx, 2, hs, -1, ps, bp, out, &st) != 0) return st;
    RtMetalSlot *sl[2] = { rt_metal_resolve(ctx, x), rt_metal_resolve(ctx, y) };
    return rt_metal_encode(ctx, kidx, sl, 2, out, 4u, rt_metal_grid_1d(n), MTLSizeMake(256, 1, 1));
}

RtMetalStatus rt_metal_cast_f32_to_f16(RtMetalCtx *ctx, uint64_t x, uint64_t y, uint32_t n) { return rt_metal_cast_impl(ctx, RT_METAL_K_CAST_F32_F16, x, y, n); }
RtMetalStatus rt_metal_cast_f16_to_f32(RtMetalCtx *ctx, uint64_t x, uint64_t y, uint32_t n) { return rt_metal_cast_impl(ctx, RT_METAL_K_CAST_F16_F32, x, y, n); }

RtMetalStatus rt_metal_embed_f32(RtMetalCtx *ctx, uint64_t h_table, uint64_t h_ids, uint64_t h_out,
                                 uint32_t T, uint32_t D, uint32_t V, RtMetalIdKind ik) {
    void *bp[4] = {0};
    uint8_t out[80];
    RtMetalStatus st = RT_METAL_OK;
    uint64_t hs[4] = { h_table, h_ids, h_out, 0 };
    uint64_t ps[9] = { T, D, V, (uint64_t)ik };
    if (rt_mtl_prep(ctx, RT_METAL_K_EMBED_F32, 3, hs, -1, ps, bp, out, &st) != 0) return st;
    if (!rt_metal_embed_ids_ok([RT_MTL_BORROW_BUF(bp[1]) contents], T, V, ik)) {
        rt_metal_set_err(ctx, "embed token id out of range [0, V)");
        return RT_METAL_ERR_INVALID_ARG;
    }
    uint64_t td = 0;
    memcpy(&td, out + 72, 8);
    RtMetalSlot *sl[3] = {
        rt_metal_resolve(ctx, h_table),
        rt_metal_resolve(ctx, h_ids),
        rt_metal_resolve(ctx, h_out)
    };
    return rt_metal_encode(ctx, RT_METAL_K_EMBED_F32, sl, 3, out, 16u, rt_metal_grid_1d(td), MTLSizeMake(256, 1, 1));
}

RtMetalStatus rt_metal_copy_strided_f32(RtMetalCtx *ctx, uint64_t h_src, uint64_t h_dst, const RtMetalCopy3D *c) {
    RtMetalSlot *ss = rt_metal_resolve(ctx, h_src), *sd = rt_metal_resolve(ctx, h_dst);
    if (!ss || !sd) return RT_METAL_ERR_BAD_HANDLE;
    if (!c || ss == sd) return RT_METAL_ERR_INVALID_ARG;
    RtMetalStatus st = rt_metal_copy3d_check(c, (uint64_t)(ss->logical_bytes / 4u), (uint64_t)(sd->logical_bytes / 4u));
    if (st != RT_METAL_OK || c->n0 == 0u || c->n1 == 0u || c->n2 == 0u) return st;
    RtMetalSlot *sl[2] = { ss, sd };
    RtMetalCopyParams p = { c->n0, c->n1, c->n2, 0u, c->src_off, c->src_s0, c->src_s1, c->dst_off, c->dst_s0, c->dst_s1 };
    MTLSize grid = MTLSizeMake((NSUInteger)((c->n2 - 1u) / 32u + 1u), (NSUInteger)((c->n1 - 1u) / 4u + 1u),
                               (NSUInteger)c->n0);
    return rt_metal_encode(ctx, RT_METAL_K_COPY_F32, sl, 2, &p, sizeof(p), grid, MTLSizeMake(32, 4, 1));
}

RtMetalStatus rt_metal_set_simdgroup(RtMetalCtx *ctx, bool enable) {
    if (!ctx) return RT_METAL_ERR_INVALID_ARG;
    if (enable && !ctx->sg_available) return RT_METAL_ERR_UNAVAILABLE;
    ctx->sg_enabled = enable; return RT_METAL_OK;
}
bool rt_metal_simdgroup_active(const RtMetalCtx *ctx) { return ctx ? ctx->sg_enabled : false; }
RtMetalStatus rt_metal_set_sdpa_split(RtMetalCtx *ctx, uint32_t split) {
    if (!ctx || (split != 0u && split != 1u && split != 2u && split != 4u)) return RT_METAL_ERR_INVALID_ARG;
    ctx->sdpa_split = split; return RT_METAL_OK;
}
void *rt_metal_buffer_contents(RtMetalCtx *ctx, uint64_t h, size_t *out_lb) {
    RtMetalSlot *s = rt_metal_resolve(ctx, h);
    if (out_lb) *out_lb = s ? s->logical_bytes : 0u;
    return s ? [RT_MTL_BORROW_BUF(s->buf_cf) contents] : NULL;
}

#else /* !defined(__APPLE__) || !RT_METAL_HAVE_GENERATED_MSL: clean C11 unavailable stubs */

bool rt_metal_is_available(void) { return false; }
RtMetalStatus rt_metal_init(RtMetalCtx **out_ctx, char *errbuf, size_t errsz) {
    if (out_ctx) *out_ctx = NULL;
    if (errbuf && errsz > 0) {
#if defined(__APPLE__)
        const char *m = "Metal backend built without generated MSL (ALIEN_ML_HAVE_GENERATED_MSL)";
#else
        const char *m = "Metal backend requires Apple Silicon / macOS (__APPLE__)";
#endif
        size_t l = strlen(m); if (l >= errsz) l = errsz - 1; memcpy(errbuf, m, l); errbuf[l] = '\0';
    }
    return RT_METAL_ERR_UNAVAILABLE;
}
void rt_metal_destroy(RtMetalCtx *c) { (void)c; }
RtMetalStatus rt_metal_info(const RtMetalCtx *c, RtMetalInfo *o) { (void)c; if (o) memset(o, 0, sizeof(*o)); return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_sync(RtMetalCtx *c) { (void)c; return RT_METAL_ERR_UNAVAILABLE; }
const char *rt_metal_last_error(const RtMetalCtx *c) { (void)c; return "Metal unavailable"; }
uint64_t rt_metal_active_handles(const RtMetalCtx *c) { (void)c; return 0; }
RtMetalStatus rt_metal_alloc(RtMetalCtx *c, size_t n, uint64_t *o) { (void)c; (void)n; if (o) *o = 0; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_free(RtMetalCtx *c, uint64_t h) { (void)c; (void)h; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_upload(RtMetalCtx *c, uint64_t h, const void *s, size_t n) { (void)c; (void)h; (void)s; (void)n; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_download(RtMetalCtx *c, uint64_t h, void *d, size_t n) { (void)c; (void)h; (void)d; (void)n; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_pool_trim(RtMetalCtx *c) { (void)c; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_gemm_f32(RtMetalCtx *c, uint64_t a, uint64_t b, uint64_t d, uint32_t M, uint32_t N, uint32_t K, bool ta, bool tb) { (void)c; (void)a; (void)b; (void)d; (void)M; (void)N; (void)K; (void)ta; (void)tb; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_gemm_f16(RtMetalCtx *c, uint64_t a, uint64_t b, uint64_t d, uint32_t M, uint32_t N, uint32_t K, bool ta, bool tb) { (void)c; (void)a; (void)b; (void)d; (void)M; (void)N; (void)K; (void)ta; (void)tb; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_gemv_f32(RtMetalCtx *c, uint64_t a, uint64_t b, uint64_t y, uint32_t N, uint32_t K, bool tb) { (void)c; (void)a; (void)b; (void)y; (void)N; (void)K; (void)tb; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_gemv_f16(RtMetalCtx *c, uint64_t a, uint64_t b, uint64_t y, uint32_t N, uint32_t K, bool tb) { (void)c; (void)a; (void)b; (void)y; (void)N; (void)K; (void)tb; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_q8_0_gemv(RtMetalCtx *c, uint64_t a, uint64_t w, uint64_t s, uint64_t y, uint32_t N, uint32_t K) { (void)c; (void)a; (void)w; (void)s; (void)y; (void)N; (void)K; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_q4_g32_gemv(RtMetalCtx *c, uint64_t a, uint64_t w, uint64_t s, uint64_t y, uint32_t N, uint32_t K, uint32_t g) { (void)c; (void)a; (void)w; (void)s; (void)y; (void)N; (void)K; (void)g; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_rmsnorm_f32(RtMetalCtx *c, uint64_t x, uint64_t w, uint64_t y, uint32_t r, uint32_t D, float e) { (void)c; (void)x; (void)w; (void)y; (void)r; (void)D; (void)e; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_rope_f32(RtMetalCtx *c, uint64_t x, uint64_t co, uint64_t si, uint64_t y, uint32_t r, uint32_t S, uint32_t D, bool b) { (void)c; (void)x; (void)co; (void)si; (void)y; (void)r; (void)S; (void)D; (void)b; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_rope_ex_f32(RtMetalCtx *c, uint64_t x, uint64_t co, uint64_t si, uint64_t y, uint32_t r, uint32_t S, uint32_t D, uint32_t p, bool b) { (void)c; (void)x; (void)co; (void)si; (void)y; (void)r; (void)S; (void)D; (void)p; (void)b; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_softmax_f32(RtMetalCtx *c, uint64_t x, uint64_t y, uint32_t r, uint32_t D) { (void)c; (void)x; (void)y; (void)r; (void)D; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_causal_sdpa_f32(RtMetalCtx *c, uint64_t q, uint64_t k, uint64_t v, uint64_t o, uint32_t B, uint32_t H, uint32_t Hk, uint32_t Sq, uint32_t Sk, uint32_t D, float sc, bool ca) { (void)c; (void)q; (void)k; (void)v; (void)o; (void)B; (void)H; (void)Hk; (void)Sq; (void)Sk; (void)D; (void)sc; (void)ca; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_sdpa_strided_f32(RtMetalCtx *c, uint64_t q, uint64_t k, uint64_t v, uint64_t o, uint32_t B, uint32_t H, uint32_t Hk, uint32_t Sq, uint32_t Sk, uint32_t Skc, uint32_t D, float sc, bool ca) { (void)c; (void)q; (void)k; (void)v; (void)o; (void)B; (void)H; (void)Hk; (void)Sq; (void)Sk; (void)Skc; (void)D; (void)sc; (void)ca; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_swiglu_f32(RtMetalCtx *c, uint64_t g, uint64_t u, uint64_t o, uint32_t n) { (void)c; (void)g; (void)u; (void)o; (void)n; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_add_f32(RtMetalCtx *c, uint64_t a, uint64_t b, uint64_t o, uint32_t n) { (void)c; (void)a; (void)b; (void)o; (void)n; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_embed_f32(RtMetalCtx *c, uint64_t t, uint64_t i, uint64_t o, uint32_t T, uint32_t D, uint32_t V, RtMetalIdKind k) { (void)c; (void)t; (void)i; (void)o; (void)T; (void)D; (void)V; (void)k; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_cast_f32_to_f16(RtMetalCtx *c, uint64_t x, uint64_t y, uint32_t n) { (void)c; (void)x; (void)y; (void)n; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_cast_f16_to_f32(RtMetalCtx *c, uint64_t x, uint64_t y, uint32_t n) { (void)c; (void)x; (void)y; (void)n; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_copy_strided_f32(RtMetalCtx *c, uint64_t s, uint64_t d, const RtMetalCopy3D *cp) { (void)c; (void)s; (void)d; (void)cp; return RT_METAL_ERR_UNAVAILABLE; }
RtMetalStatus rt_metal_set_simdgroup(RtMetalCtx *c, bool e) { (void)c; (void)e; return RT_METAL_ERR_UNAVAILABLE; }
bool rt_metal_simdgroup_active(const RtMetalCtx *c) { (void)c; return false; }
RtMetalStatus rt_metal_set_sdpa_split(RtMetalCtx *c, uint32_t s) { (void)c; (void)s; return RT_METAL_ERR_UNAVAILABLE; }
void *rt_metal_buffer_contents(RtMetalCtx *c, uint64_t h, size_t *o) { (void)c; (void)h; if (o) *o = 0; return NULL; }

#endif
