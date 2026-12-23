#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include "rt_dw_stream.h"
#include "rt_device_abi.h"

#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <fenv.h>
#include <poll.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

#include "rt_dw_stream_ptx.h"

#define DW_ALIGN 256u

typedef struct { size_t at[RT_DW_COLUMNS], bytes; } DwLayout;
typedef struct { uint8_t *data; size_t sparse_ids, uhm_ids; } DwHost;
typedef struct { uint64_t options, indices, host_ring, slab_ring, stage; } DwAllocSizes;
typedef struct { uint64_t copy[3][RT_DW_COLUMNS], a[22]; uint32_t blk[4]; } DwCudaSubmitPlan;
enum { OUT_FREE, OUT_FILL, OUT_READY, OUT_LEASED, OUT_FAULTED };
typedef struct {
    rt_dw_gpu_slab_t view;
    int state;
    CUevent ready, consumed;
    bool released;
    CUstream compute;
} DwOutput;

#define DW_CUDA_SYMBOLS(X) \
    X(cuInit, cuInit, (unsigned)) \
    X(cuCtxGetCurrent, cuCtxGetCurrent, (CUcontext *)) \
    X(cuCtxGetDevice, cuCtxGetDevice, (CUdevice *)) \
    X(cuDeviceGetAttribute, cuDeviceGetAttribute, (int *, int, CUdevice)) \
    X(cuCtxPushCurrent, cuCtxPushCurrent_v2, (CUcontext)) \
    X(cuCtxPopCurrent, cuCtxPopCurrent_v2, (CUcontext *)) \
    X(cuMemHostAlloc, cuMemHostAlloc, (void **, size_t, unsigned)) \
    X(cuMemFreeHost, cuMemFreeHost, (void *)) \
    X(cuMemAlloc, cuMemAlloc_v2, (CUdeviceptr *, size_t)) \
    X(cuMemFree, cuMemFree_v2, (CUdeviceptr)) \
    X(cuMemcpyHtoD, cuMemcpyHtoD_v2, (CUdeviceptr, const void *, size_t)) \
    X(cuMemcpyHtoDAsync, cuMemcpyHtoDAsync_v2, (CUdeviceptr, const void *, size_t, CUstream)) \
    X(cuModuleLoadDataEx, cuModuleLoadDataEx, (CUmodule *, const void *, unsigned, CUjit_option *, void **)) \
    X(cuModuleUnload, cuModuleUnload, (CUmodule)) \
    X(cuModuleGetFunction, cuModuleGetFunction, (CUfunction *, CUmodule, const char *)) \
    X(cuStreamCreate, cuStreamCreate, (CUstream *, unsigned)) \
    X(cuStreamDestroy, cuStreamDestroy_v2, (CUstream)) \
    X(cuStreamSynchronize, cuStreamSynchronize, (CUstream)) \
    X(cuStreamWaitEvent, cuStreamWaitEvent, (CUstream, CUevent, unsigned)) \
    X(cuEventCreate, cuEventCreate, (CUevent *, unsigned)) \
    X(cuEventDestroy, cuEventDestroy_v2, (CUevent)) \
    X(cuEventRecord, cuEventRecord, (CUevent, CUstream)) \
    X(cuEventSynchronize, cuEventSynchronize, (CUevent)) \
    X(cuLaunchKernel, cuLaunchKernel, (CUfunction, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, \
                                    unsigned, CUstream, void **, void **))

typedef struct {
#define DW_DECLARE(field, symbol, args) CUresult (*field) args;
    DW_CUDA_SYMBOLS(DW_DECLARE)
#undef DW_DECLARE
    void *lib;
    CUcontext ctx;
    CUmodule module;
    CUfunction dense, hash, uhm;
    CUstream copy;
    CUevent input_done;
    CUdeviceptr slabs, stage, options;
} DwCuda;

struct rt_dw_stream {
    DwCuda cu;
    rt_dw_source_t source;
    rt_dw_stream_config_t cfg;
    DwHost host[RT_DW_HOST_SLOTS];
    DwOutput output[RT_DW_SLAB_SLOTS];
    DwLayout input_layout, output_layout, stage_layout;
    size_t dense, sparse_rows, uhm_rows, uhm_cells, labels;
    unsigned offset_width;
    uint8_t *scratch, *indices, *options;
    void *host_ring, *cpu_slabs;
    int cancel[2];
    pthread_mutex_t mutex;
    pthread_cond_t change;
    pthread_t producer, uploader;
    uint64_t produced, host_done, published, acquired;
    int32_t input_status, final_status;
    bool started, have_producer, have_uploader, stopping, input_ended, finished, cuda_faulted;
};

/* Freestanding zero-UND Alien leaves (ext/ml/kernels/rt_dw_stream_leaves.aln). */
extern uint32_t dw_fs_dense_bits(uint32_t xb, uint32_t mb, uint32_t ib);
extern uint64_t dw_fs_hash_ref(uint64_t id, uint64_t seed, uint64_t rows);
extern int32_t dw_fs_uhm_ref(int64_t *out, uint64_t max_len, const int64_t *ids, uint64_t ilen);
extern int32_t dw_fs_pack_options(uint8_t *options, const rt_dw_stream_config_t *cfg);
extern int32_t dw_fs_plan(void *plan, const rt_dw_stream_config_t *cfg);
extern int32_t dw_fs_init_slots(const void *plan, void *hr, uint64_t sb, uint32_t be, DwHost *h, DwOutput *o, uint64_t os);
extern int32_t dw_fs_decode_column(uint8_t *dst, uint64_t n, uint32_t w, uint32_t tag, int32_t flt, const uint8_t *src, uint64_t sn);
extern int32_t dw_fs_decode(const void *plan, const rt_dw_stream_config_t *cfg, uint8_t *idx, DwHost *h, const uint8_t *p, uint64_t n);
extern int32_t dw_fs_bind_view(const void *plan, int32_t dt, const DwHost *h, rt_dw_gpu_slab_t *v, uint64_t seq);
extern int32_t dw_fs_cpu_transform(const void *plan, const rt_dw_stream_config_t *cfg, const uint8_t *opt, const DwHost *h, const rt_dw_gpu_slab_t *v);
extern int32_t dw_fs_frame_size(const uint8_t *p, uint64_t cap, size_t *out_len);
extern int32_t dw_fs_mem_next(const uint8_t *mem, uint64_t tot, size_t *at_io, uint64_t cap, const uint8_t **f, size_t *n);
extern int32_t dw_fs_read_want(int32_t kind, uint64_t len, uint64_t done, uint64_t pos, uint64_t end, uint64_t smax, int32_t bnd, uint64_t *out);
extern int32_t dw_fs_mem_open_ok(const void *buf, uint64_t len);
extern int32_t dw_fs_alloc_sizes(const void *plan, const rt_dw_stream_config_t *cfg, DwAllocSizes *out);
extern int32_t dw_fs_cuda_caps_ok(const uint32_t *one_ptr, uint64_t ctx, int32_t major);
extern int32_t dw_fs_cuda_submit_plan(const void *plan, const rt_dw_stream_config_t *cfg, uint64_t stg, uint64_t opt, const DwHost *h, const rt_dw_gpu_slab_t *v, DwCudaSubmitPlan *out);
extern int32_t dw_fs_produce_step(const void *q, uint32_t *slot_out);
extern int32_t dw_fs_norm_cb_rc(int32_t rc, int32_t is_rewind);
extern int32_t dw_fs_produce_finish(void *q, int32_t rc, int32_t is_commit);
extern int32_t dw_fs_upload_step(const void *q, DwOutput *outputs, uint64_t out_stride, uint64_t *meta);
extern int32_t dw_fs_upload_done(void *q, int32_t rc);
extern int32_t dw_fs_acquire_step(const void *q, uint32_t *slot_out);
extern int32_t dw_fs_acquire_commit(void *q, DwOutput *o, uint64_t os, uint32_t slot, uint64_t cu, rt_dw_gpu_slab_t *v);
extern int32_t dw_fs_release_match(const DwOutput *o, uint64_t os, const rt_dw_gpu_slab_t *slab, uint32_t *slot_out);
extern int32_t dw_fs_release_commit(void *q, DwOutput *o, uint64_t os, uint32_t slot, int32_t faulted);
extern int32_t dw_fs_any_leased(const DwOutput *o, uint64_t os);

/* C-ABI layout pins matching ext/ml/kernels/rt_dw_stream_leaves.aln. */
_Static_assert(sizeof(size_t) == 8 && _Alignof(size_t) == 8 && sizeof(void *) == 8 && sizeof(bool) == 1, "64-bit LP64 ABI");
_Static_assert(sizeof(rt_dw_stream_config_t) == 96 && offsetof(rt_dw_stream_config_t, batch_size) == 0 &&
               offsetof(rt_dw_stream_config_t, d_dense) == 4 && offsetof(rt_dw_stream_config_t, n_tables) == 8 &&
               offsetof(rt_dw_stream_config_t, n_uhm_seqs) == 12 && offsetof(rt_dw_stream_config_t, uhm_max_len) == 16 &&
               offsetof(rt_dw_stream_config_t, n_task_labels) == 20 && offsetof(rt_dw_stream_config_t, backend) == 24 &&
               offsetof(rt_dw_stream_config_t, repeat) == 28 && offsetof(rt_dw_stream_config_t, sparse_offset_dtype) == 32 &&
               offsetof(rt_dw_stream_config_t, max_sparse_ids) == 40 && offsetof(rt_dw_stream_config_t, max_uhm_ids) == 48 &&
               offsetof(rt_dw_stream_config_t, max_frame_bytes) == 56 && offsetof(rt_dw_stream_config_t, table_rows) == 64 &&
               offsetof(rt_dw_stream_config_t, hash_seed) == 72 && offsetof(rt_dw_stream_config_t, mean) == 80 &&
               offsetof(rt_dw_stream_config_t, inv_std) == 88, "rt_dw_stream_config_t layout");
_Static_assert(sizeof(DwLayout) == 64 && offsetof(DwLayout, bytes) == 56 && sizeof(DwHost) == 24 &&
               offsetof(DwHost, sparse_ids) == 8 && offsetof(DwHost, uhm_ids) == 16 && offsetof(DwOutput, view) == 0 &&
               offsetof(DwOutput, state) == 272 && offsetof(DwOutput, released) == 296 && offsetof(DwOutput, compute) == 304 &&
               sizeof(DwAllocSizes) == 40 && offsetof(DwAllocSizes, stage) == 32 && sizeof(DwCudaSubmitPlan) == 360 &&
               offsetof(DwCudaSubmitPlan, a) == 168 && offsetof(DwCudaSubmitPlan, blk) == 344, "Dw helper layouts");
_Static_assert(sizeof(RtDlPtrArg) == 24 && offsetof(RtDlPtrArg, numel) == 8 && offsetof(RtDlPtrArg, dtype) == 16 &&
               offsetof(RtDlPtrArg, flags) == 20 && sizeof(rt_dw_gpu_slab_t) == 272 && offsetof(rt_dw_gpu_slab_t, bytes) == 8 &&
               offsetof(rt_dw_gpu_slab_t, sequence) == 16 && offsetof(rt_dw_gpu_slab_t, d_dense_bf16) == 24 &&
               offsetof(rt_dw_gpu_slab_t, d_weights) == 64 && offsetof(rt_dw_gpu_slab_t, offsets) == 72 &&
               offsetof(rt_dw_gpu_slab_t, args) == 120 && offsetof(rt_dw_gpu_slab_t, backend) == 264, "slab layout");
_Static_assert(offsetof(rt_dw_stream_t, output_layout) - offsetof(rt_dw_stream_t, input_layout) == 64 &&
               offsetof(rt_dw_stream_t, stage_layout) - offsetof(rt_dw_stream_t, input_layout) == 128 &&
               offsetof(rt_dw_stream_t, dense) - offsetof(rt_dw_stream_t, input_layout) == 192 &&
               offsetof(rt_dw_stream_t, sparse_rows) - offsetof(rt_dw_stream_t, input_layout) == 200 &&
               offsetof(rt_dw_stream_t, uhm_rows) - offsetof(rt_dw_stream_t, input_layout) == 208 &&
               offsetof(rt_dw_stream_t, uhm_cells) - offsetof(rt_dw_stream_t, input_layout) == 216 &&
               offsetof(rt_dw_stream_t, labels) - offsetof(rt_dw_stream_t, input_layout) == 224 &&
               offsetof(rt_dw_stream_t, offset_width) - offsetof(rt_dw_stream_t, input_layout) == 232 &&
               offsetof(rt_dw_stream_t, scratch) - offsetof(rt_dw_stream_t, input_layout) >= 240 &&
               offsetof(rt_dw_stream_t, host_done) - offsetof(rt_dw_stream_t, produced) == 8 &&
               offsetof(rt_dw_stream_t, published) - offsetof(rt_dw_stream_t, produced) == 16 &&
               offsetof(rt_dw_stream_t, acquired) - offsetof(rt_dw_stream_t, produced) == 24 &&
               offsetof(rt_dw_stream_t, input_status) - offsetof(rt_dw_stream_t, produced) == 32 &&
               offsetof(rt_dw_stream_t, final_status) - offsetof(rt_dw_stream_t, produced) == 36 &&
               offsetof(rt_dw_stream_t, started) - offsetof(rt_dw_stream_t, produced) == 40 &&
               offsetof(rt_dw_stream_t, stopping) - offsetof(rt_dw_stream_t, produced) == 43 &&
               offsetof(rt_dw_stream_t, input_ended) - offsetof(rt_dw_stream_t, produced) == 44 &&
               offsetof(rt_dw_stream_t, finished) - offsetof(rt_dw_stream_t, produced) == 45 &&
               offsetof(rt_dw_stream_t, cuda_faulted) - offsetof(rt_dw_stream_t, produced) == 46, "plan/queue layout");
_Static_assert(RT_DW_OK == 0 && RT_DW_AGAIN == 1 && RT_DW_EOF == 2 && RT_DW_INVALID == -1 && RT_DW_IO == -2 &&
               RT_DW_FORMAT == -3 && RT_DW_LIMIT == -4 && RT_DW_CUDA_ERROR == -6 && RT_DW_STOPPED == -9 &&
               OUT_FREE == 0 && OUT_FILL == 1 && OUT_LEASED == 3 && OUT_FAULTED == 4 && RT_DW_HEADER_BYTES == 120 &&
               RT_DW_COLUMNS == 7 && RT_DW_ARGS == 6 && RT_DW_HOST_SLOTS == 3 && RT_DW_SLAB_SLOTS == 2 &&
               RT_FFI_F32 == 0 && RT_FFI_I32 == 2 && RT_FFI_I64 == 4 && RT_FFI_BF16 == 8, "ALDW constants");

static void *dw_plan_ptr(rt_dw_stream_t *st) { return (uint8_t *)st + offsetof(rt_dw_stream_t, input_layout); }
static const void *dw_plan_cptr(const rt_dw_stream_t *st) { return (const uint8_t *)st + offsetof(rt_dw_stream_t, input_layout); }
static void *dw_queue_ptr(rt_dw_stream_t *st) { return (uint8_t *)st + offsetof(rt_dw_stream_t, produced); }

#include "rt_dw_stream_wire.h"

uint16_t rt_dw_dense_ref(float x, float mean, float inv_std) {
    uint32_t xb, mb, ib;
    memcpy(&xb, &x, 4); memcpy(&mb, &mean, 4); memcpy(&ib, &inv_std, 4);
    return (uint16_t)dw_fs_dense_bits(xb, mb, ib);
}

uint64_t rt_dw_hash_ref(uint64_t id, uint64_t seed, uint64_t rows) { return dw_fs_hash_ref(id, seed, rows); }

void rt_dw_uhm_ref(int64_t *out, size_t max_len, const int64_t *ids, size_t len) {
    (void)dw_fs_uhm_ref(out, max_len, ids, len);
}

static int dw_setup_host(rt_dw_stream_t *st, const DwAllocSizes *sz) {
    st->options = malloc(sz->options ? (size_t)sz->options : 1);
    st->indices = malloc((size_t)sz->indices);
    bool scratch_needed = st->source.read_batch != dw_read_batch || ((DwSource *)st->source.ctx)->kind != DW_MEM;
    if (scratch_needed) st->scratch = malloc(st->cfg.max_frame_bytes);
    if (!st->options || !st->indices || (scratch_needed && !st->scratch)) return RT_DW_NOMEM;
    (void)dw_fs_pack_options(st->options, &st->cfg);
    return RT_DW_OK;
}

#include "rt_dw_stream_cuda.h"

static void dw_notify(rt_dw_stream_t *st) { pthread_cond_broadcast(&st->change); }

/* Called under the mutex. Closing the writer wakes every poller even if
 * the source has not delivered any bytes or still owns its write end. */
static void dw_stop(rt_dw_stream_t *st) {
    st->stopping = true;
    if (st->cancel[1] >= 0) { close(st->cancel[1]); st->cancel[1] = -1; }
    dw_notify(st);
}

static void *dw_produce(void *arg) {
    rt_dw_stream_t *st = arg;
    rt_dw_source_t *src = &st->source;
    bool nonempty = false;
    int rc = RT_DW_STOPPED;
    pthread_mutex_lock(&st->mutex);
    for (;;) {
        uint32_t slot = 0;
        int step = dw_fs_produce_step(dw_queue_ptr(st), &slot);
        if (step == 2) { pthread_cond_wait(&st->change, &st->mutex); continue; }
        if (step != 0) { rc = step < 0 ? step : RT_DW_STOPPED; break; }
        DwHost *h = &st->host[slot];
        pthread_mutex_unlock(&st->mutex);
        const uint8_t *frame = NULL;
        size_t len = 0;
        rc = src->read_batch(src->ctx, st->scratch, st->cfg.max_frame_bytes, st->cancel[0], &frame, &len);
        if (rc == RT_DW_EOF && nonempty && st->cfg.repeat) {
            rc = dw_fs_norm_cb_rc(src->rewind(src->ctx), 1);
            nonempty = false;
            pthread_mutex_lock(&st->mutex);
            if (rc == RT_DW_OK) continue;
            break;
        }
        rc = rc == RT_DW_OK ? dw_fs_decode(dw_plan_cptr(st), &st->cfg, st->indices, h, frame, len)
                            : dw_fs_norm_cb_rc(rc, 0);
        pthread_mutex_lock(&st->mutex);
        if (dw_fs_produce_finish(dw_queue_ptr(st), rc, 1)) { dw_notify(st); pthread_mutex_unlock(&st->mutex); return NULL; }
        nonempty = true;
        dw_notify(st);
    }
    (void)dw_fs_produce_finish(dw_queue_ptr(st), rc, 0);
    dw_notify(st);
    pthread_mutex_unlock(&st->mutex);
    return NULL;
}

static void *dw_upload(void *arg) {
    rt_dw_stream_t *st = arg;
    bool gpu = st->cfg.backend == RT_DW_CUDA;
    int rc = (!gpu && fesetenv(FE_DFL_ENV)) ? RT_DW_INVALID : RT_DW_OK;
    bool bound = gpu && !st->cu.cuCtxPushCurrent(st->cu.ctx);
    if (gpu && !bound) rc = RT_DW_CUDA_ERROR;
    pthread_mutex_lock(&st->mutex);
    while (rc == RT_DW_OK) {
        uint64_t meta[3];
        int step = dw_fs_upload_step(dw_queue_ptr(st), st->output, sizeof(DwOutput), meta);
        if (step == 2) { pthread_cond_wait(&st->change, &st->mutex); continue; }
        if (step == 3) { rc = st->input_status; break; }
        if (step != 0) break;
        DwHost *h = &st->host[meta[0]];
        DwOutput *o = &st->output[meta[1]];
        pthread_mutex_unlock(&st->mutex);
        (void)dw_fs_bind_view(dw_plan_cptr(st), st->cfg.sparse_offset_dtype, h, &o->view, meta[2]);
        if (gpu) rc = dw_cuda_submit(st, h, o);
        else (void)dw_fs_cpu_transform(dw_plan_cptr(st), &st->cfg, st->options, h, &o->view);
        pthread_mutex_lock(&st->mutex);
        if (rc != RT_DW_OK) break;
        o->state = OUT_READY;
        ++st->published;
        /* The ready event was recorded before publication. Only this worker
         * waits for DMA, and only to return the pinned storage to the reader. */
        if (gpu) {
            pthread_mutex_unlock(&st->mutex);
            rc = st->cu.cuEventSynchronize(st->cu.input_done) ? RT_DW_CUDA_ERROR : RT_DW_OK;
            pthread_mutex_lock(&st->mutex);
        }
        ++st->host_done;
        dw_notify(st);
    }
    if (bound) {
        CUcontext ctx;
        if (st->cu.cuCtxPopCurrent(&ctx)) rc = RT_DW_CUDA_ERROR;
    }
    (void)dw_fs_upload_done(dw_queue_ptr(st), rc);
    dw_stop(st);
    pthread_mutex_unlock(&st->mutex);
    return NULL;
}

static int dw_cancel_pipe(int fds[2]) {
#ifdef __linux__
    return pipe2(fds, O_CLOEXEC);
#else
    if (pipe(fds)) return -1;
    if (fcntl(fds[0], F_SETFD, FD_CLOEXEC) == 0 && fcntl(fds[1], F_SETFD, FD_CLOEXEC) == 0) return 0;
    close(fds[0]); close(fds[1]);
    fds[0] = fds[1] = -1;
    return -1;
#endif
}

static void dw_free_stream(rt_dw_stream_t *st, bool copy_drained) {
    if (st->cu.lib) dw_cuda_free(st, st->cuda_faulted, copy_drained);
    else free(st->host_ring);
    free(st->cpu_slabs);
    free(st->indices);
    free(st->scratch);
    free(st->options);
    if (st->cancel[0] >= 0) close(st->cancel[0]);
    if (st->cancel[1] >= 0) close(st->cancel[1]);
    pthread_cond_destroy(&st->change);
    pthread_mutex_destroy(&st->mutex);
    free(st);
}

static void dw_free(rt_dw_stream_t *st) { dw_free_stream(st, false); }

int rt_dw_stream_create(rt_dw_stream_t **out, rt_dw_source_t source, const rt_dw_stream_config_t *config) {
    if (!out) return RT_DW_INVALID;
    *out = NULL;
    if (!config || !source.read_batch || (config->repeat && !source.rewind)) return RT_DW_INVALID;
    rt_dw_stream_t *st = calloc(1, sizeof(*st));
    if (!st) return RT_DW_NOMEM;
    st->cancel[0] = st->cancel[1] = -1;
    if (pthread_mutex_init(&st->mutex, NULL)) { free(st); return RT_DW_IO; }
    if (pthread_cond_init(&st->change, NULL)) { pthread_mutex_destroy(&st->mutex); free(st); return RT_DW_IO; }
    st->cfg = *config;
    st->source = source;
    DwAllocSizes sz;
    int rc = dw_fs_plan(dw_plan_ptr(st), config);
    if (rc == RT_DW_OK) (void)dw_fs_alloc_sizes(dw_plan_cptr(st), config, &sz);
    if (rc == RT_DW_OK && dw_cancel_pipe(st->cancel)) rc = RT_DW_IO;
    if (rc == RT_DW_OK) rc = dw_setup_host(st, &sz);
    if (rc == RT_DW_OK && config->backend != RT_DW_CPU) {
        rc = dw_cuda_open(&st->cu);
        if (rc == RT_DW_OK) {
            st->cfg.backend = RT_DW_CUDA;
            rc = dw_cuda_setup(st, &sz);
        } else if (rc == RT_DW_UNAVAILABLE && config->backend == RT_DW_AUTO) rc = RT_DW_OK;
    }
    if (rc == RT_DW_OK && st->cfg.backend != RT_DW_CUDA) {
        st->cfg.backend = RT_DW_CPU;
        st->host_ring = aligned_alloc(DW_ALIGN, (size_t)sz.host_ring);
        st->cpu_slabs = aligned_alloc(DW_ALIGN, (size_t)sz.slab_ring);
        if (!st->host_ring || !st->cpu_slabs) rc = RT_DW_NOMEM;
    }
    if (rc != RT_DW_OK) { dw_free(st); return rc; }
    (void)dw_fs_init_slots(dw_plan_cptr(st), st->host_ring, st->cu.slabs ? st->cu.slabs : (uintptr_t)st->cpu_slabs,
                           st->cfg.backend, st->host, st->output, sizeof(DwOutput));
    *out = st;
    return RT_DW_OK;
}

int rt_dw_stream_start(rt_dw_stream_t *st) {
    if (!st) return RT_DW_INVALID;
    pthread_mutex_lock(&st->mutex);
    bool invalid = st->started || st->stopping;
    pthread_mutex_unlock(&st->mutex);
    if (invalid) return RT_DW_INVALID;
    if (pthread_create(&st->producer, NULL, dw_produce, st)) return RT_DW_IO;
    st->have_producer = true;
    if (pthread_create(&st->uploader, NULL, dw_upload, st)) {
        pthread_mutex_lock(&st->mutex);
        dw_stop(st);
        pthread_mutex_unlock(&st->mutex);
        pthread_join(st->producer, NULL);
        st->have_producer = false;
        return RT_DW_IO;
    }
    st->have_uploader = st->started = true;
    return RT_DW_OK;
}

int rt_dw_stream_acquire_gpu_batch(rt_dw_stream_t *st, uint64_t stream, rt_dw_gpu_slab_t *out) {
    if (!st || !out || !st->started || (stream && st->cfg.backend != RT_DW_CUDA)) return RT_DW_INVALID;
    int lock = pthread_mutex_trylock(&st->mutex);
    if (lock) return lock == EBUSY ? RT_DW_AGAIN : RT_DW_IO;
    uint32_t slot = 0;
    int rc = dw_fs_acquire_step(dw_queue_ptr(st), &slot);
    if (rc == RT_DW_OK) {
        if (st->cu.lib && st->cu.cuStreamWaitEvent((CUstream)(uintptr_t)stream, st->output[slot].ready, 0))
            rc = RT_DW_CUDA_ERROR;
        else (void)dw_fs_acquire_commit(dw_queue_ptr(st), st->output, sizeof(DwOutput), slot, stream, out);
    }
    pthread_mutex_unlock(&st->mutex);
    return rc;
}

int rt_dw_stream_release_gpu_batch(rt_dw_stream_t *st, const rt_dw_gpu_slab_t *slab) {
    if (!st || !slab || !st->started) return RT_DW_INVALID;
    pthread_mutex_lock(&st->mutex);
    uint32_t slot = 0;
    int rc = RT_DW_INVALID;
    if (dw_fs_release_match(st->output, sizeof(DwOutput), slab, &slot)) {
        int faulted = (st->cu.lib && st->cu.cuEventRecord(st->output[slot].consumed, st->output[slot].compute)) ? 1 : 0;
        rc = dw_fs_release_commit(dw_queue_ptr(st), st->output, sizeof(DwOutput), slot, faulted);
        if (faulted) dw_stop(st);
        else dw_notify(st);
    }
    pthread_mutex_unlock(&st->mutex);
    return rc;
}

int rt_dw_stream_destroy(rt_dw_stream_t *st) {
    if (!st) return RT_DW_INVALID;
    pthread_mutex_lock(&st->mutex);
    bool faulted = st->cuda_faulted;
    bool ctx_ok = true;
    if (st->cu.lib) {
        CUcontext cur = NULL;
        if (st->cu.cuCtxGetCurrent(&cur) || cur != st->cu.ctx) {
            if (!faulted) { pthread_mutex_unlock(&st->mutex); return RT_DW_INVALID; }
            ctx_ok = false;
        }
    }
    if (dw_fs_any_leased(st->output, sizeof(DwOutput))) { pthread_mutex_unlock(&st->mutex); return RT_DW_BUSY; }
    dw_stop(st);
    pthread_mutex_unlock(&st->mutex);
    if (st->have_producer) pthread_join(st->producer, NULL);
    if (st->have_uploader) pthread_join(st->uploader, NULL);
    int rc = RT_DW_OK;
    bool copy_drained = false;
    if (st->cu.lib) {
        if (faulted) {
            rc = RT_DW_CUDA_ERROR;
            if (ctx_ok) copy_drained = !st->cu.copy || st->cu.cuStreamSynchronize(st->cu.copy) == CUDA_SUCCESS;
        } else {
            rc = dw_cuda_drain(st);
            if (rc != RT_DW_OK) {
                st->cuda_faulted = true;
                copy_drained = !st->cu.copy || st->cu.cuStreamSynchronize(st->cu.copy) == CUDA_SUCCESS;
            }
        }
    }
    if (st->source.close) st->source.close(st->source.ctx);
    dw_free_stream(st, copy_drained);
    return rc;
}
