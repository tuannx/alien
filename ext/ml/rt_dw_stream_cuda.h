#ifndef ALIEN_ML_RT_DW_STREAM_CUDA_H
#define ALIEN_ML_RT_DW_STREAM_CUDA_H

/* CUDA driver adapter for rt_dw_stream.c. The copy stream serializes use of
 * the reusable device input staging region independently of slab leases. */
static int dw_cuda_open(DwCuda *cu) {
    cu->lib = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!cu->lib) return RT_DW_UNAVAILABLE;
#define DW_LOAD(field, symbol, args) do { \
        void *p = dlsym(cu->lib, #symbol); \
        _Static_assert(sizeof(cu->field) == sizeof(p), "CUDA function pointer size"); \
        if (!p) goto unavailable; \
        memcpy(&cu->field, &p, sizeof(p)); \
    } while (0);
    DW_CUDA_SYMBOLS(DW_LOAD)
#undef DW_LOAD
    CUdevice device;
    int major;
    const uint32_t one = 1;
    if (cu->cuInit(0) || cu->cuCtxGetCurrent(&cu->ctx) || !cu->ctx || cu->cuCtxGetDevice(&device) ||
        cu->cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, device) ||
        !dw_fs_cuda_caps_ok(&one, (uintptr_t)cu->ctx, major)) goto unavailable;
    return RT_DW_OK;
unavailable:
    dlclose(cu->lib);
    memset(cu, 0, sizeof(*cu));
    return RT_DW_UNAVAILABLE;
}

static CUresult dw_cuda_module(DwCuda *cu) {
    CUresult rc = cu->cuModuleLoadDataEx(&cu->module, dw_stream_ptx, 0, NULL, NULL);
    if (!rc) rc = cu->cuModuleGetFunction(&cu->dense, cu->module, "dw_stream_dense_preproc_bf16");
    if (!rc) rc = cu->cuModuleGetFunction(&cu->hash, cu->module, "dw_stream_jagged_hash_mod");
    if (!rc) rc = cu->cuModuleGetFunction(&cu->uhm, cu->module, "dw_stream_uhm_trunc_pad");
    return rc;
}

static int dw_cuda_setup(rt_dw_stream_t *st, const DwAllocSizes *sz) {
    enum { CU_MEMHOSTALLOC_PORTABLE = 1, CU_MEMHOSTALLOC_WRITECOMBINED = 4,
           CU_STREAM_NON_BLOCKING = 1, CU_EVENT_DISABLE_TIMING = 2 };
    DwCuda *cu = &st->cu;
    if (dw_cuda_module(cu)) return RT_DW_CUDA_ERROR;
    if (cu->cuMemHostAlloc(&st->host_ring, (size_t)sz->host_ring,
                           CU_MEMHOSTALLOC_PORTABLE | CU_MEMHOSTALLOC_WRITECOMBINED) ||
        cu->cuMemAlloc(&cu->slabs, (size_t)sz->slab_ring) ||
        cu->cuMemAlloc(&cu->stage, (size_t)sz->stage) ||
        (sz->options && cu->cuMemAlloc(&cu->options, (size_t)sz->options))) return RT_DW_CUDA_ERROR;
    if ((cu->slabs % DW_ALIGN) ||
        (sz->options && cu->cuMemcpyHtoD(cu->options, st->options, (size_t)sz->options)) ||
        cu->cuStreamCreate(&cu->copy, CU_STREAM_NON_BLOCKING) ||
        cu->cuEventCreate(&cu->input_done, CU_EVENT_DISABLE_TIMING)) return RT_DW_CUDA_ERROR;
    for (unsigned i = 0; i < RT_DW_SLAB_SLOTS; ++i) {
        DwOutput *o = &st->output[i];
        if (cu->cuEventCreate(&o->ready, CU_EVENT_DISABLE_TIMING) ||
            cu->cuEventCreate(&o->consumed, CU_EVENT_DISABLE_TIMING)) return RT_DW_CUDA_ERROR;
    }
    return RT_DW_OK;
}

static void dw_cuda_free(rt_dw_stream_t *st, bool faulted, bool copy_drained) {
    DwCuda *cu = &st->cu;
    if (!faulted || copy_drained) {
        bool slabs_in_flight = false;
        for (unsigned i = 0; i < RT_DW_SLAB_SLOTS; ++i) {
            DwOutput *o = &st->output[i];
            if (faulted && (o->state == OUT_FAULTED ||
                            (o->released && o->consumed && cu->cuEventSynchronize && cu->cuEventSynchronize(o->consumed)))) {
                slabs_in_flight = true;
            } else {
                if (o->ready && cu->cuEventDestroy) cu->cuEventDestroy(o->ready);
                if (o->consumed && cu->cuEventDestroy) cu->cuEventDestroy(o->consumed);
            }
        }
        if (cu->input_done && cu->cuEventDestroy) cu->cuEventDestroy(cu->input_done);
        if (cu->copy && cu->cuStreamDestroy) cu->cuStreamDestroy(cu->copy);
        if (cu->options && cu->cuMemFree) cu->cuMemFree(cu->options);
        if (cu->stage && cu->cuMemFree) cu->cuMemFree(cu->stage);
        if (!slabs_in_flight && cu->slabs && cu->cuMemFree) cu->cuMemFree(cu->slabs);
        if (st->host_ring && cu->cuMemFreeHost) cu->cuMemFreeHost(st->host_ring);
        if (cu->module && cu->cuModuleUnload) cu->cuModuleUnload(cu->module);
    }
    dlclose(cu->lib);
}

static int dw_cuda_drain(rt_dw_stream_t *st) {
    DwCuda *cu = &st->cu;
    int rc = cu->cuStreamSynchronize(cu->copy) ? RT_DW_CUDA_ERROR : RT_DW_OK;
    for (unsigned i = 0; i < RT_DW_SLAB_SLOTS; ++i)
        if (st->output[i].released && cu->cuEventSynchronize(st->output[i].consumed)) rc = RT_DW_CUDA_ERROR;
    return rc;
}

static CUresult dw_cuda_launch256(DwCuda *cu, CUfunction fn, uint32_t blocks, void **args) {
    return blocks ? cu->cuLaunchKernel(fn, blocks, 1, 1, 256, 1, 1, 0, cu->copy, args, NULL) : CUDA_SUCCESS;
}

static int dw_cuda_submit(rt_dw_stream_t *st, const DwHost *h, DwOutput *o) {
    DwCuda *cu = &st->cu;
    if (o->released && cu->cuStreamWaitEvent(cu->copy, o->consumed, 0)) return RT_DW_CUDA_ERROR;
    DwCudaSubmitPlan p;
    (void)dw_fs_cuda_submit_plan(dw_plan_cptr(st), &st->cfg, cu->stage, cu->options, h, &o->view, &p);
    for (unsigned i = 0; i < RT_DW_COLUMNS; ++i)
        if (p.copy[2][i] &&
            cu->cuMemcpyHtoDAsync(p.copy[0][i], (const void *)(uintptr_t)p.copy[1][i], (size_t)p.copy[2][i], cu->copy))
            return RT_DW_CUDA_ERROR;
    CUdeviceptr fault = 0;
    void *d_args[] = {&p.a[0], &p.a[4], &p.a[1], &p.a[5], &p.a[2], &p.a[5], &p.a[3], &p.a[4], &fault};
    void *h_args[] = {&p.a[6], &p.a[11], &p.a[7], &p.a[12], &p.a[8], &p.a[13], &p.a[9], &p.a[11], &p.a[14], &p.a[10], &p.blk[3], &fault};
    void *u_args[] = {&p.a[15], &p.a[18], &p.a[16], &p.a[19], &p.a[17], &p.a[20], &p.a[21], &fault};
    if (cu->cuEventRecord(cu->input_done, cu->copy) || dw_cuda_launch256(cu, cu->dense, p.blk[0], d_args) ||
        dw_cuda_launch256(cu, cu->hash, p.blk[1], h_args) ||
        dw_cuda_launch256(cu, cu->uhm, p.blk[2], u_args) || cu->cuEventRecord(o->ready, cu->copy))
        return RT_DW_CUDA_ERROR;
    return RT_DW_OK;
}
#endif
