# Standalone host checks; no CUDA SDK or GPU needed.
.PHONY: test-jagged-bmm-attn test-bmm-ex test-pinned-async-lt test-sm90a-wgmma test-hopper-soc test-host

ALIEN ?= ../../build/alien
ALIEN_RUN ?= ../../build/alien-run
ALIEN_IR_VERIFY ?= ../../build/alien-ir-verify
W4_FLAGS := -DALIEN_ML_HAVE_W4A_LEAVES -DALIEN_ML_HAVE_W4B_LEAVES -DALIEN_ML_HAVE_W4C_LEAVES
W4_BUILD_SH = TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/build_fs_leaf_obj.aln --batch w4-batch1 --repo ../.. --out-dir "$$d" --archive "$$d/libml_w4.a" --alien "$(ALIEN)" --verifier "$(ALIEN_IR_VERIFY)" >/dev/null

# The freestanding W1C CPU leaf object (built by the top-level Makefile) that every directly compiled alien_ml_rt_lib.c needs.
CPU_LEAF_DEFS := -DALIEN_ML_HAVE_RT_OPS_LEAVES
CPU_LEAF_OBJS := build/rt_ops_plan_leaves.o

.PHONY: cpu-leaves
cpu-leaves:
	@$(MAKE) --no-print-directory -C ../.. ml-cpu-leaves

test-host: test-jagged-bmm-attn test-bmm-ex test-pinned-async-lt test-sm90a-wgmma test-hopper-soc

# Use a private build directory so sanitizer and ordinary builds never share objects.
test-bmm-ex: cpu-leaves
	@set -eu; \
	if ! command -v "$(firstword $(CC))" >/dev/null 2>&1; then \
		printf '[SKIP] BMM_EX: %s not found\n' '$(firstword $(CC))'; exit 0; \
	fi; \
	if [ "$$(uname -s)" != Linux ]; then printf '[SKIP] BMM_EX mock CUDA requires Linux\n'; exit 0; fi; \
	if [ ! -x "$(ALIEN)" ] || [ ! -x "$(ALIEN_RUN)" ]; then printf '[SKIP] BMM_EX: %s/%s not found (build alien first)\n' '$(ALIEN)' '$(ALIEN_RUN)'; exit 0; fi; \
	d=$$(cd -P -- "$$(mktemp -d)" && pwd -P); trap 'rm -rf -- "$$d"' EXIT; \
	TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/emit_ml_ptx.aln --out-dir "$$d"; \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --with-hsoc; \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --leaf mock_libcublas_fs; \
	w2f=$$(TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/build_fs_leaf_obj.aln --batch-w2 w2 --repo-root ../.. --out-dir "$$d" --alien "$(ALIEN)" --verifier "$(ALIEN_IR_VERIFY)"); \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --leaf mock_libcuda_fs; \
	$(W4_BUILD_SH); \
	flags='-std=c11 -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror'; \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags $(CPU_LEAF_DEFS) -DALIEN_ML_WITH_HOPPER_SOC -DALIEN_ML_HAVE_GENERATED_PTX $(W4_FLAGS) -I"$$d" -fPIC -shared -fvisibility=hidden $(LDFLAGS) \
		alien_ml_rt_lib.c rt_cuda_hopper_soc.c "$$d/rt_dlpack_leaves.o" "$$d/rt_dw_stream_leaves.o" "$$d/rt_hopper_soc_leaves.o" $$w2f $(CPU_LEAF_OBJS) "$$d/libml_w4.a" -Wl,--exclude-libs,libml_w4.a -o "$$d/libalien_ml_rt.so" -pthread -ldl -lm $(LDLIBS); \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags -fPIC -shared $(LDFLAGS) \
		mock_libcuda.c "$$d/mock_libcuda_fs.o" -o "$$d/mock_libcuda.so" -ldl -lm $(LDLIBS); \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags -fPIC -shared $(LDFLAGS) \
		mock_libcublas.c "$$d/mock_libcublas_fs.o" -o "$$d/libmock_cublas.so" -lm $(LDLIBS); \
	"$(ALIEN)" -O2 --lib-dir ../../lib --file ../../tests/ml/ffi/m15_bmm_ex_ffi_test.aln \
		--out-obj "$$d/test_rt_bmm_ex.o"; \
	$(CC) $(CFLAGS) $(LDFLAGS) "$$d/test_rt_bmm_ex.o" -L"$$d" -Wl,-rpath,"$$d" \
		-lalien_ml_rt -lmock_cublas -pthread -ldl -lm $(LDLIBS) -o "$$d/test_rt_bmm_ex"; \
	LD_LIBRARY_PATH="$$d$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
		"$$d/test_rt_bmm_ex" "$$d/mock_libcuda.so" "$$d/libmock_cublas.so" "$$d/cublas.log"

test-jagged-bmm-attn:
	@set -eu; \
	if [ ! -x "$(ALIEN)" ] || [ ! -x "$(ALIEN_RUN)" ]; then printf '[SKIP] jagged-bmm-attn: %s/%s not found (build alien first)\n' '$(ALIEN)' '$(ALIEN_RUN)'; exit 0; fi; \
	JBA_CC='$(subst ','\'',$(CC))' \
		JBA_CPPFLAGS='$(subst ','\'',$(CPPFLAGS))' \
		JBA_CFLAGS='$(subst ','\'',$(CFLAGS))' \
		JBA_LDFLAGS='$(subst ','\'',$(LDFLAGS))' \
		JBA_LDLIBS='$(subst ','\'',$(LDLIBS))' \
		ALIEN_BIN="$(ALIEN)" ALIEN_RUN_BIN="$(ALIEN_RUN)" \
		"$(ALIEN_RUN)" --lib-dir ../../lib ../../tests/ml/ffi/m17_jagged_bmm_attn_ffi_test.aln

test-pinned-async-lt: cpu-leaves
	@set -eu; \
	if ! command -v "$(firstword $(CC))" >/dev/null 2>&1; then \
		printf '[SKIP] pinned-async-lt: %s not found\n' '$(firstword $(CC))'; exit 0; \
	fi; \
	if [ "$$(uname -s)" != Linux ]; then printf '[SKIP] pinned-async-lt mock CUDA requires Linux\n'; exit 0; fi; \
	if [ ! -x "$(ALIEN)" ] || [ ! -x "$(ALIEN_RUN)" ]; then printf '[SKIP] pinned-async-lt: %s/%s not found (build alien first)\n' '$(ALIEN)' '$(ALIEN_RUN)'; exit 0; fi; \
	d=$$(cd -P -- "$$(mktemp -d)" && pwd -P); trap 'rm -rf -- "$$d"' EXIT; \
	TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/emit_ml_ptx.aln --out-dir "$$d"; \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --with-hsoc; \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --leaf mock_libcublas_fs; \
	w2f=$$(TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/build_fs_leaf_obj.aln --batch-w2 w2 --repo-root ../.. --out-dir "$$d" --alien "$(ALIEN)" --verifier "$(ALIEN_IR_VERIFY)"); \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --leaf mock_libcuda_fs; \
	$(W4_BUILD_SH); \
	flags='-std=c11 -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror'; \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags $(CPU_LEAF_DEFS) -DALIEN_ML_WITH_HOPPER_SOC -DALIEN_ML_HAVE_GENERATED_PTX $(W4_FLAGS) -I"$$d" -fPIC -shared -fvisibility=hidden $(LDFLAGS) \
		alien_ml_rt_lib.c rt_cuda_hopper_soc.c "$$d/rt_dlpack_leaves.o" "$$d/rt_dw_stream_leaves.o" "$$d/rt_hopper_soc_leaves.o" $$w2f $(CPU_LEAF_OBJS) "$$d/libml_w4.a" -Wl,--exclude-libs,libml_w4.a -o "$$d/libalien_ml_rt.so" -pthread -ldl -lm $(LDLIBS); \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags -DALIEN_ML_MOCK_WITH_HOST_ALLOC -fPIC -shared $(LDFLAGS) \
		mock_libcuda.c "$$d/mock_libcuda_fs.o" -o "$$d/libmock_cuda.so" -ldl -lm $(LDLIBS); \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags -fPIC -shared $(LDFLAGS) \
		mock_libcublas.c "$$d/mock_libcublas_fs.o" -o "$$d/mock_libcublas.so" -lm $(LDLIBS); \
	"$(ALIEN)" -O2 --lib-dir ../../lib --file ../../tests/ml/ffi/m15_pinned_async_lt_ffi_test.aln \
		--out-obj "$$d/test_rt_pinned_async_lt.o"; \
	$(CC) $(CFLAGS) $(LDFLAGS) "$$d/test_rt_pinned_async_lt.o" -L"$$d" -Wl,-rpath,"$$d" \
		-lalien_ml_rt -lmock_cuda -pthread -ldl -lm $(LDLIBS) -o "$$d/test_rt_pinned_async_lt"; \
	LD_LIBRARY_PATH="$$d$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
		"$$d/test_rt_pinned_async_lt" "$$d/libmock_cuda.so" "$$d/mock_libcublas.so" "$$d/cuda.log"

test-sm90a-wgmma: cpu-leaves
	@set -eu; \
	if ! command -v "$(firstword $(CC))" >/dev/null 2>&1; then \
		printf '[SKIP] sm90a-wgmma: %s not found\n' '$(firstword $(CC))'; exit 0; \
	fi; \
	if [ "$$(uname -s)" != Linux ]; then printf '[SKIP] sm90a-wgmma mock CUDA requires Linux\n'; exit 0; fi; \
	if [ ! -x "$(ALIEN)" ] || [ ! -x "$(ALIEN_RUN)" ]; then printf '[SKIP] sm90a-wgmma: %s/%s not found (build alien first)\n' '$(ALIEN)' '$(ALIEN_RUN)'; exit 0; fi; \
	d=$$(cd -P -- "$$(mktemp -d)" && pwd -P); trap 'rm -rf -- "$$d"' EXIT; \
	TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib hopper/emit_hopper_soc_ptx.aln --emit-c "$$d/rt_cuda_hopper_soc_ptx.c"; \
	TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/emit_ml_ptx.aln --out-dir "$$d"; \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --with-hsoc; \
	w2f=$$(TMPDIR="$$d" "$(ALIEN_RUN)" --lib-dir ../../lib kernels/build_fs_leaf_obj.aln --batch-w2 w2 --repo-root ../.. --out-dir "$$d" --alien "$(ALIEN)" --verifier "$(ALIEN_IR_VERIFY)"); \
	"$(ALIEN_RUN)" --lib-dir ../../lib build_rt_lib_leaves.aln --repo ../.. --alien "$(ALIEN)" --out-dir "$$d" --leaf mock_libcuda_fs; \
	$(W4_BUILD_SH); \
	flags='-std=c11 -ffp-contract=off -fno-fast-math -Wall -Wextra -Werror'; \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags $(CPU_LEAF_DEFS) -DALIEN_ML_WITH_HOPPER_SOC -DRT_HSOC_HAVE_GENERATED_PTX -DALIEN_ML_HAVE_GENERATED_PTX $(W4_FLAGS) -I"$$d" -fPIC -shared -fvisibility=hidden $(LDFLAGS) \
		alien_ml_rt_lib.c rt_cuda_hopper_soc.c "$$d/rt_dlpack_leaves.o" "$$d/rt_dw_stream_leaves.o" "$$d/rt_hopper_soc_leaves.o" $$w2f $(CPU_LEAF_OBJS) "$$d/libml_w4.a" -Wl,--exclude-libs,libml_w4.a -o "$$d/libalien_ml_rt.so" -pthread -ldl -lm $(LDLIBS); \
	$(CC) $(CPPFLAGS) $(CFLAGS) $$flags -fPIC -shared $(LDFLAGS) \
		mock_libcuda.c "$$d/mock_libcuda_fs.o" -o "$$d/mock_libcuda.so" -ldl -lm $(LDLIBS); \
	"$(ALIEN)" -O2 --lib-dir ../../lib --file ../../tests/ml/ffi/m17_sm90a_wgmma_cabi_test.aln \
		--out-obj "$$d/test_rt_sm90a_wgmma.o"; \
	$(CC) $(CFLAGS) $(LDFLAGS) "$$d/test_rt_sm90a_wgmma.o" \
		-L"$$d" -lalien_ml_rt -Wl,-rpath,"$$d" -o "$$d/test_rt_sm90a_wgmma" -pthread -ldl -lm $(LDLIBS); \
	WGMMA_TEST_TMPDIR="$$d" LD_LIBRARY_PATH="$$d$${LD_LIBRARY_PATH:+:$$LD_LIBRARY_PATH}" \
		"$$d/test_rt_sm90a_wgmma" "$$d/mock_libcuda.so"; \
	WGMMA_CC='$(subst ','\'',$(CC))' \
		WGMMA_CPPFLAGS='$(subst ','\'',$(CPPFLAGS))' \
		WGMMA_CFLAGS='$(subst ','\'',$(CFLAGS))' \
		WGMMA_LDFLAGS='$(subst ','\'',$(LDFLAGS))' \
		WGMMA_LDLIBS='$(subst ','\'',$(LDLIBS))' \
		WGMMA_DENSE_PROBE_DIR="$$d" \
		"$(ALIEN_RUN)" --lib-dir ../../lib ../../tests/ml/ffi/m17_sm90a_wgmma_ffi_test.aln

test-hopper-soc:
	@set -eu; \
	if [ ! -x "$(ALIEN)" ] || [ ! -x "$(ALIEN_RUN)" ]; then printf '[SKIP] hopper-soc: %s/%s not found (build alien first)\n' '$(ALIEN)' '$(ALIEN_RUN)'; exit 0; fi; \
	HSOC_CC='$(subst ','\'',$(CC))' \
		HSOC_CPPFLAGS='$(subst ','\'',$(CPPFLAGS))' \
		HSOC_CFLAGS='$(subst ','\'',$(CFLAGS))' \
		HSOC_LDFLAGS='$(subst ','\'',$(LDFLAGS))' \
		HSOC_LDLIBS='$(subst ','\'',$(LDLIBS))' \
		ALIEN_BIN="$(ALIEN)" ALIEN_RUN_BIN="$(ALIEN_RUN)" \
		"$(ALIEN_RUN)" --lib-dir ../../lib ../../tests/ml/ffi/m30_hopper_soc_ffi_test.aln
