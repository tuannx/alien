# AlienServe -- 100% Pure-Alien PTX + Pure-Alien Host Engine + Typed Alien-S Leaves (Wave C4 Phase 2 cutover)
# Zero .cu/.cuh, zero nvcc, zero CUDA SDK headers, zero libcudart/libcublasLt, zero C++ runtime: libalien_serve_cuda.{so,a}
# are built from ext/ml/serve/*.aln plus the shared ext/ml/hopper/h100_cu_driver.c CUDA Driver API shim (libcuda only).
# The default link names libcuda (-lcuda, a linkable driver library or stub must exist at link time); CUDA_LIBS= builds the
# shared library with the direct CUDA Driver symbols left unresolved, for a runtime-supplied driver or a mock (GPU-free CI).
SHELL      := /bin/bash
ALIEN      ?= ../../../build/alien
ALIEN_RUN  ?= ../../../build/alien-run
ALIEN_IR_VERIFY ?= ../../../build/alien-ir-verify
ALIEN_LIB  ?= ../../../lib
AS_LEAF_BUILDER := ../kernels/build_fs_leaf_obj.aln
AS_FSM_LEAF_SRC := as_fsm_leaves.aln
AS_PATH_FIND_SH = case "$$1" in */*) printf '%s' "$$1";; *) _o=$$IFS; IFS=:; for _d in $$PATH; do [ -z "$$_d" ] && _d=.; if [ -f "$$_d/$$1" ] && [ -x "$$_d/$$1" ]; then printf '%s' "$$_d/$$1"; break; fi; done; IFS=$$_o;; esac
ALIEN_DEP := $(if $(findstring /,$(ALIEN)),$(ALIEN),$(or $(shell sh -c '$(AS_PATH_FIND_SH)' _ '$(ALIEN)'),$(ALIEN)))
ALIEN_RUN_DEP := $(if $(findstring /,$(ALIEN_RUN)),$(ALIEN_RUN),$(or $(shell sh -c '$(AS_PATH_FIND_SH)' _ '$(ALIEN_RUN)'),$(ALIEN_RUN)))
VERIFIER_DEP := $(if $(findstring /,$(ALIEN_IR_VERIFY)),$(ALIEN_IR_VERIFY),$(or $(shell sh -c '$(AS_PATH_FIND_SH)' _ '$(ALIEN_IR_VERIFY)'),$(ALIEN_IR_VERIFY)))
ALIEN_ABS := $(if $(findstring /,$(ALIEN_DEP)),$(abspath $(ALIEN_DEP)),$(ALIEN_DEP))
ALIEN_RUN_ABS := $(if $(findstring /,$(ALIEN_RUN_DEP)),$(abspath $(ALIEN_RUN_DEP)),$(ALIEN_RUN_DEP))
VERIFIER_ABS := $(if $(findstring /,$(VERIFIER_DEP)),$(abspath $(VERIFIER_DEP)),$(VERIFIER_DEP))
AS_LEAF_TOOL_KEY := $(ALIEN_DEP)|$(VERIFIER_DEP)
CUDA_HOME  ?= /usr/local/cuda
ifeq ($(origin BUILD_DIR),undefined)
HOST_BUILD_DIR := ../../../build/ml-serve-host
else
HOST_BUILD_DIR := $(BUILD_DIR)
endif
BUILD_DIR  ?= build
CC         ?= cc
LD         ?= ld
OBJCOPY    ?= objcopy
AR         ?= ar
CUDA_LIBS  ?= -lcuda
CUDA_STUBS ?= $(CUDA_HOME)/lib64/stubs

.PHONY: all lib pure-lib server check-headers ptx-check ptx-setup test-pure test-host test-e2e test clean

AS_PTX_SRCS := as_ptx_common.aln as_ptx_setup.aln as_ptx_signals.aln as_ptx_norms.aln \
               as_ptx_gemv.aln as_ptx_awq.aln as_ptx_attn.aln as_ptx_sample_fsm.aln \
               as_ptx_tp.aln as_ptx_hopper.aln as_ptx_all.aln
AS_ENG_SRCS := as_cuda_ffi.aln as_quar.aln as_st.aln as_ckpt.aln as_fsm_json.aln as_fsm_nfa.aln as_fsm_dfa.aln as_fsm_host.aln \
               as_launch.aln as_launch_diag.aln as_engine_mem.aln as_engine_step.aln as_host_engine.aln
AS_LIB_DEPS := $(ALIEN_LIB)/sjson.aln $(ALIEN_LIB)/json_scan.aln \
               $(ALIEN_LIB)/ptx_emit_cabi.aln $(ALIEN_LIB)/ptx_emit_cabi_verify.aln \
               $(ALIEN_LIB)/ptx_emit_sm90a.aln $(ALIEN_LIB)/gpu_verify_sm90a.aln \
               $(ALIEN_LIB)/ml/gpu_ir.aln $(ALIEN_LIB)/ml/math_pure.aln \
               $(ALIEN_LIB)/ml/ptx_verify_o2.aln $(ALIEN_LIB)/ml/ptx_verify_isa.aln \
               $(ALIEN_LIB)/ml/ptx_parse.aln
PURE_OBJS   := $(BUILD_DIR)/as_host_engine.o $(BUILD_DIR)/as_plan_leaves.o \
               $(BUILD_DIR)/as_fsm_leaves.o $(BUILD_DIR)/as_cu_drv.o

# Default goal: the C11 header check plus the production libraries (libalien_serve_cuda.so + libalien_serve_cuda.a).
all: check-headers lib

lib: $(BUILD_DIR)/libalien_serve_cuda.so $(BUILD_DIR)/libalien_serve_cuda.a

# Compatibility alias from the Phase 1 dual-engine era (the pure libraries now ARE libalien_serve_cuda).
pure-lib: lib

# The single-binary OpenAI-compatible server (alien_serve.aln + the static libalien_serve_cuda.a, libcuda only).
server: $(BUILD_DIR)/alien-serve-stripped

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

check-headers: alien_serve_cuda.h
	@printf '#include "alien_serve_cuda.h"\nint main(void){return 0;}\n' \
	  | $(CC) -std=c11 -Wall -Wextra -Werror -pedantic -I. -fsyntax-only -x c -
	@echo "[PASS] C11 -Wall -Wextra -Werror -pedantic header check (alien_serve_cuda.h)"

# Statically verifies all 76 Pure-Alien PTX kernels (sm_80 + sm_90a + Hopper WGMMA/TMA)
# and runs the ptxas -O3 --verbose zero-spill/zero-warning gate when ptxas is present.
ptx-check: $(ALIEN_RUN_DEP) $(AS_PTX_SRCS) $(AS_LIB_DEPS) emit_serve_ptx.aln
	$(ALIEN_RUN) --lib-dir $(ALIEN_LIB) emit_serve_ptx.aln --verify-all

# Statically checked setup and signaling PTX.
ptx-setup: $(ALIEN_RUN_DEP) $(AS_LIB_DEPS) | $(BUILD_DIR)
	$(ALIEN_RUN) --lib-dir $(ALIEN_LIB) emit_serve_ptx.aln sm_80 $(BUILD_DIR)/serve_setup_sm_80.ptx
	$(ALIEN_RUN) --lib-dir $(ALIEN_LIB) emit_serve_ptx.aln sm_90a $(BUILD_DIR)/serve_setup_sm_90a.ptx

$(BUILD_DIR)/as_plan_leaves.o: as_plan_leaves.aln $(AS_LEAF_BUILDER) $(ALIEN_DEP) $(ALIEN_RUN_DEP) $(VERIFIER_DEP) | $(BUILD_DIR)
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked output refused: $@" >&2; exit 1; fi
	$(ALIEN_RUN) --lib-dir $(ALIEN_LIB) $(AS_LEAF_BUILDER) \
	  --src as_plan_leaves.aln --quoted-def xa-as-plan-leaves-src \
	  --visibility hidden --out $@ --alien $(ALIEN_DEP) --verifier $(VERIFIER_DEP)

$(BUILD_DIR)/as_host_engine.o: $(AS_ENG_SRCS) $(AS_PTX_SRCS) $(AS_LIB_DEPS) $(ALIEN_DEP) | $(BUILD_DIR)
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked output refused: $@" >&2; exit 1; fi; \
	tmp=$$(mktemp "$(BUILD_DIR)/.as_host_engine.o.XXXXXX"); \
	if $(ALIEN) --lib -O2 --strict-c-abi --lib-prefix as_pure_ --lib-dir . --lib-dir $(ALIEN_LIB) \
	  --out-obj "$$tmp" --file as_host_engine.aln; then mv -f "$$tmp" "$@"; else rm -f "$$tmp"; exit 1; fi

$(BUILD_DIR)/as_cu_drv.o: ../hopper/h100_cu_driver.c | $(BUILD_DIR)
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked output refused: $@" >&2; exit 1; fi; \
	tmp=$$(mktemp "$(BUILD_DIR)/.as_cu_drv.o.XXXXXX"); \
	if $(CC) -std=c11 -O2 -pthread -fPIC -fvisibility=hidden -Wall -Wextra -Werror \
	  -DALIEN_H100_DRV_ONLY -c ../hopper/h100_cu_driver.c -o "$$tmp"; then mv -f "$$tmp" "$@"; else rm -f "$$tmp"; exit 1; fi

.PHONY: force-as-leaf-tools
force-as-leaf-tools:

$(BUILD_DIR)/.as_fsm_leaves.tools: force-as-leaf-tools | $(BUILD_DIR)
	@set -eu; \
	if [ -L "$@" ]; then echo "ERROR: symlinked tool stamp refused: $@" >&2; exit 1; fi; \
	cur=$$(cat "$@" 2>/dev/null || true); \
	if [ "$$cur" != "$(AS_LEAF_TOOL_KEY)" ]; then \
		tmp=$$(mktemp "$(BUILD_DIR)/.as_fsm_leaves.tools.XXXXXX"); \
		printf '%s' "$(AS_LEAF_TOOL_KEY)" > "$$tmp" && mv -f "$$tmp" "$@"; \
	fi

$(BUILD_DIR)/as_fsm_leaves.o: $(AS_FSM_LEAF_SRC) $(AS_LEAF_BUILDER) $(ALIEN_DEP) $(ALIEN_RUN_DEP) $(VERIFIER_DEP) $(BUILD_DIR)/.as_fsm_leaves.tools | $(BUILD_DIR)
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked leaf object refused: $@" >&2; exit 1; fi
	$(ALIEN_RUN) --lib-dir $(ALIEN_LIB) $(AS_LEAF_BUILDER) \
	  --src $(AS_FSM_LEAF_SRC) --quoted-def xa-as-fsm-leaves-src \
	  --visibility hidden --out $@ --alien $(ALIEN_DEP) --verifier $(VERIFIER_DEP)

# The linker version script is generated by Pure-Alien from the export-c forms of as_host_engine.aln (no checked-in map).
$(BUILD_DIR)/as_exports.map: emit_serve_ptx.aln as_host_engine.aln $(ALIEN_RUN_DEP) | $(BUILD_DIR)
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked output refused: $@" >&2; exit 1; fi
	$(ALIEN_RUN) --lib-dir $(ALIEN_LIB) emit_serve_ptx.aln --emit-exports-map $@ as_host_engine.aln

# The link inputs that are not files: a build with CUDA_LIBS= (host-only gate DSO, no libcuda) and the default -lcuda build
# write the SAME libalien_serve_cuda.so, so the output also depends on this stamp, rewritten ONLY when the link key
# (compiler, driver search paths, CUDA_LIBS) changes: switching CUDA_LIBS always relinks, an unchanged key never does.
export AS_PURE_LINK_KEY := $(CC)|$(CUDA_HOME)|$(CUDA_STUBS)|$(CUDA_LIBS)

.PHONY: force-pure-link-stamp
force-pure-link-stamp:

$(BUILD_DIR)/.pure_cuda_libs.stamp: force-pure-link-stamp | $(BUILD_DIR)
	@set -eu; \
	if [ -L "$@" ]; then echo "ERROR: symlinked link stamp refused: $@" >&2; exit 1; fi; \
	cur=$$(cat "$@" 2>/dev/null || true); \
	if [ "$$cur" != "$$AS_PURE_LINK_KEY" ]; then \
		tmp=$$(mktemp "$(BUILD_DIR)/.pure_cuda_libs.stamp.XXXXXX"); \
		printf '%s' "$$AS_PURE_LINK_KEY" > "$$tmp" && mv -f "$$tmp" "$@"; \
	fi

$(BUILD_DIR)/libalien_serve_cuda.so: $(PURE_OBJS) $(BUILD_DIR)/as_exports.map $(BUILD_DIR)/.pure_cuda_libs.stamp
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked output refused: $@" >&2; exit 1; fi; \
	tmp=$$(mktemp "$(BUILD_DIR)/.libalien_serve_cuda.so.XXXXXX"); \
	if $(CC) -shared -Wl,-z,nodelete -Wl,-soname,libalien_serve_cuda.so \
	  -Wl,--version-script=$(BUILD_DIR)/as_exports.map $(PURE_OBJS) \
	  -L$(CUDA_HOME)/lib64 -L$(CUDA_STUBS) $(CUDA_LIBS) -lpthread -ldl -lm -o "$$tmp"; then mv -f "$$tmp" "$@"; else rm -f "$$tmp"; exit 1; fi

# Static archive: ONE relocatable object (ld -r of the 4 objects) in which only the 48 exported as_* symbols of the
# generated version script stay global (objcopy --keep-global-symbols), so the Alien runtime, the Typed Alien-S leaves and
# the driver shim never collide with the symbols of the program that links it (for example the ACR server).
$(BUILD_DIR)/libalien_serve_cuda.a: $(PURE_OBJS) $(BUILD_DIR)/as_exports.map
	@set -eu; if [ -L "$@" ]; then echo "ERROR: symlinked output refused: $@" >&2; exit 1; fi; \
	td=$$(mktemp -d "$(BUILD_DIR)/.libalien_serve_cuda.a.XXXXXX"); trap 'rm -rf "$$td"' EXIT; \
	sed -n 's/^[[:space:]]*\(as_[a-z0-9_]*\);/\1/p' $(BUILD_DIR)/as_exports.map > "$$td/keep.syms"; \
	test "$$(wc -l < "$$td/keep.syms")" -eq 48; \
	$(LD) -r $(PURE_OBJS) -o "$$td/alien_serve_all.o"; \
	$(OBJCOPY) --keep-global-symbols="$$td/keep.syms" "$$td/alien_serve_all.o" "$$td/alien_serve_cuda.o"; \
	$(AR) rcs "$$td/lib.a" "$$td/alien_serve_cuda.o"; mv -f "$$td/lib.a" "$@"

$(BUILD_DIR)/alien_serve.o: alien_serve.aln $(ALIEN_DEP) | $(BUILD_DIR)
	$(ALIEN) --acr --lib-dir $(ALIEN_LIB) --file alien_serve.aln -O2 --out-obj $@

$(BUILD_DIR)/alien-serve: $(BUILD_DIR)/alien_serve.o $(BUILD_DIR)/libalien_serve_cuda.a $(BUILD_DIR)/.pure_cuda_libs.stamp
	$(CC) -O2 $(BUILD_DIR)/alien_serve.o $(BUILD_DIR)/libalien_serve_cuda.a \
	  -L$(CUDA_HOME)/lib64 -L$(CUDA_STUBS) $(CUDA_LIBS) -lpthread -ldl -lm -o $@

$(BUILD_DIR)/alien-serve-stripped: $(BUILD_DIR)/alien-serve
	strip -o $@ $<

# M40: the complete GPU-free Pure-Alien PTX + C11 ABI + strict mock-libcuda suite.
test-pure: ptx-check
	cd ../../.. && "$(ALIEN_RUN_ABS)" --lib-dir lib tests/ml/llm/m40_serve_cuda_pure_aln_test.aln

# Public-ABI host suite linked against the host-only libalien_serve_cuda.so (CUDA_LIBS=) and the strict mock libcuda.so.1,
# run natively and under Valgrind Memcheck (0 errors, 0 definite / indirect leaks). The DSO is built in HOST_BUILD_DIR so a
# default -lcuda build in BUILD_DIR is never relinked behind the caller's back.
test-host:
	@set -eu; $(MAKE) --no-print-directory BUILD_DIR="$(HOST_BUILD_DIR)" CUDA_LIBS= "$(HOST_BUILD_DIR)/libalien_serve_cuda.so"
	@set -eu; so="$(abspath $(HOST_BUILD_DIR))/libalien_serve_cuda.so"; cd ../../.. && \
	  CC="$(CC)" ALIEN="$(ALIEN_ABS)" "$(ALIEN_RUN_ABS)" --lib-dir lib tests/ml/llm/alien_serve_host_test.aln "$$so"

# HTTP / SSE end-to-end suite: the real alien_serve.aln server linked against libalien_serve_cuda.a + the strict mock libcuda.
test-e2e:
	cd ../../.. && "$(ALIEN_ABS)" --acr -O2 --lib-dir lib --file tests/ml/llm/alien_serve_e2e_test.aln --run main

test: test-host test-e2e

clean:
	rm -rf $(BUILD_DIR)
