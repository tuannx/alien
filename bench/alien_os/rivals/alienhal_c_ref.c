/* bench/alien_os/rivals/alienhal_c_ref.c -- Clean C11 -O3 comparison baseline for AlienOS HW-HAL
 * Section 10 benchmarks: Policy Roots (5, 14, 24), TimePage (AOSTP1) 120-byte seqlock read,
 * NVMe 4 KiB QD1 per-command CPU path (mutable struct baseline), 64 KiB version-17 FDT
 * single-pass structural validator/scanner, and server ACPI semantic table validator.
 *
 * Compile: cc -O3 -std=c11 -Wall -Wextra -Werror bench/alien_os/rivals/alienhal_c_ref.c -o /tmp/alienhal_c_ref
 * Usage:
 *   alienhal_c_ref --dtb <path> --acpi-dir <dir> --timepage <path> [--parity]
 */
#define _POSIX_C_SOURCE 200809L
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define ACC_MAX_ID 4503599627370495LL
#define MAX_I64_60 1152921504606846975ULL
#define MAX_PHYS_52 ((1ULL << 52) - 1ULL)
#define FDT_MAGIC 0xD00DFEEDU
#define FDT_BEGIN_NODE 1U
#define FDT_END_NODE 2U
#define FDT_PROP 3U
#define FDT_NOP 4U
#define FDT_END 9U
#define FDT_MAX_DEPTH 32
#define FDT_MAX_PROPS 4096

#if defined(__GNUC__) && !defined(__clang__)
#define NOIPA __attribute__((noinline, noipa))
#else
#define NOIPA __attribute__((noinline))
#endif

static volatile uint64_t g_sink = 0;

/* Clang- and GCC-safe anti-DCE / anti-constant-folding barriers. */
static inline int64_t keep_i64(int64_t v) {
  __asm__ volatile("" : "+r"(v) : : "memory");
  return v;
}

static inline uint64_t keep_u64(uint64_t v) {
  __asm__ volatile("" : "+r"(v) : : "memory");
  return v;
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return (x > y) - (x < y);
}

static uint16_t rd_u16_le(const uint8_t *p) {
  return (uint16_t)p[0] | ((uint16_t)p[1] << 8);
}

static uint32_t rd_u32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

static uint64_t rd_u64_le(const uint8_t *p) {
  return (uint64_t)rd_u32_le(p) | ((uint64_t)rd_u32_le(p + 4) << 32);
}

static uint32_t rd_u32_be(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
}

static uint64_t rd_u64_be(const uint8_t *p) {
  return ((uint64_t)rd_u32_be(p) << 32) | (uint64_t)rd_u32_be(p + 4);
}

static void wr_u32_le(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFFU);
  p[1] = (uint8_t)((v >> 8) & 0xFFU);
  p[2] = (uint8_t)((v >> 16) & 0xFFU);
  p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static void wr_u64_le(uint8_t *p, uint64_t v) {
  wr_u32_le(p, (uint32_t)(v & 0xFFFFFFFFULL));
  wr_u32_le(p + 4, (uint32_t)(v >> 32));
}

static inline uint32_t mix32(uint32_t h, uint64_t v) {
  return (uint32_t)(((uint64_t)(h ^ (uint32_t)(v & 0xFFFFFFFFULL)) * 16777619ULL) & 0xFFFFFFFFULL);
}

static inline uint32_t mix64(uint32_t h, uint64_t v) {
  h = mix32(h, v & 0xFFFFFFFFULL);
  return mix32(h, v >> 32);
}

static inline uint32_t mix_gas(uint32_t h, uint8_t sp, uint8_t bw, uint8_t bo, uint8_t as,
                               uint64_t addr) {
  h = mix32(h, sp);
  h = mix32(h, bw);
  h = mix32(h, bo);
  h = mix32(h, as);
  return mix64(h, addr);
}

/* -------------------------------------------------------------------------
 * 1. Policy Roots (exact scalar mirrors of lib/os/dev_access.aln)
 * ------------------------------------------------------------------------- */

static inline bool in_p(int64_t x, int64_t lo, int64_t hi) { return x >= lo && x <= hi; }
static inline bool bit_p(int64_t x) { return x == 0 || x == 1; }
static inline bool id_p(int64_t x) { return x >= 1 && x <= ACC_MAX_ID; }
static inline bool nat_p(int64_t x) { return x >= 0 && x <= ACC_MAX_ID; }
static inline bool page_p(int64_t x) { return (x & 4095LL) == 0; }

static inline bool os_dev_lifecycle_ok(
    int64_t cap_active, int64_t anc_alive, int64_t cap_boot, int64_t live_boot,
    int64_t cap_owner, int64_t caller_dom, int64_t cap_gen, int64_t caller_gen,
    int64_t cap_dev_ep, int64_t live_dev_ep, int64_t cap_slot_ep, int64_t live_slot_ep,
    int64_t now_ms, int64_t lease_exp, int64_t dev_quarantined) {
  return cap_active == 1 && anc_alive == 1 &&
         id_p(cap_boot) && cap_boot == live_boot &&
         id_p(cap_owner) && cap_owner == caller_dom &&
         id_p(cap_gen) && cap_gen == caller_gen &&
         id_p(cap_dev_ep) && cap_dev_ep == live_dev_ep &&
         id_p(cap_slot_ep) && cap_slot_ep == live_slot_ep &&
         nat_p(now_ms) && nat_p(lease_exp) &&
         (lease_exp == 0 || (now_ms >= 1 && now_ms <= lease_exp)) &&
         dev_quarantined == 0;
}

/* Exact mirror of lib/os/dev_access.aln dma-frame-ok:
 *   frame_holder == caller_dom && in_p(owner_hwm, 0, 4) && in_p(owner_sinks, 0, 63) &&
 *   bit_p(owner_frozen) && ((frame_kind == 0 && frame_owner == caller_dom &&
 *   owner_hwm <= 1 && owner_sinks == 63 && owner_frozen == 0) ||
 *   (frame_kind == 2 && frame_owner == 1))
 */
static inline bool dma_frame_ok(
    int64_t caller_dom, int64_t frame_kind, int64_t frame_owner, int64_t frame_holder,
    int64_t owner_hwm, int64_t owner_sinks, int64_t owner_frozen) {
  return frame_holder == caller_dom && in_p(owner_hwm, 0, 4) &&
         in_p(owner_sinks, 0, 63) && bit_p(owner_frozen) &&
         ((frame_kind == 0 && frame_owner == caller_dom &&
           owner_hwm <= 1 && owner_sinks == 63 && owner_frozen == 0) ||
          (frame_kind == 2 && frame_owner == 1));
}

/* Root 5: os-dev-dma-map-allowed-core */
NOIPA
static int root5_dma_map_ok(
    int64_t cap_active, int64_t anc_alive, int64_t cap_boot, int64_t live_boot,
    int64_t cap_owner, int64_t caller_dom, int64_t cap_gen, int64_t caller_gen,
    int64_t cap_dev_ep, int64_t live_dev_ep, int64_t cap_slot_ep, int64_t live_slot_ep,
    int64_t now_ms, int64_t lease_exp, int64_t dev_quarantined,
    int64_t cap_kind, int64_t cap_ops, int64_t cap_flags,
    int64_t iova_lo, int64_t iova_hi, int64_t iova, int64_t len, int64_t perm,
    int64_t frame_kind, int64_t frame_owner, int64_t frame_holder,
    int64_t owner_hwm, int64_t owner_sinks, int64_t owner_frozen, int64_t iommu_ok) {
  return os_dev_lifecycle_ok(cap_active, anc_alive, cap_boot, live_boot, cap_owner, caller_dom,
                             cap_gen, caller_gen, cap_dev_ep, live_dev_ep, cap_slot_ep,
                             live_slot_ep, now_ms, lease_exp, dev_quarantined) &&
         lease_exp == 0 && cap_kind == 3 && in_p(cap_ops, 0, 63) && (cap_ops & 4) == 4 &&
         in_p(cap_flags, 0, 31) && in_p(perm, 1, 3) && (cap_ops & perm) == perm &&
         nat_p(iova_lo) && nat_p(iova_hi) && iova_lo < iova_hi && page_p(iova_lo) &&
         page_p(iova_hi) && nat_p(iova) && page_p(iova) && in_p(len, 4096, ACC_MAX_ID) &&
         page_p(len) && iova >= iova_lo && len <= (iova_hi - iova) &&
         dma_frame_ok(caller_dom, frame_kind, frame_owner, frame_holder, owner_hwm, owner_sinks,
                      owner_frozen) &&
         bit_p(iommu_ok) && ((cap_flags & 4) == 0 || iommu_ok == 1);
}

/* Root 7: os-dev-blk-range-ok (inlined helper used by nvme_4k_qd1_step, symmetric with S2) */
static inline bool root7_blk_range_inline(int64_t cap_lo, int64_t cap_hi, int64_t lba,
                                          int64_t count, int64_t ns_lbas) {
  return nat_p(cap_lo) && nat_p(cap_hi) && nat_p(ns_lbas) && nat_p(lba) &&
         cap_lo < cap_hi && cap_hi <= ns_lbas && in_p(count, 1, 65536) &&
         lba >= cap_lo && lba <= cap_hi && count <= (cap_hi - lba);
}

/* Root 14: os-time-cert-ok */
NOIPA
static int root14_time_cert_ok(int64_t q, int64_t now_lo, int64_t now_hi, int64_t not_before,
                               int64_t not_after, int64_t min_q) {
  return in_p(min_q, 2, 3) && in_p(q, 0, 3) && q >= min_q &&
         nat_p(now_lo) && nat_p(now_hi) && now_lo <= now_hi &&
         nat_p(not_before) && nat_p(not_after) && not_before <= not_after &&
         not_before <= now_lo && now_hi <= not_after;
}

/* Root 24: os-ej-blank-cert */
NOIPA
static int root24_ej_blank_cert(int64_t reads_erased, int64_t ecc_clean, int64_t blk_state,
                                int64_t unit_idx, int64_t cert_from, int64_t units_per_blk) {
  return reads_erased == 1 && ecc_clean == 1 && in_p(blk_state, 0, 1) &&
         in_p(units_per_blk, 1, 32768) && in_p(cert_from, 0, units_per_blk) &&
         unit_idx >= cert_from && unit_idx < units_per_blk &&
         (blk_state == 0 ? cert_from == 0 : cert_from >= 1);
}

/* -------------------------------------------------------------------------
 * 2. TimePage (AOSTP1) 120-byte seqlock reader
 * ------------------------------------------------------------------------- */

typedef struct __attribute__((aligned(64))) {
  uint32_t magic;
  uint32_t version;
  _Atomic uint64_t seq;
  uint64_t boot_id;
  uint64_t base_mono_us;
  uint64_t counter_base;
  uint64_t mult;
  uint32_t shift;
  uint32_t flags;
  uint64_t utc_lo_ms;
  uint64_t utc_hi_ms;
  uint64_t floor_ms;
  uint32_t drift_ppm;
  uint32_t quality;
  uint64_t epoch;
  uint64_t valid_until_mono_us;
  uint32_t coarse_quantum_us;
  uint32_t reserved;
  uint64_t coarse_now_us;
} TimePageWire;

_Static_assert(sizeof(TimePageWire) == 128, "aligned struct padding");

static inline int64_t time_page_seqlock_read(const TimePageWire *tp, uint64_t now_us) {
  uint64_t s1 = atomic_load_explicit(&tp->seq, memory_order_acquire);
  if ((s1 & 1ULL) != 0ULL) return -1;
  uint32_t magic = tp->magic;
  uint32_t version = tp->version;
  uint64_t utc_lo = tp->utc_lo_ms;
  uint64_t utc_hi = tp->utc_hi_ms;
  uint64_t floor_ms = tp->floor_ms;
  uint64_t valid_until = tp->valid_until_mono_us;
  atomic_thread_fence(memory_order_acquire);
  uint64_t s2 = atomic_load_explicit(&tp->seq, memory_order_acquire);
  if (s1 != s2) return -1;
  if (magic != 0x54534F41U || version != 2U) return -1;
  if (now_us > valid_until || utc_lo > utc_hi || floor_ms == 0ULL) return -1;
  return (int64_t)utc_lo;
}

/* -------------------------------------------------------------------------
 * 3. NVMe 4 KiB QD1 per-command CPU path (mutable struct baseline)
 * ------------------------------------------------------------------------- */

typedef struct {
  int64_t ns_lbas;
  int64_t lba_size;
  int64_t part_off_lbas;
  int64_t part_lbas;
  int64_t max_xfer_lbas;
} NvmeQualC;

typedef struct {
  int64_t q_inst;
  int64_t qid;
  int64_t cid;
  int64_t op;
  int64_t seq;
  int64_t submit_pos;
  int64_t status;
  bool ok;
} NvmeCqeMatchC;

typedef struct {
  int64_t qid;
  int64_t q_inst;
  int64_t depth;
  int64_t sq_tail;
  int64_t sq_head;
  int64_t tail_pos;
  int64_t head_pos;
  int64_t cq_head;
  int64_t cq_phase;
  int64_t next_cid;
  int64_t inflight_count;
  uint8_t cid_active[65];
  int64_t cid_op[65];
  int64_t cid_seq[65];
  int64_t cid_submit_pos[65];
} NvmeQueueC;

static void nvme_q_init_c(NvmeQueueC *q, int64_t qid, int64_t depth) {
  memset(q, 0, sizeof(*q));
  q->qid = qid;
  q->q_inst = 1;
  q->depth = depth < 2 ? 2 : (depth > 64 ? 64 : depth);
  q->cq_phase = 1;
  q->next_cid = 1;
}

NOIPA
static int64_t nvme_4k_qd1_step(const NvmeQualC *qual, NvmeQueueC *q, uint64_t iova,
                                uint64_t slba, uint8_t sqe[64], uint8_t cqe[16]) {
  const uint64_t dma_lo = 65536ULL, dma_hi = 4194304ULL;
  const uint64_t byte_len = 4096ULL;
  const int64_t count = 8;
  const uint32_t opcode = 1U; /* NVME_IO_WRITE */
  const uint32_t nsid = 1U;

  /* 1. PRP1 / PRP2 build & validation (4-byte-aligned 1-PRP or 2-PRP, identical to S2) */
  if ((iova & 3ULL) != 0ULL || iova == 0ULL) return -1;
  if (iova < dma_lo || iova >= dma_hi || byte_len > dma_hi - iova) return -1;
  uint64_t prp1 = iova;
  uint64_t off_in_pg = iova & 4095ULL;
  uint64_t prp2 = (off_in_pg == 0ULL) ? 0ULL : ((iova - off_in_pg) + 4096ULL);
  if (prp2 != 0ULL && (prp2 < dma_lo || prp2 + 4096ULL > dma_hi)) return -1;
  if (qual->lba_size != 512) return -1;

  /* 2. Root 7 block-range confinement & MDTS check (inlined, symmetric with S2) */
  if (!nat_p(qual->part_off_lbas) || !nat_p(qual->part_lbas) ||
      qual->part_off_lbas > ACC_MAX_ID - qual->part_lbas) return -1;
  int64_t cap_lo = qual->part_off_lbas;
  int64_t cap_hi = cap_lo + qual->part_lbas;
  if (!root7_blk_range_inline(cap_lo, cap_hi, (int64_t)slba, count, qual->ns_lbas)) return -1;
  if (qual->max_xfer_lbas <= 0 || count > qual->max_xfer_lbas) return -1;

  /* 3. Allocate CID & submit */
  if (q->inflight_count >= q->depth - 1) return -1;
  int64_t cid = q->next_cid;
  if (cid <= 0 || cid > q->depth || q->cid_active[cid]) return -1;

  /* 4. Build 64-byte WRITE SQE with FUA (all 64 bytes written directly, symmetric with S2) */
  uint32_t dw0 = (opcode & 0xFFU) | ((uint32_t)cid << 16);
  uint32_t dw12 = (uint32_t)(count - 1) | 0x40000000U;
  wr_u32_le(sqe + 0, dw0);
  wr_u32_le(sqe + 4, nsid);
  wr_u64_le(sqe + 8, 0ULL);
  wr_u64_le(sqe + 16, 0ULL);
  wr_u64_le(sqe + 24, prp1);
  wr_u64_le(sqe + 32, prp2);
  wr_u64_le(sqe + 40, slba);
  wr_u32_le(sqe + 48, dw12);
  wr_u32_le(sqe + 52, 0U);
  wr_u64_le(sqe + 56, 0ULL);

  int64_t submit_pos = q->tail_pos;
  q->cid_active[cid] = 1;
  q->cid_op[cid] = (int64_t)opcode;
  q->cid_seq[cid] = 1;
  q->cid_submit_pos[cid] = submit_pos;
  int64_t next_sq_tail = q->sq_tail + 1;
  if (next_sq_tail >= q->depth) next_sq_tail = 0;
  q->sq_tail = next_sq_tail;
  q->tail_pos += 1;
  q->next_cid = (cid >= q->depth) ? 1 : (cid + 1);
  q->inflight_count += 1;

  /* 5. Build synthetic 16-byte CQE (all 16 bytes written directly, symmetric with S2), decode & mint proof */
  uint16_t new_sq_head = (uint16_t)q->sq_tail;
  uint16_t st_word = (uint16_t)(q->cq_phase & 1);
  wr_u64_le(cqe + 0, 0ULL);
  wr_u32_le(cqe + 8, (uint32_t)new_sq_head | ((uint32_t)(uint16_t)q->qid << 16));
  wr_u32_le(cqe + 12, (uint32_t)(uint16_t)cid | ((uint32_t)st_word << 16));

  uint16_t cqe_sq_head = rd_u16_le(cqe + 8);
  uint16_t cqe_sq_id = rd_u16_le(cqe + 10);
  uint16_t cqe_cid = rd_u16_le(cqe + 12);
  uint16_t cqe_st = rd_u16_le(cqe + 14);
  int64_t phase = (int64_t)(cqe_st & 1U);
  int64_t status = (int64_t)(cqe_st >> 1);
  if (phase != q->cq_phase || cqe_sq_id != q->qid || status != 0 || (int64_t)cqe_sq_head >= q->depth)
    return -1;
  int64_t d_new = (int64_t)cqe_sq_head - q->sq_head;
  int64_t dist_new = (d_new < 0) ? (d_new + q->depth) : d_new;
  int64_t d_tail = q->sq_tail - q->sq_head;
  int64_t dist_tail = (d_tail < 0) ? (d_tail + q->depth) : d_tail;
  if (dist_new > dist_tail) return -1;
  int64_t new_hpos = q->head_pos + dist_new;
  if (cqe_cid == 0 || cqe_cid > q->depth || !q->cid_active[cqe_cid]) return -1;
  if (new_hpos <= q->cid_submit_pos[cqe_cid]) return -1;

  NvmeCqeMatchC proof;
  proof.q_inst = q->q_inst;
  proof.qid = q->qid;
  proof.cid = cqe_cid;
  proof.op = q->cid_op[cqe_cid];
  proof.seq = q->cid_seq[cqe_cid];
  proof.submit_pos = q->cid_submit_pos[cqe_cid];
  proof.status = status;
  proof.ok = (status == 0);
  if (!proof.ok || proof.q_inst != q->q_inst) return -1;

  q->cid_active[cqe_cid] = 0;
  q->inflight_count -= 1;
  q->sq_head = cqe_sq_head;
  q->head_pos = new_hpos;
  q->cq_head += 1;
  if (q->cq_head >= q->depth) {
    q->cq_head = 0;
    q->cq_phase ^= 1;
  }

  /* Full 64-byte SQE + queue/proof/CQE state digest (matches alienhal_bench.aln nvme-qd1-step). */
  uint32_t h = 2166136261U;
  for (size_t off = 0; off < 64; off += 4) h = mix32(h, rd_u32_le(sqe + off));
  h = mix32(h, (uint64_t)q->sq_tail);
  h = mix32(h, (uint64_t)q->sq_head);
  h = mix32(h, (uint64_t)q->tail_pos);
  h = mix32(h, (uint64_t)q->head_pos);
  h = mix32(h, (uint64_t)q->cq_head);
  h = mix32(h, (uint64_t)q->cq_phase);
  h = mix32(h, (uint64_t)q->next_cid);
  h = mix32(h, (uint64_t)q->inflight_count);
  h = mix32(h, (uint64_t)proof.submit_pos);
  h = mix32(h, (uint64_t)cqe_cid);
  h = mix32(h, (uint64_t)status);
  return (int64_t)h;
}

static int64_t nvme_batch_c(const NvmeQualC *qual, int steps) {
  NvmeQueueC q;
  uint8_t sqe[64], cqe[16];
  nvme_q_init_c(&q, 1, 32);
  int64_t acc = 0;
  for (int k = 0; k < steps; k++) {
    uint64_t slba = (uint64_t)((k & 255) * 8);
    int64_t r = nvme_4k_qd1_step(qual, &q, 1048576ULL, slba, sqe, cqe);
    if (r < 0) return -1;
    acc += r;
  }
  return acc;
}

/* -------------------------------------------------------------------------
 * 4. FDT version-17 64 KiB DTB single-pass structural validator/scanner
 *    (exact single-pass parity with fdt_walk_64k_s2; no FdtTree allocation)
 * ------------------------------------------------------------------------- */

typedef struct {
  int ok;
  int nodes;
  int props;
  uint64_t checksum;
} FdtParseRes;

/* Fast 8-byte SWAR NUL-byte scanner over buf[pos..end), symmetric with fdt_walk_64k_s2. */
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "little-endian required for SWAR NUL scan");
static inline size_t fdt_scan_nul_swar(const uint8_t *buf, size_t pos, size_t end) {
  while (pos + 8 <= end) {
    uint64_t w;
    memcpy(&w, buf + pos, 8);
    uint64_t m = (w - 0x0101010101010101ULL) & ~w & 0x8080808080808080ULL;
    if (m != 0ULL) return pos + (size_t)(__builtin_ctzll(m) >> 3);
    pos += 8;
  }
  while (pos < end) {
    if (buf[pos] == 0) return pos;
    pos++;
  }
  return end;
}

NOIPA
static FdtParseRes fdt_parse_c(const uint8_t *buf, size_t len) {
  FdtParseRes r = {0, 0, 0, 0};
  if (len < 40) return r;
  uint32_t magic = rd_u32_be(buf + 0);
  uint32_t totalsize = rd_u32_be(buf + 4);
  uint32_t off_struct = rd_u32_be(buf + 8);
  uint32_t off_strings = rd_u32_be(buf + 12);
  uint32_t off_rsv = rd_u32_be(buf + 16);
  uint32_t version = rd_u32_be(buf + 20);
  uint32_t last_comp = rd_u32_be(buf + 24);
  uint32_t sz_strings = rd_u32_be(buf + 32);
  uint32_t sz_struct = rd_u32_be(buf + 36);

  if (magic != FDT_MAGIC || version < 17U || last_comp > 17U || totalsize > len || totalsize < 40U)
    return r;
  if ((off_rsv & 7U) != 0U || (off_struct & 3U) != 0U || (sz_struct & 3U) != 0U) return r;
  if (off_rsv < 40U || off_struct < off_rsv || off_strings < off_struct) return r;
  if ((uint64_t)off_struct + sz_struct > totalsize) return r;
  if ((uint64_t)off_strings + sz_strings > totalsize) return r;
  if (off_struct + sz_struct > off_strings) return r;

  /* Walk mem_rsvmap (single-pass structural validator/scanner parity with fdt_walk_64k_s2) */
  size_t rp = off_rsv;
  int saw_rsv_end = 0;
  int n_rsv = 0;
  while (rp + 16 <= off_struct) {
    uint64_t addr = rd_u64_be(buf + rp);
    uint64_t sz = rd_u64_be(buf + rp + 8);
    if (addr == 0ULL && sz == 0ULL) {
      saw_rsv_end = 1;
      break;
    }
    if (n_rsv >= 1024 || sz == 0ULL || addr > MAX_I64_60 || sz > MAX_I64_60 - addr) return r;
    uint64_t rend = addr + sz;
    for (size_t jp = off_rsv; jp < rp; jp += 16) {
      uint64_t pa = rd_u64_be(buf + jp);
      uint64_t ps = rd_u64_be(buf + jp + 8);
      if (addr < pa + ps && pa < rend) return r;
    }
    n_rsv++;
    r.checksum ^= addr + sz;
    rp += 16;
  }
  if (!saw_rsv_end) return r;

  /* Walk struct block (frequency-ordered dispatch + 8-byte SWAR NUL scan + 8-byte double-NOP skip) */
  size_t p = off_struct;
  size_t end = (size_t)off_struct + sz_struct;
  size_t send = (size_t)off_strings + sz_strings;
  int depth = 0;
  int seen_root = 0;
  int saw_end = 0;
  while (p + 4 <= end) {
    uint32_t tok = rd_u32_be(buf + p);
    p += 4;
    if (tok == FDT_PROP) {
      if (depth <= 0 || p + 8 > end) return r;
      uint32_t plen = rd_u32_be(buf + p);
      uint32_t noff = rd_u32_be(buf + p + 4);
      p += 8;
      if (noff >= sz_strings || (uint64_t)p + plen > end) return r;
      size_t ns = (size_t)off_strings + noff;
      size_t sp = fdt_scan_nul_swar(buf, ns, send);
      if (sp >= send || sp == ns) return r;
      r.props++;
      if (r.props > FDT_MAX_PROPS) return r;
      r.checksum += (uint64_t)plen + (uint64_t)(sp - ns);
      p = (p + plen + 3) & ~(size_t)3;
    } else if (tok == FDT_BEGIN_NODE) {
      if (depth == 0 && seen_root != 0) return r;
      seen_root = 1;
      depth++;
      if (depth > FDT_MAX_DEPTH || r.nodes >= 4096) return r;
      size_t nstart = p;
      size_t np = fdt_scan_nul_swar(buf, p, end);
      if (np >= end) return r;
      if (depth == 1 && np != nstart) return r;
      if (depth > 1 && np == nstart) return r;
      r.checksum += (uint64_t)(np - nstart);
      p = (np + 1 + 3) & ~(size_t)3;
      r.nodes++;
    } else if (tok == FDT_END_NODE) {
      if (depth <= 0) return r;
      depth--;
    } else if (tok == FDT_NOP) {
      while (p + 8 <= end && rd_u64_be(buf + p) == 0x0000000400000004ULL) p += 8;
    } else if (tok == FDT_END) {
      if (depth != 0 || p != end || !seen_root) return r;
      saw_end = 1;
      break;
    } else {
      return r;
    }
  }
  if (!saw_end) return r;
  r.ok = 1;
  return r;
}

/* -------------------------------------------------------------------------
 * 5. ACPI static table set semantic validator
 *    (RSDP + XSDT + MADT + MCFG + DMAR + FADT + HPET + SPCR)
 * ------------------------------------------------------------------------- */

typedef struct {
  uint8_t *data;
  size_t len;
} Blob;

typedef struct {
  Blob rsdp, xsdt, madt, mcfg, dmar, fadt, hpet, spcr;
} AcpiSet;

typedef struct {
  int count;
  uint32_t digest;
} AcpiWalkRes;

static bool acpi_cksum_ok(const uint8_t *buf, size_t len) {
  uint8_t sum = 0;
  for (size_t i = 0; i < len; i++) sum = (uint8_t)(sum + buf[i]);
  return sum == 0;
}

static bool acpi_sdt_hdr_ok(const Blob *b, const char sig[4], uint32_t min_len, uint32_t *out_len) {
  if (b->len < 36) return false;
  if (memcmp(b->data, sig, 4) != 0) return false;
  uint32_t tlen = rd_u32_le(b->data + 4);
  if (tlen < min_len || tlen > b->len) return false;
  if (!acpi_cksum_ok(b->data, tlen)) return false;
  *out_len = tlen;
  return true;
}

static bool madt_mmio_ok(uint64_t addr) {
  return addr > 0ULL && addr <= MAX_PHYS_52 && (addr & 4095ULL) == 0ULL;
}

static uint8_t madt_min_len(uint8_t kind) {
  switch (kind) {
    case 0: return 8;
    case 1: return 12;
    case 2: return 10;
    case 4: return 6;
    case 5: return 12;
    case 9: return 16;
    case 11: return 76;
    case 12: return 24;
    case 14: return 16;
    case 15: return 20;
    default: return 2;
  }
}

static bool acpi_validate_gas(const uint8_t *buf, size_t off, int purpose, uint32_t *digest) {
  uint8_t sp = buf[off];
  uint8_t bw = buf[off + 1];
  uint8_t bo = buf[off + 2];
  uint8_t as = buf[off + 3];
  uint64_t addr = rd_u64_le(buf + off + 4);
  if (addr == 0ULL) return purpose != 3; /* HPET (3) requires non-zero System Memory GAS */
  if (as < 1 || as > 4) return false;
  uint32_t width_bytes = 1U << (as - 1);
  uint32_t abits = width_bytes * 8U;
  if (bw == 0 || bo > abits || bw > (abits - bo)) return false;
  if (sp == 0) {
    /* System Memory: natural alignment + 52-bit physical space */
    if ((addr & ((uint64_t)width_bytes - 1ULL)) != 0ULL) return false;
    if (addr > MAX_PHYS_52 || (uint64_t)width_bytes > (MAX_PHYS_52 + 1ULL) - addr) return false;
  } else if (sp == 1) {
    /* System I/O: forbidden for HPET, 8/16/32-bit only, 16-bit port space */
    if (purpose == 3 || as == 4) return false;
    if (addr > 65535ULL || (uint64_t)width_bytes > 65536ULL - addr) return false;
  } else {
    return false;
  }
  *digest = mix_gas(*digest, sp, bw, bo, as, addr);
  return true;
}

static bool dmar_walk_scopes(const uint8_t *buf, size_t pos, size_t end,
                             uint8_t min_ty, uint8_t max_ty, int *n_scopes) {
  int cnt = 0;
  while (pos < end) {
    if (end - pos < 8) return false;
    uint8_t ty = buf[pos];
    uint8_t slen = buf[pos + 1];
    if (slen < 8 || ((slen - 6U) & 1U) != 0U || pos + slen > end) return false;
    if (ty < min_ty || ty > max_ty) return false;
    for (size_t k = pos + 6; k + 2 <= pos + slen; k += 2) {
      if (buf[k] > 31 || buf[k + 1] > 7) return false;
    }
    pos += slen;
    cnt++;
  }
  *n_scopes = cnt;
  return pos == end;
}

static bool acpi_walk_madt(const Blob *madt, int *count, uint32_t *dig) {
  uint32_t mlen = 0;
  if (!acpi_sdt_hdr_ok(madt, "APIC", 44, &mlen)) return false;
  uint32_t d = mix32(mix32(*dig, rd_u32_le(madt->data + 36)), rd_u32_le(madt->data + 40));
  size_t off = 44;
  bool seen_gicd = false;
  int madt_n = 0;
  while (off < mlen) {
    if (mlen - off < 2) return false;
    uint8_t kind = madt->data[off];
    uint8_t elen = madt->data[off + 1];
    if (elen < madt_min_len(kind) || off + elen > mlen) return false;
    if (kind == 12 && seen_gicd) return false;
    uint64_t id = 0, addr = 0, gsi = 0, flags = 0, uid = 0;
    if (kind == 0) {
      id = madt->data[off + 3];
      flags = rd_u32_le(madt->data + off + 4);
      uid = madt->data[off + 2];
    } else if (kind == 1) {
      addr = rd_u32_le(madt->data + off + 4);
      if (!madt_mmio_ok(addr)) return false;
      id = madt->data[off + 2];
      gsi = rd_u32_le(madt->data + off + 8);
    } else if (kind == 2) {
      id = madt->data[off + 3];
      gsi = rd_u32_le(madt->data + off + 4);
      flags = rd_u16_le(madt->data + off + 8);
      uid = madt->data[off + 2];
    } else if (kind == 4) {
      id = madt->data[off + 5];
      flags = rd_u16_le(madt->data + off + 3);
      uid = madt->data[off + 2];
    } else if (kind == 5) {
      addr = rd_u64_le(madt->data + off + 4);
      if (!madt_mmio_ok(addr)) return false;
    } else if (kind == 9) {
      id = rd_u32_le(madt->data + off + 4);
      flags = rd_u32_le(madt->data + off + 8);
      uid = rd_u32_le(madt->data + off + 12);
    } else if (kind == 12) {
      addr = rd_u64_le(madt->data + off + 8);
      if (!madt_mmio_ok(addr)) return false;
      seen_gicd = true;
      id = rd_u32_le(madt->data + off + 4);
      flags = madt->data[off + 20];
    }
    d = mix32(mix32(mix32(mix64(mix32(mix32(d, kind), id), addr), gsi), flags), uid);
    off += elen;
    madt_n++;
    *count += 1;
  }
  if (off != mlen) return false;
  *dig = mix32(d, (uint64_t)madt_n);
  return true;
}

static bool acpi_walk_mcfg(const Blob *mcfg, int *count, uint32_t *dig) {
  uint32_t mc_len = 0;
  if (!acpi_sdt_hdr_ok(mcfg, "MCFG", 44, &mc_len)) return false;
  if (((mc_len - 44U) % 16U) != 0U) return false;
  int mcfg_n = (int)((mc_len - 44U) / 16U);
  uint64_t mc_lo[16], mc_hi[16];
  uint16_t mc_seg[16];
  uint8_t mc_sb[16], mc_eb[16];
  if (mcfg_n > 16) return false;
  uint32_t d = mix32(*dig, (uint64_t)mcfg_n);
  for (int i = 0; i < mcfg_n; i++) {
    const uint8_t *ep = mcfg->data + 44 + (size_t)i * 16;
    uint64_t base = rd_u64_le(ep);
    uint16_t seg = rd_u16_le(ep + 8);
    uint8_t sb = ep[10], eb = ep[11];
    if (sb > eb || base == 0ULL || base > MAX_PHYS_52 || (base & 0xFFFFFULL) != 0ULL) return false;
    uint64_t eff_lo = base + ((uint64_t)sb << 20);
    uint64_t eff_sz = ((uint64_t)(eb - sb) + 1ULL) << 20;
    if (eff_lo > MAX_PHYS_52 || eff_sz > (MAX_PHYS_52 + 1ULL) - eff_lo) return false;
    uint64_t eff_hi = eff_lo + eff_sz;
    for (int j = 0; j < i; j++) {
      if (eff_lo < mc_hi[j] && mc_lo[j] < eff_hi) return false;
      if (seg == mc_seg[j] && sb <= mc_eb[j] && mc_sb[j] <= eb) return false;
    }
    mc_lo[i] = eff_lo; mc_hi[i] = eff_hi; mc_seg[i] = seg; mc_sb[i] = sb; mc_eb[i] = eb;
    d = mix64(mix64(mix32(mix32(mix32(d, seg), sb), eb), eff_lo), eff_sz);
    *count += 1;
  }
  *dig = d;
  return true;
}

static bool acpi_walk_dmar(const Blob *dmar, int *count, uint32_t *dig) {
  uint32_t dlen = 0;
  if (!acpi_sdt_hdr_ok(dmar, "DMAR", 48, &dlen)) return false;
  uint32_t haw = (uint32_t)dmar->data[36] + 1U;
  if (haw > 64U) return false;
  uint32_t d = mix32(mix32(*dig, haw), dmar->data[37]);
  uint64_t drhd_lo[16], drhd_hi[16], drhd_sz[16];
  uint16_t drhd_seg[16];
  uint8_t drhd_fl[16];
  int drhd_sc[16];
  int n_drhd = 0;
  uint64_t rmrr_lo[16], rmrr_hi[16];
  uint16_t rmrr_seg[16];
  int rmrr_sc[16];
  int n_rmrr = 0;
  size_t off = 48;
  while (off < dlen) {
    if (dlen - off < 4) return false;
    uint16_t rtype = rd_u16_le(dmar->data + off);
    uint16_t rlen = rd_u16_le(dmar->data + off + 2);
    uint16_t min_r = (rtype == 0) ? 16 : (rtype == 1) ? 24 : 4;
    if (rlen < min_r || off + rlen > dlen) return false;
    if (rtype == 0) {
      if (n_drhd >= 16) return false;
      uint8_t fl = dmar->data[off + 4];
      uint8_t sz_pow = dmar->data[off + 5];
      uint16_t seg = rd_u16_le(dmar->data + off + 6);
      uint64_t rbase = rd_u64_le(dmar->data + off + 8);
      if (sz_pow > 12) return false;
      uint64_t rsz = 4096ULL << sz_pow;
      if (rbase == 0ULL || (rbase & (rsz - 1ULL)) != 0ULL || rbase > (MAX_PHYS_52 + 1ULL) - rsz)
        return false;
      for (int j = 0; j < n_drhd; j++) {
        if (rbase < drhd_hi[j] && drhd_lo[j] < rbase + rsz) return false;
        if (seg == drhd_seg[j] && (drhd_fl[j] & 1U) != 0U) return false;
      }
      int n_sc = 0;
      if (!dmar_walk_scopes(dmar->data, off + 16, off + rlen, (fl & 1U) == 0U ? 1 : 3, 5, &n_sc))
        return false;
      drhd_lo[n_drhd] = rbase; drhd_hi[n_drhd] = rbase + rsz; drhd_sz[n_drhd] = rsz;
      drhd_seg[n_drhd] = seg; drhd_fl[n_drhd] = fl; drhd_sc[n_drhd] = n_sc;
      n_drhd++;
    } else if (rtype == 1) {
      if (n_rmrr >= 16) return false;
      uint16_t seg = rd_u16_le(dmar->data + off + 6);
      uint64_t base = rd_u64_le(dmar->data + off + 8);
      uint64_t lim = rd_u64_le(dmar->data + off + 16);
      if (base > lim || lim > MAX_PHYS_52 || (base & 4095ULL) != 0ULL ||
          ((lim + 1ULL) & 4095ULL) != 0ULL)
        return false;
      for (int j = 0; j < n_rmrr; j++) {
        if (base <= rmrr_hi[j] && rmrr_lo[j] <= lim) return false;
      }
      int n_sc = 0;
      if (!dmar_walk_scopes(dmar->data, off + 24, off + rlen, 1, 2, &n_sc) || n_sc == 0)
        return false;
      rmrr_lo[n_rmrr] = base; rmrr_hi[n_rmrr] = lim; rmrr_seg[n_rmrr] = seg; rmrr_sc[n_rmrr] = n_sc;
      n_rmrr++;
    }
    off += rlen;
    *count += 1;
  }
  if (off != dlen) return false;
  d = mix32(d, (uint64_t)n_drhd);
  for (int i = 0; i < n_drhd; i++) {
    d = mix32(mix64(mix64(mix32(mix32(d, drhd_fl[i]), drhd_seg[i]), drhd_lo[i]), drhd_sz[i]),
              (uint64_t)drhd_sc[i]);
  }
  d = mix32(d, (uint64_t)n_rmrr);
  for (int i = 0; i < n_rmrr; i++) {
    d = mix32(mix64(mix64(mix32(d, rmrr_seg[i]), rmrr_lo[i]), rmrr_hi[i]),
              (uint64_t)rmrr_sc[i]);
  }
  *dig = d;
  return true;
}

static bool acpi_walk_fadt_hpet_spcr(const AcpiSet *s, int *count, uint32_t *dig) {
  uint32_t flen = 0;
  if (!acpi_sdt_hdr_ok(&s->fadt, "FACP", 116, &flen)) return false;
  uint8_t frev = s->fadt.data[8];
  uint32_t pm1a = rd_u32_le(s->fadt.data + 64);
  uint32_t pm1b = rd_u32_le(s->fadt.data + 68);
  uint8_t pm1_len = s->fadt.data[89];
  uint32_t fflags = rd_u32_le(s->fadt.data + 112);
  if ((pm1a > 0 || pm1b > 0) && pm1_len < 2) return false;
  if (pm1a > 0 && (pm1a > 65535U || pm1_len > 65536U - pm1a)) return false;
  if (pm1b > 0 && (pm1b > 65535U || pm1_len > 65536U - pm1b)) return false;
  bool has_rst = (fflags & (1U << 10)) != 0U;
  uint8_t reset_val = (has_rst && frev >= 2 && flen >= 129) ? s->fadt.data[128] : 0;
  uint32_t d = mix32(mix32(mix32(mix32(*dig, pm1a), pm1b), fflags), reset_val);
  if (has_rst && frev >= 2 && flen >= 129 && !acpi_validate_gas(s->fadt.data, 116, 0, &d))
    return false;
  if (frev >= 2 && flen >= 184 && !acpi_validate_gas(s->fadt.data, 172, 1, &d)) return false;
  if (frev >= 2 && flen >= 196 && !acpi_validate_gas(s->fadt.data, 184, 1, &d)) return false;
  if (frev >= 5 && flen >= 256 && !acpi_validate_gas(s->fadt.data, 244, 2, &d)) return false;
  *count += 1;

  uint32_t hlen = 0;
  if (!acpi_sdt_hdr_ok(&s->hpet, "HPET", 56, &hlen)) return false;
  d = mix32(mix32(mix32(d, rd_u32_le(s->hpet.data + 36)), s->hpet.data[52]),
            rd_u16_le(s->hpet.data + 53));
  if (!acpi_validate_gas(s->hpet.data, 40, 3, &d)) return false;
  *count += 1;

  uint32_t slen = 0;
  if (!acpi_sdt_hdr_ok(&s->spcr, "SPCR", 80, &slen)) return false;
  d = mix32(mix32(mix32(d, s->spcr.data[36]), rd_u32_le(s->spcr.data + 54)), s->spcr.data[58]);
  if (!acpi_validate_gas(s->spcr.data, 40, 4, &d)) return false;
  *count += 1;

  *dig = d;
  return true;
}

NOIPA
static AcpiWalkRes acpi_walk_server_set(const AcpiSet *s) {
  AcpiWalkRes res = {-1, 0};
  int count = 0;
  uint32_t dig = 2166136261U;

  /* 1. RSDP v2 */
  if (s->rsdp.len < 36 || memcmp(s->rsdp.data, "RSD PTR ", 8) != 0) return res;
  if (!acpi_cksum_ok(s->rsdp.data, 20) || s->rsdp.data[15] < 2) return res;
  uint32_t rlen = rd_u32_le(s->rsdp.data + 20);
  if (rlen < 36U || rlen > s->rsdp.len || !acpi_cksum_ok(s->rsdp.data, rlen)) return res;
  uint64_t xsdt_addr = rd_u64_le(s->rsdp.data + 24);
  if (xsdt_addr == 0ULL || xsdt_addr > MAX_PHYS_52) return res;
  dig = mix64(mix32(dig, s->rsdp.data[15]), xsdt_addr);
  count++;

  /* 2. XSDT */
  uint32_t xlen = 0;
  if (!acpi_sdt_hdr_ok(&s->xsdt, "XSDT", 36, &xlen)) return res;
  if (((xlen - 36U) & 7U) != 0U) return res;
  int xsdt_entries = (int)((xlen - 36U) / 8U);
  dig = mix32(dig, (uint64_t)xsdt_entries);
  for (int i = 0; i < xsdt_entries; i++) {
    uint64_t ea = rd_u64_le(s->xsdt.data + 36 + (size_t)i * 8);
    if (ea == 0ULL || ea > MAX_PHYS_52) return res;
    for (int j = 0; j < i; j++) {
      if (rd_u64_le(s->xsdt.data + 36 + (size_t)j * 8) == ea) return res;
    }
    dig = mix64(dig, ea);
  }
  count += xsdt_entries;

  if (!acpi_walk_madt(&s->madt, &count, &dig)) return res;
  if (!acpi_walk_mcfg(&s->mcfg, &count, &dig)) return res;
  if (!acpi_walk_dmar(&s->dmar, &count, &dig)) return res;
  if (!acpi_walk_fadt_hpet_spcr(s, &count, &dig)) return res;

  res.count = count;
  res.digest = dig;
  return res;
}

static Blob load_file(const char *path) {
  Blob b = {NULL, 0};
  FILE *f = fopen(path, "rb");
  if (!f) return b;
  if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return b; }
  long sz = ftell(f);
  if (sz < 0) { fclose(f); return b; }
  rewind(f);
  b.data = (uint8_t *)malloc((size_t)sz + 1);
  if (!b.data) { fclose(f); return b; }
  b.len = fread(b.data, 1, (size_t)sz, f);
  fclose(f);
  return b;
}

static Blob load_joined(const char *dir, const char *name) {
  char path[1024];
  snprintf(path, sizeof(path), "%s/%s", dir, name);
  return load_file(path);
}

static void print_f64_arr(const char *name, const uint64_t *arr, int n, double div, int comma) {
  printf("\"%s\":[", name);
  for (int i = 0; i < n; i++) {
    printf("%s%.4f", i == 0 ? "" : ",", (double)arr[i] / div);
  }
  printf("]%s", comma ? "," : "");
}

static void run_parity_mode(const Blob *dtb, const TimePageWire *tp, const AcpiSet *acpi,
                            const NvmeQualC *qual) {
  int lc_eq_ok = os_dev_lifecycle_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 1000, 0) ? 1 : 0;
  int lc_zero_bad = os_dev_lifecycle_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 0, 1, 0) ? 1 : 0;
  int lc_past_bad = os_dev_lifecycle_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1001, 1000, 0) ? 1 : 0;
  int r5_ok = root5_dma_map_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 0, 0, 3, 7, 12,
                               65536, 4194304, 65536, 4096, 3, 0, 40, 40, 0, 63, 0, 1);
  int r5_bad = root5_dma_map_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 0, 0, 3, 7, 12,
                                65536, 4194304, 65536, 4096, 3, 0, 40, 40, 0, 63, 0, 0);
  int r5_hwm1 = root5_dma_map_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 0, 0, 3, 7, 12,
                                 65536, 4194304, 65536, 4096, 3, 0, 40, 40, 1, 63, 0, 1);
  int r5_k2_ok = root5_dma_map_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 0, 0, 3, 7, 12,
                                  65536, 4194304, 65536, 4096, 3, 2, 1, 40, 0, 0, 0, 1);
  int r5_k2_bad = root5_dma_map_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 0, 0, 3, 7, 12,
                                   65536, 4194304, 65536, 4096, 3, 2, 1, 41, 0, 0, 0, 1);
  int r14_ok = root14_time_cert_ok(3, 1750000000000LL, 1750000001000LL, 1700000000000LL,
                                   1800000000000LL, 2);
  int r14_bad = root14_time_cert_ok(1, 1750000000000LL, 1750000001000LL, 1700000000000LL,
                                    1800000000000LL, 2);
  int r24_ok = root24_ej_blank_cert(1, 1, 0, 0, 0, 64);
  int r24_bad = root24_ej_blank_cert(1, 1, 1, 0, 1, 64);
  int64_t tp_val = time_page_seqlock_read(tp, 5000000ULL);
  int64_t tp_stale = time_page_seqlock_read(tp, tp->valid_until_mono_us + 1ULL);
  TimePageWire tp_odd = *tp;
  atomic_store_explicit(&tp_odd.seq, atomic_load_explicit(&tp->seq, memory_order_relaxed) | 1ULL,
                        memory_order_release);
  int64_t tp_odd_val = time_page_seqlock_read(&tp_odd, 5000000ULL);

  NvmeQueueC q;
  nvme_q_init_c(&q, 1, 32);
  uint8_t sqe[64], cqe[16];
  int64_t nv_val = nvme_4k_qd1_step(qual, &q, 1048576ULL, 16ULL, sqe, cqe);
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_2prp = nvme_4k_qd1_step(qual, &q, 1048580ULL, 16ULL, sqe, cqe);
  NvmeQualC bad_qual = {4503599627370496LL, 512, 0, 4096, 128};
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_bad_ns = nvme_4k_qd1_step(&bad_qual, &q, 1048576ULL, 16ULL, sqe, cqe);
  NvmeQualC max_ns_qual = {4503599627370495LL, 512, 0, 4096, 128};
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_max_ns = nvme_4k_qd1_step(&max_ns_qual, &q, 1048576ULL, 16ULL, sqe, cqe);
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_bnd_ok = nvme_4k_qd1_step(qual, &q, 1048576ULL, 4088ULL, sqe, cqe);
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_bnd_bad = nvme_4k_qd1_step(qual, &q, 1048576ULL, 4089ULL, sqe, cqe);
  NvmeQualC ovf_qual = {4096, 512, INT64_MAX, 1, 128};
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_ovf_part = nvme_4k_qd1_step(&ovf_qual, &q, 1048576ULL, 16ULL, sqe, cqe);
  NvmeQualC wrap_lba_qual = {4096, (1LL << 61) + 512, 0, 4096, 128};
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_wrap_lba = nvme_4k_qd1_step(&wrap_lba_qual, &q, 1048576ULL, 16ULL, sqe, cqe);
  int64_t nv_wrap70 = nvme_batch_c(qual, 70);
  FdtParseRes fr = fdt_parse_c(dtb->data, dtb->len);
  AcpiWalkRes aw = acpi_walk_server_set(acpi);
  printf("{\"lc_eq_ok\":%d,\"lc_zero_bad\":%d,\"lc_past_bad\":%d,"
         "\"r5_ok\":%d,\"r5_bad\":%d,\"r5_hwm1\":%d,\"r5_k2_ok\":%d,\"r5_k2_bad\":%d,"
         "\"r14_ok\":%d,\"r14_bad\":%d,\"r24_ok\":%d,\"r24_bad\":%d,"
         "\"tp_val\":%lld,\"tp_stale\":%lld,\"tp_odd\":%lld,"
         "\"nvme_val\":%lld,\"nvme_2prp_val\":%lld,\"nvme_bad_ns\":%lld,"
         "\"nvme_max_ns\":%lld,\"nvme_bnd_ok\":%lld,\"nvme_bnd_bad\":%lld,"
         "\"nvme_ovf_part\":%lld,\"nvme_wrap_lba\":%lld,\"nvme_wrap70_dig\":%lld,"
         "\"fdt_ok\":%d,\"fdt_nodes\":%d,\"fdt_props\":%d,\"fdt_checksum\":%llu,"
         "\"acpi_cnt\":%d,\"acpi_dig\":%u}\n",
         lc_eq_ok, lc_zero_bad, lc_past_bad,
         r5_ok, r5_bad, r5_hwm1, r5_k2_ok, r5_k2_bad,
         r14_ok, r14_bad, r24_ok, r24_bad,
         (long long)tp_val, (long long)tp_stale, (long long)tp_odd_val,
         (long long)nv_val, (long long)nv_2prp, (long long)nv_bad_ns,
         (long long)nv_max_ns, (long long)nv_bnd_ok, (long long)nv_bnd_bad,
         (long long)nv_ovf_part, (long long)nv_wrap_lba, (long long)nv_wrap70,
         fr.ok, fr.nodes, fr.props, (unsigned long long)fr.checksum,
         aw.count, aw.digest);
}

static int bench_policy_roots(int samples, uint64_t r5[40], uint64_t r14[40], uint64_t r24[40]) {
  for (int i = 0; i < samples; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    for (int k = 0; k < 100000; k++) {
      int64_t iova = keep_i64(65536LL + ((int64_t)(k & 255) << 12));
      acc += (uint64_t)root5_dma_map_ok(1, 1, 7, 7, 40, 40, 1, 1, 1, 1, 1, 1, 1000, 0, 0, 3, 7, 12,
                                        65536, 4194304, iova, 4096, 3, 0, 40, 40, 0, 63, 0, 1);
    }
    uint64_t dt = now_ns() - t0;
    if (acc != 100000ULL) { fprintf(stderr, "root5 batch digest mismatch\n"); return 4; }
    g_sink ^= acc;
    r5[i] = dt;
  }
  qsort(r5, (size_t)samples, sizeof(uint64_t), cmp_u64);

  for (int i = 0; i < samples; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    for (int k = 0; k < 100000; k++) {
      int64_t lo = keep_i64(1750000000000LL + (int64_t)k);
      acc += (uint64_t)root14_time_cert_ok(3, lo, lo + 1000LL, 1700000000000LL, 1800000000000LL, 2);
    }
    uint64_t dt = now_ns() - t0;
    if (acc != 100000ULL) { fprintf(stderr, "root14 batch digest mismatch\n"); return 4; }
    g_sink ^= acc;
    r14[i] = dt;
  }
  qsort(r14, (size_t)samples, sizeof(uint64_t), cmp_u64);

  for (int i = 0; i < samples; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    for (int k = 0; k < 100000; k++) {
      acc += (uint64_t)root24_ej_blank_cert(1, 1, 0, keep_i64(k & 63), 0, 64);
    }
    uint64_t dt = now_ns() - t0;
    if (acc != 100000ULL) { fprintf(stderr, "root24 batch digest mismatch\n"); return 4; }
    g_sink ^= acc;
    r24[i] = dt;
  }
  qsort(r24, (size_t)samples, sizeof(uint64_t), cmp_u64);
  return 0;
}

static int bench_timepage_nvme(int samples, const TimePageWire *tp, const NvmeQualC *qual,
                               int64_t nvme_expect_70, int64_t nvme_expect_1000,
                               int64_t nvme_expect_50000, uint64_t tp_s[40], uint64_t nv_s[40]) {
  int64_t tp_expect = time_page_seqlock_read(tp, 5000000ULL);
  if (tp_expect != 1750000000000LL) {
    fprintf(stderr, "timepage read mismatch: got %lld\n", (long long)tp_expect);
    return 4;
  }
  if (time_page_seqlock_read(tp, tp->valid_until_mono_us + 1ULL) != -1) {
    fprintf(stderr, "timepage stale read not rejected\n");
    return 4;
  }
  TimePageWire tp_odd = *tp;
  atomic_store_explicit(&tp_odd.seq, atomic_load_explicit(&tp->seq, memory_order_relaxed) | 1ULL,
                        memory_order_release);
  if (time_page_seqlock_read(&tp_odd, 5000000ULL) != -1) {
    fprintf(stderr, "timepage odd seq not rejected\n");
    return 4;
  }
  for (int i = 0; i < samples; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    for (int k = 0; k < 100000; k++) {
      acc += (uint64_t)time_page_seqlock_read(tp, keep_u64(5000000ULL + (uint64_t)(k & 15)));
    }
    uint64_t dt = now_ns() - t0;
    if (acc != (uint64_t)tp_expect * 100000ULL) {
      fprintf(stderr, "timepage batch digest mismatch\n");
      return 4;
    }
    g_sink ^= acc;
    tp_s[i] = dt;
  }
  qsort(tp_s, (size_t)samples, sizeof(uint64_t), cmp_u64);

  NvmeQueueC q;
  uint8_t sqe[64], cqe[16];
  nvme_q_init_c(&q, 1, 32);
  int64_t nv_exp = 0;
  for (int k = 0; k < 50000; k++) {
    uint64_t slba = (uint64_t)((k & 255) * 8);
    int64_t r = nvme_4k_qd1_step(qual, &q, 1048576ULL, slba, sqe, cqe);
    if (r < 0) { fprintf(stderr, "nvme ref step failed\n"); return 4; }
    nv_exp += r;
    if (k == 69 && nvme_expect_70 >= 0 && nv_exp != nvme_expect_70) {
      fprintf(stderr, "nvme 70-step wrap digest mismatch: got %lld expected %lld\n",
              (long long)nv_exp, (long long)nvme_expect_70);
      return 4;
    }
    if (k == 999 && nvme_expect_1000 >= 0 && nv_exp != nvme_expect_1000) {
      fprintf(stderr, "nvme 1000-step batch digest mismatch: got %lld expected %lld\n",
              (long long)nv_exp, (long long)nvme_expect_1000);
      return 4;
    }
  }
  if (nv_exp <= 0) { fprintf(stderr, "nvme ref digest invalid\n"); return 4; }
  if (nvme_expect_50000 >= 0 && nv_exp != nvme_expect_50000) {
    fprintf(stderr, "nvme 50000-step batch digest mismatch: got %lld expected %lld\n",
            (long long)nv_exp, (long long)nvme_expect_50000);
    return 4;
  }
  for (int i = 0; i < samples; i++) {
    nvme_q_init_c(&q, 1, 32);
    uint64_t t0 = now_ns();
    int64_t acc = 0;
    for (int k = 0; k < 50000; k++) {
      uint64_t slba = keep_u64((uint64_t)((k & 255) * 8));
      int64_t r = nvme_4k_qd1_step(qual, &q, 1048576ULL, slba, sqe, cqe);
      if (r < 0) { fprintf(stderr, "nvme step failed\n"); return 4; }
      acc += r;
    }
    uint64_t dt = now_ns() - t0;
    if (acc != nv_exp) { fprintf(stderr, "nvme batch digest mismatch\n"); return 4; }
    g_sink ^= (uint64_t)acc;
    nv_s[i] = dt;
  }
  qsort(nv_s, (size_t)samples, sizeof(uint64_t), cmp_u64);
  return 0;
}

static int bench_fdt_acpi(int samples, const Blob *dtb, const AcpiSet *acpi,
                          uint64_t fdt_s[40], uint64_t acpi_s[40]) {
  FdtParseRes fdt_ref = fdt_parse_c(dtb->data, dtb->len);
  if (!fdt_ref.ok) { fprintf(stderr, "fdt parse failed\n"); return 4; }
  for (int w = 0; w < 5; w++) g_sink ^= fdt_parse_c(dtb->data, dtb->len).checksum;
  for (int i = 0; i < samples; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    for (int k = 0; k < 50; k++) {
      FdtParseRes fr = fdt_parse_c(dtb->data, dtb->len);
      acc += fr.checksum + (uint64_t)fr.ok;
    }
    uint64_t dt = now_ns() - t0;
    if (acc != (fdt_ref.checksum + 1ULL) * 50ULL) {
      fprintf(stderr, "fdt batch digest mismatch\n");
      return 4;
    }
    g_sink ^= acc;
    fdt_s[i] = dt;
  }
  qsort(fdt_s, (size_t)samples, sizeof(uint64_t), cmp_u64);

  AcpiWalkRes acpi_ref = acpi_walk_server_set(acpi);
  if (acpi_ref.count <= 0) { fprintf(stderr, "acpi walk failed\n"); return 4; }
  for (int w = 0; w < 5; w++) g_sink ^= acpi_walk_server_set(acpi).digest;
  for (int i = 0; i < samples; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    for (int k = 0; k < 2000; k++) {
      AcpiWalkRes aw = acpi_walk_server_set(acpi);
      acc += (uint64_t)aw.count + (aw.digest & 0xFFFFULL);
    }
    uint64_t dt = now_ns() - t0;
    if (acc != ((uint64_t)acpi_ref.count + (acpi_ref.digest & 0xFFFFULL)) * 2000ULL) {
      fprintf(stderr, "acpi batch digest mismatch\n");
      return 4;
    }
    g_sink ^= acc;
    acpi_s[i] = dt;
  }
  qsort(acpi_s, (size_t)samples, sizeof(uint64_t), cmp_u64);
  return 0;
}

static void print_bench_output(int raw_mode, int samples,
                               const uint64_t r5[40], const uint64_t r14[40],
                               const uint64_t r24[40], const uint64_t tp_s[40],
                               const uint64_t nv_s[40], const uint64_t fdt_s[40],
                               const uint64_t acpi_s[40]) {
  if (raw_mode) {
    printf("{");
    print_f64_arr("root5_ns", r5, samples, 100000.0, 1);
    print_f64_arr("root14_ns", r14, samples, 100000.0, 1);
    print_f64_arr("root24_ns", r24, samples, 100000.0, 1);
    print_f64_arr("timepage_seqlock_ns", tp_s, samples, 100000.0, 1);
    print_f64_arr("nvme_4k_qd1_ns", nv_s, samples, 50000.0, 1);
    print_f64_arr("fdt_64k_us", fdt_s, samples, 50000.0, 1);
    print_f64_arr("acpi_walk_us", acpi_s, samples, 2000000.0, 0);
    printf("}\n");
    return;
  }
  /* Uniform percentile convention across Alien, Wasm32/Node, and C11: idx = (n - 1) * num / den */
  int p50 = ((samples - 1) * 50) / 100;
  int p99 = ((samples - 1) * 99) / 100;
  printf("{\"root5_ns\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"root14_ns\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"root24_ns\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"timepage_seqlock_ns\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"nvme_4k_qd1_ns\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"fdt_64k_us\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"acpi_walk_us\":{\"p50\":%.2f,\"p99\":%.2f}}\n",
         r5[p50] / 100000.0, r5[p99] / 100000.0,
         r14[p50] / 100000.0, r14[p99] / 100000.0,
         r24[p50] / 100000.0, r24[p99] / 100000.0,
         tp_s[p50] / 100000.0, tp_s[p99] / 100000.0,
         nv_s[p50] / 50000.0, nv_s[p99] / 50000.0,
         fdt_s[p50] / 50000.0, fdt_s[p99] / 50000.0,
         acpi_s[p50] / 2000000.0, acpi_s[p99] / 2000000.0);
}

static void free_fixtures(Blob *dtb, Blob *tp_blob, AcpiSet *acpi) {
  free(dtb->data);
  free(tp_blob->data);
  free(acpi->rsdp.data); free(acpi->xsdt.data); free(acpi->madt.data); free(acpi->mcfg.data);
  free(acpi->dmar.data); free(acpi->fadt.data); free(acpi->hpet.data); free(acpi->spcr.data);
}

int main(int argc, char **argv) {
  const char *dtb_path = NULL;
  const char *acpi_dir = NULL;
  const char *tp_path = NULL;
  const char *check_dtb_path = NULL;
  int parity_mode = 0;
  int raw_mode = 0;
  int n_samples = 40;
  int64_t nvme_expect_70 = -1;
  int64_t nvme_expect_1000 = -1;
  int64_t nvme_expect_50000 = -1;

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--dtb") == 0 && i + 1 < argc) dtb_path = argv[++i];
    else if (strcmp(argv[i], "--acpi-dir") == 0 && i + 1 < argc) acpi_dir = argv[++i];
    else if (strcmp(argv[i], "--timepage") == 0 && i + 1 < argc) tp_path = argv[++i];
    else if (strcmp(argv[i], "--check-dtb") == 0 && i + 1 < argc) check_dtb_path = argv[++i];
    else if (strcmp(argv[i], "--parity") == 0) parity_mode = 1;
    else if (strcmp(argv[i], "--raw") == 0) raw_mode = 1;
    else if (strcmp(argv[i], "--samples") == 0 && i + 1 < argc) n_samples = atoi(argv[++i]);
    else if (strcmp(argv[i], "--nvme-expect-70") == 0 && i + 1 < argc) nvme_expect_70 = strtoll(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--nvme-expect-1000") == 0 && i + 1 < argc) nvme_expect_1000 = strtoll(argv[++i], NULL, 10);
    else if (strcmp(argv[i], "--nvme-expect-50000") == 0 && i + 1 < argc) nvme_expect_50000 = strtoll(argv[++i], NULL, 10);
  }
  if (check_dtb_path) {
    Blob b = load_file(check_dtb_path);
    if (!b.data) return 3;
    FdtParseRes fr = fdt_parse_c(b.data, b.len);
    printf("{\"fdt_ok\":%d,\"fdt_nodes\":%d,\"fdt_props\":%d,\"fdt_checksum\":%llu}\n",
           fr.ok, fr.nodes, fr.props, (unsigned long long)fr.checksum);
    free(b.data);
    return 0;
  }
  if (n_samples < 1) n_samples = 1;
  if (n_samples > 40) n_samples = 40;
  if (!dtb_path || !acpi_dir || !tp_path) {
    fprintf(stderr, "usage: %s --dtb <path> --acpi-dir <dir> --timepage <path> [--parity]\n", argv[0]);
    return 2;
  }

  Blob dtb = load_file(dtb_path);
  Blob tp_blob = load_file(tp_path);
  AcpiSet acpi;
  acpi.rsdp = load_joined(acpi_dir, "rsdp.bin");
  acpi.xsdt = load_joined(acpi_dir, "xsdt.bin");
  acpi.madt = load_joined(acpi_dir, "madt.bin");
  acpi.mcfg = load_joined(acpi_dir, "mcfg.bin");
  acpi.dmar = load_joined(acpi_dir, "dmar.bin");
  acpi.fadt = load_joined(acpi_dir, "fadt.bin");
  acpi.hpet = load_joined(acpi_dir, "hpet.bin");
  acpi.spcr = load_joined(acpi_dir, "spcr.bin");

  if (!dtb.data || !tp_blob.data || tp_blob.len != 120 ||
      !acpi.rsdp.data || !acpi.xsdt.data || !acpi.madt.data ||
      !acpi.mcfg.data || !acpi.dmar.data || !acpi.fadt.data || !acpi.hpet.data ||
      !acpi.spcr.data) {
    fprintf(stderr, "failed to load input fixtures (or timepage != 120 bytes)\n");
    free_fixtures(&dtb, &tp_blob, &acpi);
    return 3;
  }

  TimePageWire tp;
  memset(&tp, 0, sizeof(tp));
  memcpy(&tp, tp_blob.data, 120);
  NvmeQualC qual = {4096, 512, 0, 4096, 128};

  if (parity_mode) {
    run_parity_mode(&dtb, &tp, &acpi, &qual);
    free_fixtures(&dtb, &tp_blob, &acpi);
    return 0;
  }

  uint64_t r5[40], r14[40], r24[40], tp_s[40], nv_s[40], fdt_s[40], acpi_s[40];
  int rc = bench_policy_roots(n_samples, r5, r14, r24);
  if (rc == 0) {
    rc = bench_timepage_nvme(n_samples, &tp, &qual, nvme_expect_70, nvme_expect_1000,
                             nvme_expect_50000, tp_s, nv_s);
  }
  if (rc == 0) rc = bench_fdt_acpi(n_samples, &dtb, &acpi, fdt_s, acpi_s);
  if (rc == 0) print_bench_output(raw_mode, n_samples, r5, r14, r24, tp_s, nv_s, fdt_s, acpi_s);
  free_fixtures(&dtb, &tp_blob, &acpi);
  return rc;
}
