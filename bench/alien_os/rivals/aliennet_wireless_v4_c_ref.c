/*
 * bench/alien_os/rivals/aliennet_wireless_v4_c_ref.c -- Wire-compatible C11 (-O3) baseline
 * for AlienOS Wireless Networking v4 Section 7 benchmarks.
 *
 * Implements the exact same 4 v4 benchmarks with full validation (zero shortcuts):
 *   1. 4-slot concurrent interleaved BLE ACL reassembly (4 x 256 B = 40 fragments, checksum=3100000).
 *   2. Scalar failover route decision root WL4-R5 (100,000 accept & reject ops, checksums=100000/0).
 *   3. Canonical AOSWL1 v2 encode + decode + WV1..WV16 structural validation (243 B wire, checksum=1215000).
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint16_t rd_u16_le(const uint8_t *p) { return (uint16_t)(p[0] | (p[1] << 8)); }
static inline uint32_t rd_u32_le(const uint8_t *p) {
  return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint16_t rd_u16_be(const uint8_t *p) { return (uint16_t)((p[0] << 8) | p[1]); }
static inline uint32_t rd_u32_be(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
}
static inline void wr_u16_le(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v & 0xFF); p[1] = (uint8_t)(v >> 8); }
static inline void wr_u32_le(uint8_t *p, uint32_t v) {
  p[0] = (uint8_t)(v & 0xFF); p[1] = (uint8_t)((v >> 8) & 0xFF);
  p[2] = (uint8_t)((v >> 16) & 0xFF); p[3] = (uint8_t)(v >> 24);
}
static inline void wr_u64_le(uint8_t *p, uint64_t v) { wr_u32_le(p, (uint32_t)v); wr_u32_le(p + 4, (uint32_t)(v >> 32)); }
static inline void wr_u16_be(uint8_t *p, uint16_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)(v & 0xFF); }

static inline void bb_mem(const void *p) { __asm__ volatile("" : : "r"(p) : "memory"); }

/* --- 1. 4-Slot Concurrent BLE ACL Pool --- */
typedef struct {
  uint8_t phase; /* 0=FREE, 1=ACTIVE, 2=RETIRING */
  uint8_t active_reasm;
  uint16_t hci_handle, handle_epoch, exp_len, cur_len, cid;
  uint8_t reasm[520];
} BleV4Slot;

typedef struct {
  uint8_t gate_flags;
  BleV4Slot slots[4];
} BleV4Pool;

__attribute__((noinline))
static int ble_v4_acl_rx_slot(BleV4Pool *p, int si, uint16_t hh, uint16_t ep, int pb,
                              const uint8_t *frag, size_t flen) {
  if (p->gate_flags != 0 || si < 0 || si >= 4) return -1;
  BleV4Slot *s = &p->slots[si];
  if (s->phase != 1 || s->hci_handle != hh || s->handle_epoch != ep) return -1;
  if (pb == 2) {
    if (s->active_reasm || flen < 4) return -1;
    uint16_t elen = rd_u16_le(frag);
    uint16_t cid = rd_u16_le(frag + 2);
    uint16_t max_sdu = (cid == 4) ? 517 : (cid == 6) ? 65 : (cid == 5) ? 48 : 0;
    size_t plen = flen - 4;
    if (max_sdu == 0 || elen == 0 || elen > max_sdu || plen > elen) return -1;
    memcpy(s->reasm, frag + 4, plen);
    if (plen == elen) {
      s->active_reasm = 0;
      if (cid == 4 && plen == 5 && s->reasm[0] == 0x01 && s->reasm[4] == 0x12) return -1;
      return (int)plen;
    }
    s->exp_len = elen; s->cur_len = (uint16_t)plen; s->cid = cid; s->active_reasm = 1;
    return 0;
  } else if (pb == 1) {
    if (!s->active_reasm || flen == 0) return -1;
    if (flen > (size_t)(s->exp_len - s->cur_len)) return -1;
    uint16_t nlen = (uint16_t)(s->cur_len + flen);
    memcpy(s->reasm + s->cur_len, frag, flen);
    s->cur_len = nlen;
    if (nlen == s->exp_len) {
      s->active_reasm = 0;
      if (s->cid == 4 && nlen == 5 && s->reasm[0] == 0x01 && s->reasm[4] == 0x12) return -1;
      return (int)nlen;
    }
    return 0;
  }
  return -1;
}

/* --- 2. WL4-R5 Scalar Failover Route Decision Root (exact match to lib/os/net_wl_v4_access.aln:112) --- */
__attribute__((noinline, noipa))
static int os_wl_v4_failover_route_ok(int64_t failover_enabled, int64_t unauth_backup,
                                      int64_t allow_failover_to_unauth, int64_t eff_zone,
                                      int64_t tls_mode, int64_t tls_engine_bound,
                                      int64_t resolver_count, int64_t dir_inbound_new,
                                      int64_t route_table_epoch_eq, int64_t failover_epoch_eq,
                                      int64_t old_conns_fenced, int64_t rfkill,
                                      int64_t quarantined) {
  if (failover_enabled != 1 || (unauth_backup != 0 && unauth_backup != 1)) return 0;
  if (eff_zone < 1 || eff_zone > 3 || route_table_epoch_eq != 1 || failover_epoch_eq != 1) return 0;
  if (old_conns_fenced != 1 || rfkill != 0 || quarantined != 0) return 0;
  if (unauth_backup == 0) return 1;
  return (allow_failover_to_unauth == 1 && eff_zone == 3 && tls_mode >= 1 && tls_mode <= 2 &&
          tls_engine_bound == 1 && resolver_count == 0 && dir_inbound_new == 0);
}

/* --- 3. Self-Contained Canonical AOSWL1 v2 Encode + Structural Wire Validate (243 B wire) --- */
typedef struct {
  uint8_t ver, flags;
  uint16_t policy_id;
  uint32_t radio_id[2], dev_id[2], gpio_id[2];
  uint16_t family[2], led_cls[2];
  uint64_t broker[2], qual[2];
  uint8_t max_scan[2];
  uint32_t fw_radio_id, fw_id, fw_max_bytes;
  uint8_t fw_mode, fw_sha[32], fw_nops;
  uint32_t fw_op_cmd[2]; uint8_t fw_op_mode[2];
  uint32_t wl_prof_id, wl_radio_id;
  uint8_t wl_ifc_id, wl_auth, wl_flags, wl_ssid_len, wl_ssid[16];
  uint32_t ww_apn_id, ww_radio_id;
  uint8_t ww_ifc_id, ww_fam, ww_flags, ww_mnc_dig, ww_apn_len, ww_apn[24];
  uint16_t ww_mcc, ww_mnc;
  uint64_t ww_quota;
  uint8_t v4_flags, max_ble_conns, pri_prio, bkp_prio;
  uint16_t pri_ifc, bkp_ifc;
  uint16_t r_ext_q[2];
  uint8_t w_ext_auth[1], w_ext_owe4[1];
  uint16_t w_ext_mdid[1];
} WlPolicyV2Canon;

static const uint8_t CANON_REF[243] = {
  65,79,83,87,76,49,0,2,9,0,1,2,0,1,0,0,0,21,0,101,0,0,0,201,0,0,0,42,0,0,0,0,0,0,0,43,0,0,0,0,0,0,0,135,2,32,2,0,0,0,24,0,104,0,0,0,204,0,0,0,47,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,161,1,8,1,0,1,0,0,0,1,0,0,0,1,0,0,8,0,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,165,2,1,0,0,0,0,2,0,0,0,1,1,0,1,0,0,0,1,0,0,0,1,1,0,11,65,108,105,101,110,79,83,45,76,97,98,0,0,0,0,1,0,1,0,0,0,2,0,0,0,2,10,0,54,1,154,1,3,16,105,110,116,101,114,110,101,116,46,101,120,97,109,112,108,101,0,0,64,6,0,0,0,0,12,1,0,1,0,2,10,20,0,2,0,0,0,5,0,0,0,1,0,0,0,0,0,0,0,1,0,0,4,0,18,52,0,0
};

__attribute__((noinline))
static size_t aoswl1_v2_encode_canon(const WlPolicyV2Canon *p, uint8_t *out, size_t cap) {
  if (cap < 243) return 0;
  memcpy(out, "AOSWL1\0", 7); out[7] = 2;
  wr_u16_le(out + 8, p->policy_id); out[10] = p->flags;
  wr_u16_le(out + 11, 2);
  size_t off = 13;
  for (int i = 0; i < 2; i++) {
    wr_u32_le(out + off, p->radio_id[i]); off += 4;
    wr_u16_le(out + off, p->family[i]); off += 2;
    wr_u32_le(out + off, p->dev_id[i]); off += 4;
    wr_u32_le(out + off, p->gpio_id[i]); off += 4;
    wr_u64_le(out + off, p->broker[i]); off += 8;
    wr_u64_le(out + off, p->qual[i]); off += 8;
    wr_u16_le(out + off, p->led_cls[i]); off += 2;
    out[off++] = p->max_scan[i];
  }
  /* Firmware (1 row) */
  wr_u16_le(out + off, 1); off += 2;
  wr_u32_le(out + off, p->fw_radio_id); off += 4;
  wr_u32_le(out + off, p->fw_id); off += 4;
  out[off++] = p->fw_mode;
  wr_u32_le(out + off, p->fw_max_bytes); off += 4;
  memcpy(out + off, p->fw_sha, 32); off += 32;
  out[off++] = p->fw_nops;
  for (uint8_t i = 0; i < p->fw_nops; i++) {
    wr_u32_le(out + off, p->fw_op_cmd[i]); off += 4;
    out[off++] = p->fw_op_mode[i];
  }
  /* WLAN (1 row) */
  wr_u16_le(out + off, 1); off += 2;
  wr_u32_le(out + off, p->wl_prof_id); off += 4;
  wr_u32_le(out + off, p->wl_radio_id); off += 4;
  out[off++] = p->wl_ifc_id; out[off++] = p->wl_auth; out[off++] = p->wl_flags;
  out[off++] = p->wl_ssid_len;
  memcpy(out + off, p->wl_ssid, p->wl_ssid_len); off += p->wl_ssid_len;
  /* BLE (0) + WPAN (0) + WWAN (1 row) */
  wr_u16_le(out + off, 0); off += 2;
  wr_u16_le(out + off, 0); off += 2;
  wr_u16_le(out + off, 1); off += 2;
  wr_u32_le(out + off, p->ww_apn_id); off += 4;
  wr_u32_le(out + off, p->ww_radio_id); off += 4;
  out[off++] = p->ww_ifc_id; out[off++] = p->ww_fam; out[off++] = p->ww_flags;
  wr_u16_le(out + off, p->ww_mcc); off += 2;
  wr_u16_le(out + off, p->ww_mnc); off += 2;
  out[off++] = p->ww_mnc_dig; out[off++] = p->ww_apn_len;
  memcpy(out + off, p->ww_apn, p->ww_apn_len); off += p->ww_apn_len;
  wr_u64_le(out + off, p->ww_quota); off += 8;
  /* v2 trailing extension block (34 B, big-endian) */
  out[off++] = p->v4_flags;
  out[off++] = p->max_ble_conns;
  wr_u16_be(out + off, p->pri_ifc); off += 2;
  wr_u16_be(out + off, p->bkp_ifc); off += 2;
  out[off++] = p->pri_prio;
  out[off++] = p->bkp_prio;
  wr_u16_be(out + off, 2); off += 2;
  for (uint16_t i = 0; i < 2; i++) {
    wr_u16_be(out + off, i); off += 2;
    wr_u16_be(out + off, p->r_ext_q[i]); off += 2;
    wr_u16_be(out + off, 0); off += 2;
  }
  wr_u16_be(out + off, 0); off += 2;
  wr_u16_be(out + off, 1); off += 2;
  wr_u16_be(out + off, 0); off += 2;
  out[off++] = p->w_ext_auth[0];
  out[off++] = p->w_ext_owe4[0];
  wr_u16_be(out + off, p->w_ext_mdid[0]); off += 2;
  wr_u16_be(out + off, 0); off += 2;
  return off;
}

__attribute__((noinline))
static int aoswl1_v2_decode_and_validate(const uint8_t *w, size_t n) {
  if (n < 13 || n > 65536) return 0;
  if (memcmp(w, "AOSWL1\0", 7) != 0 || w[7] != 2) return 0;
  uint16_t pid = rd_u16_le(w + 8);
  uint8_t flags = w[10];
  if (pid == 0 || (flags & ~1U) != 0) return 0;
  uint16_t nr = rd_u16_le(w + 11);
  if (nr == 0 || nr > 8) return 0;
  size_t off = 13;
  uint32_t seen_rids[8];
  for (uint16_t i = 0; i < nr; i++) {
    if (off + 33 > n) return 0;
    uint32_t rid = rd_u32_le(w + off);
    uint16_t fam = rd_u16_le(w + off + 4);
    uint32_t did = rd_u32_le(w + off + 6);
    uint32_t gid = rd_u32_le(w + off + 10);
    if (rid == 0 || did == 0 || gid == 0 || fam < 21 || fam > 24) return 0;
    if (rd_u32_le(w + off + 18) > 1048575 || rd_u32_le(w + off + 26) > 1048575) return 0;
    for (uint16_t j = 0; j < i; j++) if (seen_rids[j] == rid) return 0;
    seen_rids[i] = rid;
    off += 33;
  }
  /* Firmware rows: u32 fw_id + u32 radio_id + u8 stage + u32 len + 32B sha + u8 nops + nops*5 */
  if (off + 2 > n) return 0;
  uint16_t nf = rd_u16_le(w + off); off += 2;
  for (uint16_t i = 0; i < nf; i++) {
    if (off + 46 > n) return 0;
    uint32_t fwid = rd_u32_le(w + off);
    uint32_t fwlen = rd_u32_le(w + off + 9);
    if (fwid == 0 || fwlen == 0) return 0;
    uint8_t nops = w[off + 45];
    off += 46;
    if (off + (size_t)nops * 5 > n) return 0;
    off += (size_t)nops * 5;
  }
  /* WLAN rows: u32 prof_id + u32 radio_id + u8 auth + u8 flags + u8 band + u8 slen + ssid */
  if (off + 2 > n) return 0;
  uint16_t nw = rd_u16_le(w + off); off += 2;
  for (uint16_t i = 0; i < nw; i++) {
    if (off + 12 > n) return 0;
    uint8_t slen = w[off + 11];
    if (slen == 0 || slen > 32 || off + 12 + slen > n) return 0;
    off += 12 + slen;
  }
  /* BLE + WPAN counts */
  if (off + 4 > n) return 0;
  uint16_t nb = rd_u16_le(w + off); off += 2;
  uint16_t np = rd_u16_le(w + off); off += 2;
  if (nb != 0 || np != 0) return 0;
  /* WWAN rows: u32 apn_id + u32 radio_id + u8 ifc_id + u8 fam + u8 flags + u16 mcc + u16 mnc + u8 dig + u8 alen + apn + u64 quota */
  if (off + 2 > n) return 0;
  uint16_t nww = rd_u16_le(w + off); off += 2;
  for (uint16_t i = 0; i < nww; i++) {
    if (off + 17 > n) return 0;
    uint8_t alen = w[off + 16];
    if (alen == 0 || alen > 63 || off + 17 + alen + 8 > n) return 0;
    if (rd_u32_le(w + off + 17 + alen + 4) > 1048575) return 0;
    off += 17 + alen + 8;
  }
  /* v2 extension block (WV13..WV16) */
  if (off + 10 > n) return 0;
  uint8_t vf = w[off], mbc = w[off + 1];
  uint16_t pifc = rd_u16_be(w + off + 2), bifc = rd_u16_be(w + off + 4);
  uint8_t ppr = w[off + 6], bpr = w[off + 7];
  uint16_t nre = rd_u16_be(w + off + 8);
  if ((vf & 0xF0) != 0 || mbc < 1 || mbc > 4 || nre != nr) return 0;
  if ((vf & 4) && (pifc == 0 || bifc == 0 || pifc == bifc || ppr >= bpr)) return 0;
  off += 10;
  for (uint16_t i = 0; i < nre; i++) {
    if (off + 6 > n) return 0;
    if (rd_u16_be(w + off) != i || rd_u16_be(w + off + 4) != 0) return 0;
    if ((rd_u16_be(w + off + 2) & 0xFFF0) != 0) return 0;
    off += 6;
  }
  if (off + 2 > n) return 0;
  uint16_t nbe = rd_u16_be(w + off); off += 2;
  if (nbe != nb) return 0;
  if (off + 2 > n) return 0;
  uint16_t nwe = rd_u16_be(w + off); off += 2;
  if (nwe != nw) return 0;
  for (uint16_t i = 0; i < nwe; i++) {
    if (off + 8 > n) return 0;
    if (rd_u16_be(w + off) != i || rd_u16_be(w + off + 6) != 0) return 0;
    off += 8;
  }
  return (off == n) ? (int)n : 0;
}

int main(void) {
  /* 1. 4-slot 40-frag BLE */
  BleV4Pool pool;
  memset(&pool, 0, sizeof(pool));
  for (int s = 0; s < 4; s++) {
    pool.slots[s].phase = 1;
    pool.slots[s].hci_handle = (uint16_t)(100 + s);
    pool.slots[s].handle_epoch = 1;
  }
  uint8_t frags[4][10][32];
  size_t flens[10];
  for (int s = 0; s < 4; s++) {
    uint8_t frame[260];
    frame[0] = 0; frame[1] = 1; frame[2] = 4; frame[3] = 0;
    frame[4] = 11; memset(frame + 5, 65 + s, 255);
    for (int k = 0; k < 10; k++) {
      size_t off = (size_t)k * 27;
      size_t len = (off + 27 <= 260) ? 27 : (260 - off);
      flens[k] = len;
      memcpy(frags[s][k], frame + off, len);
    }
  }
  int64_t acc = 0;
  for (int it = 0; it < 1000; it++) {
    for (int k = 0; k < 10; k++) {
      int pb = (k == 0) ? 2 : 1;
      for (int s = 0; s < 4; s++) {
        int r = ble_v4_acl_rx_slot(&pool, s, (uint16_t)(100 + s), 1, pb, frags[s][k], flens[k]);
        if (r == 256) acc += pool.slots[s].reasm[0] + pool.slots[s].reasm[255];
      }
    }
  }
  uint64_t t0 = now_ns();
  int64_t c_ble = 0;
  for (int it = 0; it < 10000; it++) {
    for (int k = 0; k < 10; k++) {
      int pb = (k == 0) ? 2 : 1;
      for (int s = 0; s < 4; s++) {
        int r = ble_v4_acl_rx_slot(&pool, s, (uint16_t)(100 + s), 1, pb, frags[s][k], flens[k]);
        if (r == 256) c_ble += pool.slots[s].reasm[0] + pool.slots[s].reasm[255];
      }
    }
  }
  uint64_t t1 = now_ns();

  /* 2. WL4-R5 scalar root */
  int64_t c_r5a = 0, c_r5r = 0;
  for (int n = 1000; n > 0; n--) acc += os_wl_v4_failover_route_ok(1,1,1,3, 1+(n&1), 1,0,0,1,1,1,0,0);
  uint64_t t2 = now_ns();
  for (int n = 100000; n > 0; n--) c_r5a += os_wl_v4_failover_route_ok(1,1,1,3, 1+(n&1), 1,0,0,1,1,1,0,0);
  uint64_t t3 = now_ns();
  uint64_t t4 = now_ns();
  for (int n = 100000; n > 0; n--) c_r5r += os_wl_v4_failover_route_ok(1,1,1,2, 1+(n&1), 1,0,0,1,1,1,0,0);
  uint64_t t5 = now_ns();

  /* 3. AOSWL1 v2 encode + structural wire validate (zero CANON_REF memcpy) */
  WlPolicyV2Canon p = {
    .ver=2, .flags=1, .policy_id=9,
    .radio_id={1,2}, .dev_id={101,104}, .gpio_id={201,204}, .family={21,24}, .led_cls={647,417},
    .broker={42,47}, .qual={43,39}, .max_scan={32,8},
    .fw_radio_id=1, .fw_id=1, .fw_mode=1, .fw_max_bytes=524288, .fw_nops=2,
    .fw_op_cmd={1,2}, .fw_op_mode={0,1},
    .wl_prof_id=1, .wl_radio_id=1, .wl_ifc_id=1, .wl_auth=1, .wl_flags=0, .wl_ssid_len=11,
    .wl_ssid="AlienOS-Lab",
    .ww_apn_id=1, .ww_radio_id=2, .ww_ifc_id=2, .ww_fam=10, .ww_flags=0,
    .ww_mcc=310, .ww_mnc=410, .ww_mnc_dig=3, .ww_apn_len=16, .ww_apn="internet.example",
    .ww_quota=104857600ULL,
    .v4_flags=12, .max_ble_conns=1, .pri_prio=10, .bkp_prio=20, .pri_ifc=1, .bkp_ifc=2,
    .r_ext_q={5,0}, .w_ext_auth={4}, .w_ext_owe4={0}, .w_ext_mdid={4660}
  };
  memset(p.fw_sha, 165, 32);
  uint8_t wire[300];
  size_t wlen0 = aoswl1_v2_encode_canon(&p, wire, sizeof(wire));
  if (wlen0 != 243 || memcmp(wire, CANON_REF, 243) != 0) {
    fprintf(stderr, "FATAL: C11 AOSWL1 v2 wire mismatch (len=%zu)\n", wlen0);
    return 1;
  }
  for (int i = 0; i < 500; i++) {
    size_t wl = aoswl1_v2_encode_canon(&p, wire, sizeof(wire));
    bb_mem(wire);
    acc += aoswl1_v2_decode_and_validate(wire, wl);
  }
  uint64_t t6 = now_ns();
  int64_t c_v2 = 0;
  for (int i = 0; i < 5000; i++) {
    size_t wl = aoswl1_v2_encode_canon(&p, wire, sizeof(wire));
    bb_mem(wire);
    c_v2 += aoswl1_v2_decode_and_validate(wire, wl);
  }
  uint64_t t7 = now_ns();
  (void)acc;
  printf("{\"ble_4slot_40frag_ns\":%.2f,\"ble_checksum\":%lld,"
         "\"wl4_r5_accept_ns\":%.2f,\"wl4_r5_accept_chk\":%lld,"
         "\"wl4_r5_reject_ns\":%.2f,\"wl4_r5_reject_chk\":%lld,"
         "\"aoswl1_v2_codec_validate_ns\":%.2f,\"aoswl1_v2_checksum\":%lld}\n",
         (double)(t1 - t0) / 10000.0, (long long)c_ble,
         (double)(t3 - t2) / 100000.0, (long long)c_r5a,
         (double)(t5 - t4) / 100000.0, (long long)c_r5r,
         (double)(t7 - t6) / 5000.0, (long long)c_v2);
  return 0;
}
