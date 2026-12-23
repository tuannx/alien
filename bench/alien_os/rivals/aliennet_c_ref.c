/* bench/alien_os/rivals/aliennet_c_ref.c -- Honest C11 (-O3 -march=native) matched reference baselines
 * for all 9 Section 12 benchmarks in bench/alien_os/aliennet_bench.aln.
 *
 * Every benchmark executes the full semantics and produces the exact same checksum as Alien:
 *   1. os_net_zone_v4           (402,000 iters, chk=603000)   [4-entry runtime IPv4 table]
 *   2. os_net_zone_v6           (402,000 iters, chk=301500)   [4-entry runtime IPv6 table]
 *   3. os_net_tx_chunk_ok       (201,000 iters, chk=201000)   [27-word 216 B runtime tuple]
 *   4. os_net_dial_allowed_core (201,000 iters, chk=201000)   [36-word 288 B runtime tuple]
 *   5. os_net_url_parse          (50,500 iters, chk=50500)    [RFC 3986 parse + canonicalize]
 *   6. os_net_policy_validate    (50,500 iters, chk=50500)    [364 B canonical AOSN1 v3 wire V1..V14]
 *   7. l2l3_eth_build_pad_a33    (50,500 iters, chk=3030000)  [50->60 B in-place Ethernet II build+pad]
 *   8. os_net_http1_resp_feed    (50,500 iters, chk=1363500)  [HTTP/1.1 status + headers + body feed]
 *   9. net_broker_admit_s0_s1    (10,100 iters, chk=10100)    [O(1) hash-map S0+S1 broker admission]
 *
 * Anti-hoisting: runtime-initialized tables + compiler memory barriers (matching Alien S2 / -O2).
 * Zero artificial handicaps (-O3 -march=native, normal inlining inside each benchmark function).
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <time.h>

#define MAX_ID ((int64_t)4503599627370495LL)
#define MAX_CHUNK 65536LL

static inline uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static inline void bb_mem(void *p) { __asm__ volatile("" : : "r"(p) : "memory"); }
static inline void bb_i64(int64_t v) { __asm__ volatile("" : : "r"(v) : "memory"); }
static inline uint16_t rd16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
static inline uint32_t rd32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static int cmp_double(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da < db) ? -1 : (da > db);
}

/* --- 1. IPv4 zone classifier (matches lib/os/net_access.aln os-net-zone-v4) --- */
__attribute__((noinline))
int64_t os_net_zone_v4(int64_t a, int64_t b, int64_t c, int64_t d) {
  if (((uint64_t)(a | b | c | d)) >> 8) return 0;
  if (a == 0 || a >= 224) return 0;
  if (a == 127) return 1;
  if (a == 10) return 2;
  if (a == 100) {
    if (b == 100 && c == 100 && d == 200) return 0;
    return (b >= 64 && b <= 127) ? 2 : 3;
  }
  if (a == 168 && b == 63 && c == 129 && d == 16) return 0;
  if (a == 169 && b == 254) return 0;
  if (a == 172 && b >= 16 && b <= 31) return 2;
  if (a == 192) {
    if (b == 168) return 2;
    if ((b == 0 && (c == 0 || c == 2)) || (b == 31 && c == 196) || (b == 52 && c == 193) ||
        (b == 88 && c == 99) || (b == 175 && c == 48)) return 0;
    return 3;
  }
  if (a == 198 && ((b >= 18 && b <= 19) || (b == 51 && c == 100))) return 0;
  if (a == 203 && b == 0 && c == 113) return 0;
  return 3;
}

/* --- 2. IPv6 zone classifier (matches lib/os/net_access.aln os-net-zone-v6) --- */
__attribute__((noinline))
int64_t os_net_zone_v6_words(uint64_t w0, uint64_t w1) {
  uint64_t h0 = w0 & 0xffffULL;
  if ((uint64_t)(h0 - 8192ULL) <= 8191ULL) {
    uint64_t h1 = (w0 >> 16) & 0xffffULL;
    if ((h0 == 8193 && (h1 < 512 || h1 == 3512)) || h0 == 8194 || (h0 == 16383 && h1 < 4096)) return 0;
    return 3;
  }
  if ((uint64_t)(h0 - 64512ULL) <= 511ULL) {
    uint64_t h1 = (w0 >> 16) & 0xffffULL;
    if (((h0 == 64768 && h1 == 3778) || (h0 == 64800 && h1 == 206)) &&
        (w0 >> 32) == 0 && (w1 & 0x0000ffffffffffffULL) == 0 && (w1 >> 48) == 596) return 0;
    return 2;
  }
  if (w0 == 0) {
    if ((w1 & 0xffffffffULL) == 0) return ((w1 >> 32) == 65536ULL) ? 1 : 0;
    if ((w1 & 0xffffffffULL) == 0xffff0000ULL) {
      return os_net_zone_v4((w1 >> 40) & 255, (w1 >> 32) & 255, (w1 >> 56) & 255, (w1 >> 48) & 255);
    }
    return 0;
  }
  if (w0 == 4288348260ULL && (w1 & 0xffffffffULL) == 0) {
    return os_net_zone_v4((w1 >> 40) & 255, (w1 >> 32) & 255, (w1 >> 56) & 255, (w1 >> 48) & 255) == 3 ? 3 : 0;
  }
  return 0;
}

/* --- 3. TX chunk admission (matches lib/os/net_access.aln os-net-tx-chunk-ok, 216 B tuple) --- */
static inline int valid_id(int64_t v) { return v >= 1 && v <= MAX_ID; }
static inline int lease_ok(int64_t now, int64_t exp) {
  return now >= 0 && now <= MAX_ID && exp >= 0 && exp <= MAX_ID && (exp == 0 || (now >= 1 && now <= exp));
}
static inline int prov_ok(int64_t hwm, int64_t fhwm, int64_t sinks, int64_t s) {
  return hwm >= 0 && hwm <= 2 && fhwm >= 0 && fhwm <= 1 && sinks >= 0 && sinks <= 63 &&
         (s == 8 || s == 16) && !(hwm == 2 && s == 16) && ((sinks & s) == s);
}

__attribute__((noinline))
int64_t os_net_tx_chunk_ok_buf(const uint64_t *f, size_t nbytes) {
  if (nbytes < 216) return 0;
  int64_t conn_live = (int64_t)f[0], so = (int64_t)f[1], sa = (int64_t)f[2];
  int64_t c_id = (int64_t)f[3], h_cid = (int64_t)f[4], c_boot = (int64_t)f[5], cur_boot = (int64_t)f[6];
  int64_t c_dom = (int64_t)f[7], d_dom = (int64_t)f[8], c_gen = (int64_t)f[9], d_gen = (int64_t)f[10];
  int64_t c_nep = (int64_t)f[11], cur_nep = (int64_t)f[12], c_sep = (int64_t)f[13], s_sep = (int64_t)f[14];
  int64_t s_act = (int64_t)f[15], s_anc = (int64_t)f[16], now = (int64_t)f[17], s_lease = (int64_t)f[18];
  int64_t quar = (int64_t)f[19], d_hwm = (int64_t)f[20], d_fhwm = (int64_t)f[21], d_sinks = (int64_t)f[22];
  int64_t s_sink = (int64_t)f[23], bsent = (int64_t)f[24], clen = (int64_t)f[25], maxb = (int64_t)f[26];
  if (conn_live != 1 || (so != 0 && so != 1) || (sa != 0 && sa != 1) || !(so || sa)) return 0;
  if (!valid_id(c_id) || c_id != h_cid || !valid_id(c_boot) || c_boot != cur_boot) return 0;
  if (!valid_id(c_dom) || c_dom != d_dom || !valid_id(c_gen) || c_gen != d_gen) return 0;
  if (!valid_id(c_nep) || c_nep != cur_nep || !valid_id(c_sep) || c_sep != s_sep) return 0;
  if (s_act != 1 || s_anc != 1 || quar != 0 || !lease_ok(now, s_lease)) return 0;
  if (!prov_ok(d_hwm, d_fhwm, d_sinks, s_sink)) return 0;
  if (bsent < 0 || maxb < 0 || maxb > MAX_ID || bsent > maxb || clen < 1 || clen > MAX_CHUNK || clen > maxb - bsent) return 0;
  return 1;
}

/* --- 4. Dial admission core (matches lib/os/net_access.aln os-net-dial-allowed-core, 288 B tuple) --- */
__attribute__((noinline))
int64_t os_net_dial_allowed_buf(const uint64_t *f, size_t nbytes) {
  if (nbytes < 288) return 0;
  int64_t active = (int64_t)f[0], anc = (int64_t)f[1], c_boot = (int64_t)f[2], cur_boot = (int64_t)f[3];
  int64_t o_dom = (int64_t)f[4], d_dom = (int64_t)f[5], o_gen = (int64_t)f[6], d_gen = (int64_t)f[7];
  int64_t c_nep = (int64_t)f[8], cur_nep = (int64_t)f[9], h_ep = (int64_t)f[10], s_ep = (int64_t)f[11];
  int64_t now = (int64_t)f[12], lease_exp = (int64_t)f[13], quar = (int64_t)f[14];
  int64_t d_untr = (int64_t)f[15], d_hwm = (int64_t)f[16], d_fhwm = (int64_t)f[17], d_sinks = (int64_t)f[18];
  int64_t c_kind = (int64_t)f[19], c_ops = (int64_t)f[20], c_flags = (int64_t)f[21], c_sinks = (int64_t)f[22];
  int64_t c_zones = (int64_t)f[23], c_schemes = (int64_t)f[24], c_tls = (int64_t)f[25];
  int64_t c_pmin = (int64_t)f[26], c_pmax = (int64_t)f[27], r_op = (int64_t)f[28], r_scheme = (int64_t)f[29];
  int64_t r_port = (int64_t)f[30], r_zone = (int64_t)f[31], hmatch = (int64_t)f[32], hip = (int64_t)f[33];
  int64_t lo_en = (int64_t)f[34], croom = (int64_t)f[35];
  if (active != 1 || anc != 1 || quar != 0) return 0;
  if (!valid_id(c_boot) || c_boot != cur_boot || !valid_id(o_dom) || o_dom != d_dom ||
      !valid_id(o_gen) || o_gen != d_gen || !valid_id(c_nep) || c_nep != cur_nep ||
      !valid_id(h_ep) || h_ep != s_ep || !lease_ok(now, lease_exp) || !valid_id(croom)) return 0;
  if ((d_untr != 0 && d_untr != 1) || c_kind != 0 || c_ops < 1 || c_ops > 3 ||
      (r_op != 1 && r_op != 2) || (c_ops & r_op) != r_op || c_flags < 0 || c_flags > 7 || (c_flags & 2)) return 0;
  if (d_untr && ((c_flags & 4) != 4 || r_op != 1)) return 0;
  if (c_sinks < 1 || c_sinks > 63 || (c_sinks & 39)) return 0;
  if (r_scheme < 1 || r_scheme > 32 || (r_scheme & (r_scheme - 1)) != 0) return 0;
  if (c_schemes < 1 || c_schemes > 63 || c_tls < 0 || c_tls > 3) return 0;
  if ((c_schemes & (c_tls == 0 ? 7 : 56)) != 0 || (c_schemes & r_scheme) != r_scheme) return 0;
  if (c_pmin < 1 || c_pmin > r_port || r_port > c_pmax || c_pmax > 65535) return 0;
  if (hmatch != 1 || (hip != 0 && hip != 1) || (hip && c_tls != 0 && c_tls != 3)) return 0;
  if (r_zone < 1 || r_zone > 3 || c_zones < 0 || c_zones > 7 || (lo_en != 0 && lo_en != 1)) return 0;
  int64_t zb = 1LL << (r_zone - 1), zs = (r_zone == 1) ? 8 : 16;
  if ((c_zones & zb) != zb) return 0;
  if (r_zone == 1 && (!lo_en || d_untr)) return 0;
  if (r_zone == 2 && d_untr) return 0;
  if (r_scheme >= 8 && r_zone == 3) return 0;
  if (d_untr && (r_zone != 3 || c_tls < 1)) return 0;
  if ((c_sinks & zs) != zs || !prov_ok(d_hwm, d_fhwm, d_sinks, zs)) return 0;
  return 1;
}

static int64_t os_net_resolve_allowed_core(
    int64_t active, int64_t anc, int64_t c_boot, int64_t cur_boot,
    int64_t o_dom, int64_t d_dom, int64_t o_gen, int64_t d_gen,
    int64_t c_nep, int64_t cur_nep, int64_t h_ep, int64_t s_ep,
    int64_t now, int64_t lease_exp, int64_t quar, int64_t d_untr,
    int64_t d_hwm, int64_t d_fhwm, int64_t d_sinks, int64_t c_kind,
    int64_t c_ops, int64_t c_flags, int64_t c_sinks, int64_t c_schemes,
    int64_t c_tls, int64_t c_pmin, int64_t c_pmax, int64_t r_op,
    int64_t r_scheme, int64_t r_port, int64_t hmatch, int64_t hip,
    int64_t has_res, int64_t croom) {
  if (active != 1 || anc != 1 || quar != 0 || has_res != 1 || hip != 0) return 0;
  if (!valid_id(c_boot) || c_boot != cur_boot || !valid_id(o_dom) || o_dom != d_dom ||
      !valid_id(o_gen) || o_gen != d_gen || !valid_id(c_nep) || c_nep != cur_nep ||
      !valid_id(h_ep) || h_ep != s_ep || !lease_ok(now, lease_exp) || !valid_id(croom)) return 0;
  if ((d_untr != 0 && d_untr != 1) || c_kind != 0 || c_ops < 1 || c_ops > 3 ||
      (r_op != 1 && r_op != 2) || (c_ops & r_op) != r_op || c_flags < 0 || c_flags > 7 || (c_flags & 2)) return 0;
  if (d_untr && ((c_flags & 4) != 4 || r_op != 1)) return 0;
  if (c_sinks < 1 || c_sinks > 63 || (c_sinks & 39)) return 0;
  if (r_scheme < 1 || r_scheme > 32 || (r_scheme & (r_scheme - 1)) != 0) return 0;
  if (c_schemes < 1 || c_schemes > 63 || c_tls < 0 || c_tls > 3) return 0;
  if ((c_schemes & (c_tls == 0 ? 7 : 56)) != 0 || (c_schemes & r_scheme) != r_scheme) return 0;
  if (c_pmin < 1 || c_pmin > r_port || r_port > c_pmax || c_pmax > 65535 || hmatch != 1) return 0;
  if (d_untr && c_tls < 1) return 0;
  if ((c_sinks & 16) != 16 || !prov_ok(d_hwm, d_fhwm, d_sinks, 16)) return 0;
  return 1;
}

/* --- 5. RFC 3986 URL parser (matches lib/os/net_url.aln os-net-url-parse) --- */
typedef struct {
  int scheme_bit, host_ip, port;
  char *scheme, *host, *path, *query, *target, *canon;
} ParsedUrl;
static void parsed_url_free(ParsedUrl *u) {
  free(u->scheme); free(u->host); free(u->path); free(u->query); free(u->target); free(u->canon);
}
static inline int is_pchar(unsigned char c) {
  if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) return 1;
  switch (c) {
    case '-': case '.': case '_': case '~': case '!': case '$': case '&': case '\'':
    case '(': case ')': case '*': case '+': case ',': case ';': case '=': case ':': case '@': return 1;
    default: return 0;
  }
}
static inline char *dup_slice(const char *s, size_t a, size_t b) {
  size_t n = b - a;
  char *p = (char *)malloc(n + 1);
  if (n) memcpy(p, s + a, n);
  p[n] = 0;
  return p;
}
static int canon_dns_p(const char *s, size_t n) {
  if (n == 0 || n > 253) return 0;
  size_t lbl = 0; int last_dash = 0;
  for (size_t i = 0; i < n; i++) {
    unsigned char c = (unsigned char)s[i];
    if (c == '.') { if (lbl == 0 || last_dash) return 0; lbl = 0; last_dash = 0; }
    else if (c == '-') { if (lbl == 0) return 0; last_dash = 1; if (++lbl > 63) return 0; }
    else if ((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')) { last_dash = 0; if (++lbl > 63) return 0; }
    else return 0;
  }
  return lbl > 0 && !last_dash;
}
static int special_use_name_p(const char *h, size_t n) {
  if (n == 9 && memcmp(h, "localhost", 9) == 0) return 1;
  if (n >= 10 && memcmp(h + n - 10, ".localhost", 10) == 0) return 1;
  if (n >= 6 && memcmp(h + n - 6, ".local", 6) == 0) return 1;
  if (n >= 5 && memcmp(h + n - 5, ".arpa", 5) == 0) return 1;
  if (n >= 6 && memcmp(h + n - 6, ".onion", 6) == 0) return 1;
  return 0;
}
static int url_parse(const char *raw, size_t n, ParsedUrl *out) {
  if (n < 5 || n > 8192) return 0;
  size_t eff_n = n;
  for (size_t i = 0; i < n; i++) {
    unsigned char c = (unsigned char)raw[i];
    if (c <= 32 || c >= 127) return 0;
    if (c == '#' && eff_n == n) eff_n = i;
  }
  n = eff_n;
  const char *sep = strstr(raw, "://");
  if (!sep || (size_t)(sep - raw) + 3 > n) return 0;
  size_t slen = (size_t)(sep - raw);
  int sbit = 0, def_port = 0;
  if (slen == 5 && memcmp(raw, "https", 5) == 0) { sbit = 1; def_port = 443; }
  else if (slen == 4 && memcmp(raw, "http", 4) == 0) { sbit = 8; def_port = 80; }
  else if (slen == 3 && memcmp(raw, "wss", 3) == 0) { sbit = 2; def_port = 443; }
  else if (slen == 4 && memcmp(raw, "alnr", 4) == 0) { sbit = 4; def_port = 443; }
  else if (slen == 3 && memcmp(raw, "tcp", 3) == 0) { sbit = 16; def_port = 0; }
  else if (slen == 3 && memcmp(raw, "udp", 3) == 0) { sbit = 32; def_port = 0; }
  else return 0;
  size_t auth_s = slen + 3, auth_e = auth_s;
  while (auth_e < n && raw[auth_e] != '/' && raw[auth_e] != '?') { if (raw[auth_e] == '@') return 0; auth_e++; }
  if (auth_e == auth_s) return 0;
  const char *colon = (const char *)memchr(raw + auth_s, ':', auth_e - auth_s);
  size_t host_e = colon ? (size_t)(colon - raw) : auth_e;
  int port = def_port;
  if (colon) {
    size_t ps = host_e + 1;
    if (ps >= auth_e || auth_e - ps > 5) return 0;
    if (auth_e - ps > 1 && raw[ps] == '0') return 0;
    int p = 0;
    for (size_t i = ps; i < auth_e; i++) {
      if (raw[i] < '0' || raw[i] > '9') return 0;
      p = p * 10 + (raw[i] - '0');
    }
    if (p < 1 || p > 65535) return 0;
    port = p;
  }
  if (port < 1 || !canon_dns_p(raw + auth_s, host_e - auth_s)) return 0;
  size_t path_s = auth_e, q_s = n;
  const char *qm = (const char *)memchr(raw + path_s, '?', n - path_s);
  size_t path_e = qm ? (size_t)(qm - raw) : n;
  if (qm) q_s = path_e + 1;
  if (path_e > path_s) {
    if (raw[path_s] != '/') return 0;
    for (size_t i = path_s + 1; i < path_e; i++)
      if (raw[i] != '/' && !is_pchar((unsigned char)raw[i])) return 0;
  }
  if (qm) {
    for (size_t i = q_s; i < n; i++)
      if (raw[i] != '/' && raw[i] != '?' && !is_pchar((unsigned char)raw[i])) return 0;
  }
  out->scheme_bit = sbit; out->host_ip = 0; out->port = port;
  out->scheme = dup_slice(raw, 0, slen);
  out->host = dup_slice(raw, auth_s, host_e);
  out->path = (path_e > path_s) ? dup_slice(raw, path_s, path_e) : dup_slice("/", 0, 1);
  out->query = qm ? dup_slice(raw, q_s, n) : dup_slice("", 0, 0);
  size_t plen = strlen(out->path), qlen = strlen(out->query);
  out->target = (char *)malloc(plen + (qm ? 1 + qlen : 0) + 1);
  memcpy(out->target, out->path, plen);
  if (qm) { out->target[plen] = '?'; memcpy(out->target + plen + 1, out->query, qlen); out->target[plen + 1 + qlen] = 0; }
  else out->target[plen] = 0;
  size_t tlen = strlen(out->target), hlen = host_e - auth_s;
  out->canon = (char *)malloc(slen + 3 + hlen + 7 + tlen + 1);
  int off = sprintf(out->canon, "%s://%s", out->scheme, out->host);
  if (port != def_port) off += sprintf(out->canon + off, ":%d", port);
  memcpy(out->canon + off, out->target, tlen + 1);
  return 1;
}

/* --- 6. Canonical 364 B AOSN1 v3 binary wire policy validator (matches os_net_policy_validate_s2) --- */
static int dns_ok_wire(const uint8_t *w, size_t off, size_t n, size_t wlen) {
  if (n < 1 || n > 253 || off > wlen || n > wlen - off) return 0;
  size_t lbl = 0, lstart = off, dots = 0; int last_dash = 0, all_dig = 1;
  for (size_t i = 0; i < n; i++) {
    uint8_t c = w[off + i];
    if (c == '.') { if (lbl == 0 || last_dash) return 0; lbl = 0; last_dash = 0; all_dig = 1; lstart = off + i + 1; dots++; }
    else if (c == '-') { if (lbl == 0) return 0; last_dash = 1; all_dig = 0; if (++lbl > 63) return 0; }
    else if (c >= 'a' && c <= 'z') { last_dash = 0; all_dig = 0; if (++lbl > 63) return 0; }
    else if (c >= '0' && c <= '9') { last_dash = 0; if (++lbl > 63) return 0; }
    else return 0;
  }
  if (dots == 0 || lbl == 0 || last_dash || all_dig) return 0;
  if (lbl >= 2 && w[lstart] == '0' && w[lstart + 1] == 'x') return 0;
  if ((lbl == 3 && memcmp(w + lstart, "alt", 3) == 0) ||
      (lbl == 4 && memcmp(w + lstart, "arpa", 4) == 0) ||
      (lbl == 5 && memcmp(w + lstart, "local", 5) == 0) ||
      (lbl == 5 && memcmp(w + lstart, "onion", 5) == 0) ||
      (lbl == 7 && memcmp(w + lstart, "invalid", 7) == 0) ||
      (lbl == 8 && memcmp(w + lstart, "internal", 8) == 0) ||
      (lbl == 9 && memcmp(w + lstart, "localhost", 9) == 0) ||
      (lbl == 11 && memcmp(w + lstart, "localdomain", 11) == 0) ||
      (n == 23 && memcmp(w + off, "localhost6.localdomain6", 23) == 0)) return 0;
  return 1;
}
static inline int is_hex_byte(uint8_t c) {
  return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f');
}
static int path_ok_wire(const uint8_t *w, size_t off, size_t n, size_t maxl, size_t wlen) {
  if (n < 1 || n > maxl || off > wlen || n > wlen - off || w[off] != '/') return 0;
  if (n >= 2 && w[off + 1] == '/') return 0;
  size_t seg_len = 0, seg_dots = 0;
  for (size_t i = 1; i < n; i++) {
    uint8_t c = w[off + i];
    if (c == '/') {
      if (seg_len == seg_dots && (seg_len == 1 || seg_len == 2)) return 0;
      seg_len = 0; seg_dots = 0;
    } else if (c == '%') {
      if (i + 2 >= n || !is_hex_byte(w[off + i + 1]) || !is_hex_byte(w[off + i + 2])) return 0;
      if (w[off + i + 1] == '2' && (w[off + i + 2] == 'e' || w[off + i + 2] == 'E')) seg_dots++;
      seg_len++; i += 2;
    } else {
      if (c < 33 || c > 126 || c=='"' || c=='#' || c=='<' || c=='>' || c=='?' || c=='[' || c==']' ||
          c=='\\' || c=='^' || c=='`' || c=='{' || c=='|' || c=='}') return 0;
      seg_len++;
      if (c == '.') seg_dots++;
    }
  }
  return !(seg_len == seg_dots && (seg_len == 1 || seg_len == 2));
}
__attribute__((noinline))
int64_t policy_validate_wire_c(const uint8_t *w, size_t wlen) {
  if (wlen < 89 || wlen > 65536 || memcmp(w, "AOSN1POL", 8) != 0) return 0;
  uint16_t ver = rd16(w + 8); uint8_t prof = w[10], back = w[11], gf = w[12];
  uint16_t dc = rd16(w + 77), ic = rd16(w + 79), rc = rd16(w + 81), pc = rd16(w + 83), hc = rd16(w + 85), gc = rd16(w + 87);
  if (ver != 3 || dc > 14 || ic > 1 || rc > 8 || pc > 16 || hc > 256 || gc > 256) return 0;
  int pair_ok = (prof == 3 && (back == 1 || back == 2 || back == 4)) || (prof == 0 && back == 0) ||
                (prof == 1 && back == 1) || (prof == 2 && back == 1) || (prof == 4 && back == 3) || (prof == 5 && back == 1);
  if (!pair_ok || (back == 2 && ic != 0) || ((back == 1 || back == 4) && ic != 1)) return 0;
  if ((gf & 1) || ((gf & 48) && back != 2) || ((gf & 4) && (back == 2 || back == 3))) return 0;
  uint64_t ca_nz = rd64(w + 45) | rd64(w + 53) | rd64(w + 61) | rd64(w + 69);
  int ca_zero = (ca_nz == 0);
  if (prof == 0 && (gf != 0 || !ca_zero || (dc + ic + rc + pc + hc + gc) != 0)) return 0;
  size_t off = 89;
  uint64_t dom_recv = (prof != 0) ? 6ULL : 0ULL, dom_untr = 0, res_mask = 0, res_lan = 0, pin_mask = 0, res_psid_need = 0;
  int64_t prev = 0;
  for (uint16_t i = 0; i < dc; i++) {
    if (off + 10 > wlen) return 0;
    int64_t did = (int64_t)rd64(w + off); uint8_t untr = w[off + 8], recv = w[off + 9];
    if (did <= prev || did < 1 || did > 13 || untr > 1 || recv > 1) return 0;
    if ((back == 3 && untr) || (prof != 0 && did <= 2 && (untr || !recv))) return 0;
    if (recv) dom_recv |= (1ULL << did);
    if (untr) dom_untr |= (1ULL << did);
    prev = did; off += 10;
  }
  prev = 0;
  for (uint16_t i = 0; i < ic; i++) {
    if (off + 13 > wlen) return 0;
    uint8_t iid = w[off], lk = w[off + 1], plen = w[off + 6];
    uint32_t gw = rd32(w + off + 7); uint16_t mtu = rd16(w + off + 11);
    if ((int64_t)iid <= prev || iid < 1 || iid > 8 || lk != 1 || plen < 8 || plen > 30 || gw != 0 || mtu < 576 || mtu > 1500) return 0;
    uint32_t abe = ((uint32_t)w[off+2] << 24) | ((uint32_t)w[off+3] << 16) | ((uint32_t)w[off+4] << 8) | (uint32_t)w[off+5];
    uint32_t hmask = (1U << (32 - plen)) - 1U;
    uint32_t hpart = abe & hmask;
    if (hpart == 0 || hpart == hmask || os_net_zone_v4(w[off+2], w[off+3], w[off+4], w[off+5]) <= 1) return 0;
    prev = iid; off += 13;
  }
  prev = 0;
  for (uint16_t i = 0; i < rc; i++) {
    if (off + 13 > wlen) return 0;
    uint32_t rid = rd32(w + off), psid = rd32(w + off + 7);
    uint8_t mode = w[off + 4], tls = w[off + 5], kex = w[off + 6];
    uint16_t hlen = rd16(w + off + 11);
    if ((int64_t)rid <= prev || rid < 1 || (mode != 1 && mode != 2) || tls > 3 || kex > 1 ||
        (mode == 1 && back != 2) || (mode == 2 && back != 1 && back != 4) ||
        (mode == 1 && tls == 0) || (tls == 0 && kex != 0) ||
        ((tls == 1 || tls == 2) && ca_zero) || ((tls == 0 || tls == 1) && psid != 0) ||
        ((tls == 2 || tls == 3) && psid == 0)) return 0;
    if (tls == 2 || tls == 3) { if (psid > 62) return 0; res_psid_need |= (1ULL << psid); }
    if (!dns_ok_wire(w, off + 13, hlen, wlen)) return 0;
    size_t poff = off + 13 + hlen;
    if (poff + 4 > wlen) return 0;
    uint16_t port = rd16(w + poff), plen = rd16(w + poff + 2);
    size_t aoff = poff + 4 + plen;
    if (port < 1 || aoff + 1 > wlen) return 0;
    if (mode == 1) { if (!path_ok_wire(w, poff + 4, plen, 1024, wlen) || 167 + plen + hlen + (port == 443 ? 0 : 6) > 1024) return 0; }
    else if (plen != 0 || port != 53 || tls != 0) return 0;
    uint8_t ac = w[aoff]; if (ac < 1 || ac > 4) return 0;
    size_t cur = aoff + 1; int hlan = 0;
    for (uint8_t j = 0; j < ac; j++) {
      if (cur + 5 > wlen || w[cur] != 4) return 0;
      int64_t z = os_net_zone_v4(w[cur+1], w[cur+2], w[cur+3], w[cur+4]);
      if ((back == 2 && z == 1) || (mode == 1 && z != 2 && z != 3) || (mode == 2 && z != 2)) return 0;
      if (z == 2) hlan = 1;
      cur += 5;
    }
    if (rid > 62) return 0;
    res_mask |= (1ULL << rid); if (hlan) res_lan |= (1ULL << rid);
    prev = rid; off = cur;
  }
  prev = 0;
  for (uint16_t i = 0; i < pc; i++) {
    if (off + 5 > wlen) return 0;
    uint32_t pid = rd32(w + off); uint8_t pcnt = w[off + 4];
    if ((int64_t)pid <= prev || pid < 1 || pid > 62 || pcnt < 1 || pcnt > 8) return 0;
    size_t pend = off + 5 + ((size_t)pcnt << 5);
    if (pend > wlen) return 0;
    for (uint8_t j = 1; j < pcnt; j++) {
      if (memcmp(w + off + 5 + ((size_t)(j - 1) << 5), w + off + 5 + ((size_t)j << 5), 32) >= 0) return 0;
    }
    pin_mask |= (1ULL << pid);
    prev = pid; off = pend;
  }
  if ((res_psid_need & pin_mask) != res_psid_need) return 0;
  size_t ph_off = 0, ph_len = 0; int have_ph = 0;
  for (uint16_t hi = 0; hi < hc; hi++) {
    if (off + 2 > wlen) return 0;
    uint16_t hlen = rd16(w + off); size_t hoff = off + 2;
    if (!dns_ok_wire(w, hoff, hlen, wlen)) return 0;
    if (have_ph) {
      size_t ml = ph_len < hlen ? ph_len : hlen;
      int cmp = memcmp(w + ph_off, w + hoff, ml);
      if (cmp == 0) cmp = (ph_len < hlen) ? -1 : (ph_len > hlen ? 1 : 0);
      if (cmp >= 0) return 0;
    }
    size_t aoff = hoff + hlen;
    if (aoff + 1 > wlen) return 0;
    uint8_t ac = w[aoff]; if (ac < 1 || ac > 4) return 0;
    size_t cur = aoff + 1;
    for (uint8_t j = 0; j < ac; j++) {
      if (cur + 5 > wlen || w[cur] != 4) return 0;
      if (os_net_zone_v4(w[cur+1], w[cur+2], w[cur+3], w[cur+4]) <= 1) return 0;
      cur += 5;
    }
    ph_off = hoff; ph_len = hlen; have_ph = 1; off = cur;
  }
  int64_t pdom = -1, pgid = 0, dcnt = 0, icnt = 0;
  for (uint16_t gi = 0; gi < gc; gi++) {
    if (off + 59 > wlen) return 0;
    int64_t did = (int64_t)rd64(w + off); uint32_t gid = rd32(w + off + 8);
    uint8_t ck = w[off+12], ops = w[off+13], sinks = w[off+14], zones = w[off+15], schemes = w[off+16];
    uint8_t tls = w[off+17], kex = w[off+18]; uint32_t psid = rd32(w+off+19), rid = rd32(w+off+23);
    uint8_t meta = w[off+27], flags = w[off+28]; uint16_t pmin = rd16(w+off+29), pmax = rd16(w+off+31), conns = rd16(w+off+33);
    uint8_t redir = w[off+35]; uint64_t reqb = rd64(w+off+36), respb = rd64(w+off+44);
    uint8_t icls = w[off+52], isinks = w[off+53], fmeth = w[off+54]; uint16_t fplen = rd16(w+off+55);
    if (did < pdom || (did == pdom && (int64_t)gid <= pgid)) return 0;
    dcnt = (did == pdom) ? dcnt + 1 : 1;
    if (did == 2) icnt++;
    if (did < 1 || did > 13 || did == 1 || icnt > 1 || dcnt > 96 || !(dom_recv & (1ULL << did))) return 0;
    int untr = (dom_untr & (1ULL << did)) != 0, is_flow = (ops & 2) != 0;
    uint8_t tmask = (tls == 0) ? 7 : 56;
    if (gid < 1 || ck != 0 || ops < 1 || ops > 3 || sinks != 16 || zones < 1 || zones > 7 || (zones & 1) ||
        schemes < 1 || schemes > 63 || tls > 3 || kex > 1 || (schemes & tmask) || meta > 3 || (flags & 3) ||
        (!untr && flags != 0) || (untr && (flags != 4 || meta != 0 || ops != 1 || zones != 4 || tls < 1)) ||
        pmin < 1 || pmin > pmax || conns < 1 || redir > 5 || ((reqb | respb) >> 52) ||
        ((schemes & 9) && respb > 67108864ULL) || icls > 3 || isinks > 63 ||
        (back == 2 && (schemes & 32)) || ((schemes & 56) && (!(gf & 2) || (zones & 4))) ||
        ((tls == 2 || tls == 3) && (psid == 0 || psid > 62 || !(pin_mask & (1ULL << psid)))) ||
        ((tls == 0 || tls == 1) && psid != 0) || ((tls == 1 || tls == 2) && back != 3 && ca_zero) ||
        (tls == 0 && kex != 0) || (rid != 0 && (rid > 62 || !(res_mask & (1ULL << rid)))) ||
        (rid != 0 && (res_lan & (1ULL << rid)) && !(zones & 2))) return 0;
    size_t hpoff0 = off + 57 + fplen;
    if (hpoff0 + 2 > wlen) return 0;
    uint16_t hplen = rd16(w + hpoff0); size_t hpoff = hpoff0 + 2;
    if (hpoff + hplen > wlen) return 0;
    int is_star = (hplen == 1 && w[hpoff] == '*');
    if (is_star) { if (untr || zones != 4) return 0; }
    else if (!dns_ok_wire(w, hpoff, hplen, wlen)) return 0;
    if (is_flow) {
      if ((fmeth != 1 && fmeth != 2) || !path_ok_wire(w, off + 57, fplen, 1024, wlen) ||
          schemes != 1 || zones != 4 || redir != 0 || is_star || pmin != pmax) return 0;
    } else if (fmeth != 0 || fplen != 0) return 0;
    pdom = did; pgid = gid; off = hpoff + hplen;
  }
  return off == wlen;
}

/* --- 7. In-place Ethernet II build + zero-pad (50->60 B, matches l2l3_eth_build_pad_s2) --- */
__attribute__((noinline))
int64_t l2l3_eth_build_pad_c(const uint8_t *in_buf, size_t in_len, size_t plen, uint8_t *out, size_t out_len) {
  size_t total = 14 + plen;
  size_t olen = total < 60 ? 60 : total;
  if (total > 1514 || in_len < 16 + plen || out_len < olen) return 0;
  memcpy(out, in_buf, 12);
  uint16_t et = rd16(in_buf + 12);
  out[12] = (uint8_t)(et >> 8);
  out[13] = (uint8_t)(et & 0xff);
  memcpy(out + 14, in_buf + 16, plen);
  if (total < 60) memset(out + total, 0, 60 - total);
  return (int64_t)olen;
}

/* --- 8. HTTP/1.1 response feed (matches lib/os/net_http1.aln os-net-http1-resp-feed) --- */
static inline int is_tchar(unsigned char c) {
  if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) return 1;
  switch (c) {
    case '!': case '#': case '$': case '%': case '&': case '\'': case '*': case '+':
    case '-': case '.': case '^': case '_': case '`': case '|': case '~': return 1;
    default: return 0;
  }
}
typedef struct { char *k, *v; } HdrPair;
typedef struct { int status; HdrPair *hdrs; size_t nhdrs; char *body; size_t body_len; } Http1RespOut;
static void http1_resp_free(Http1RespOut *o) {
  for (size_t i = 0; i < o->nhdrs; i++) { free(o->hdrs[i].k); free(o->hdrs[i].v); }
  free(o->hdrs); free(o->body);
}
static int http1_resp_feed(const char *raw, size_t n, size_t max_resp, Http1RespOut *out) {
  const char *hend_p = NULL;
  for (size_t i = 0; i + 3 < n; i++)
    if (raw[i] == '\r' && raw[i + 1] == '\n' && raw[i + 2] == '\r' && raw[i + 3] == '\n') { hend_p = raw + i; break; }
  if (!hend_p) return 0;
  size_t hend = (size_t)(hend_p - raw);
  if (hend + 4 > 65536) return 0;
  const char *eol = (const char *)memchr(raw, '\r', hend);
  if (!eol || eol[1] != '\n') return 0;
  size_t sl_len = (size_t)(eol - raw);
  if (sl_len < 12 || memcmp(raw, "HTTP/1.1 ", 9) != 0) return 0;
  if (raw[9] < '1' || raw[9] > '5' || raw[10] < '0' || raw[10] > '9' || raw[11] < '0' || raw[11] > '9') return 0;
  int status = (raw[9] - '0') * 100 + (raw[10] - '0') * 10 + (raw[11] - '0');
  if (sl_len > 12 && raw[12] != ' ') return 0;
  size_t cap = 8, nh = 0; HdrPair *hs = (HdrPair *)malloc(cap * sizeof(HdrPair));
  int64_t cl = -1; size_t pos = sl_len + 2;
  while (pos < hend) {
    const char *le = (const char *)memchr(raw + pos, '\r', hend - pos + 2);
    if (!le || le[1] != '\n') goto fail_h;
    size_t ll = (size_t)(le - (raw + pos));
    if (ll == 0 || ll > 8448) goto fail_h;
    const char *col = (const char *)memchr(raw + pos, ':', ll);
    if (!col || col == raw + pos) goto fail_h;
    size_t klen = (size_t)(col - (raw + pos));
    for (size_t k = 0; k < klen; k++) if (!is_tchar((unsigned char)raw[pos + k])) goto fail_h;
    size_t vs = (size_t)(col - raw) + 1, ve = pos + ll;
    while (vs < ve && (raw[vs] == ' ' || raw[vs] == '\t')) vs++;
    while (ve > vs && (raw[ve - 1] == ' ' || raw[ve - 1] == '\t')) ve--;
    for (size_t k = vs; k < ve; k++) { unsigned char c = (unsigned char)raw[k]; if ((c < 32 && c != 9) || c >= 127) goto fail_h; }
    if (klen == 14 && strncasecmp(raw + pos, "content-length", 14) == 0) {
      if (cl >= 0 || ve == vs) goto fail_h;
      int64_t v = 0;
      for (size_t k = vs; k < ve; k++) { if (raw[k] < '0' || raw[k] > '9') goto fail_h; v = v * 10 + (raw[k] - '0'); }
      cl = v;
    } else if (klen == 17 && strncasecmp(raw + pos, "transfer-encoding", 17) == 0) goto fail_h;
    if (nh == cap) { cap *= 2; hs = (HdrPair *)realloc(hs, cap * sizeof(HdrPair)); }
    hs[nh].k = dup_slice(raw, pos, pos + klen); hs[nh].v = dup_slice(raw, vs, ve); nh++;
    pos += ll + 2;
  }
  if (cl < 0 || (size_t)cl > max_resp || hend + 4 + (size_t)cl > n) goto fail_h;
  out->status = status; out->hdrs = hs; out->nhdrs = nh;
  out->body = dup_slice(raw, hend + 4, hend + 4 + (size_t)cl); out->body_len = (size_t)cl;
  return 1;
fail_h:
  for (size_t i = 0; i < nh; i++) { free(hs[i].k); free(hs[i].v); }
  free(hs); return 0;
}

/* --- 9. NetBroker S0..S1 admission with real O(1) open-addressing hash maps --- */
#define HT_CAP 16
#define HT_MASK (HT_CAP - 1)
static inline size_t hash_i64(int64_t k) {
  uint64_t x = (uint64_t)k;
  x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33;
  return (size_t)(x & HT_MASK);
}
typedef struct {
  int64_t slot_id, slot_ep, boot_id, owner_dom, owner_gen, net_ep, cap_kind, op_mask, flags;
  int64_t sink_mask, zone_mask, scheme_mask, tls_mode, pmin, pmax, max_conns, active_conns;
  int64_t max_redir, max_req, max_resp, resolver_id, lease_exp, active, refs, parent_slot;
  char host_pat[32];
} CapSlot;
typedef struct { int64_t dom_id, gen, live, untrusted, hwm, fhwm, sinks; } Principal;
typedef struct { int64_t live_ops, live_handles, live_resolves, staging_bytes, head_credit, buf_credit; } DomCounters;
typedef struct { int64_t op_id, gen, slot_id, slot_ep, owner_dom, owner_gen, cancelled, resolve_id; } OpRec;
typedef struct { int64_t hid, gen, op_id, owner_dom, owner_gen; } HandleRec;
typedef struct {
  int64_t rid, rgen, op_id, boot_id, dom_id, dom_gen, slot_id, slot_ep, res_id, deadline_ms, net_ep;
  char *host; uint8_t raddr[4];
} ResolveRec;
typedef struct { int64_t slot_id, slot_ep, charge; ParsedUrl url; char *head_str; } StagedReq;
typedef struct { int64_t win_ms, cnt; } RateWin;

#define DEF_HT(Name, ValT) \
  typedef struct { uint8_t used[HT_CAP]; int64_t keys[HT_CAP]; ValT vals[HT_CAP]; } Name; \
  static inline const ValT *Name##_get(const Name *m, int64_t k) { \
    size_t i = hash_i64(k); \
    for (size_t p = 0; p < HT_CAP; p++) { \
      size_t j = (i + p) & HT_MASK; \
      if (!m->used[j]) return NULL; \
      if (m->keys[j] == k) return &m->vals[j]; \
    } return NULL; \
  } \
  static inline Name *Name##_put_clone(const Name *m, int64_t k, ValT v) { \
    Name *n = (Name *)malloc(sizeof(Name)); memcpy(n, m, sizeof(Name)); \
    size_t i = hash_i64(k); \
    for (size_t p = 0; p < HT_CAP; p++) { \
      size_t j = (i + p) & HT_MASK; \
      if (!n->used[j] || n->keys[j] == k) { n->used[j] = 1; n->keys[j] = k; n->vals[j] = v; break; } \
    } return n; \
  }

DEF_HT(HtPrinc, Principal)
DEF_HT(HtSlot, CapSlot)
DEF_HT(HtDc, DomCounters)
DEF_HT(HtOp, OpRec)
DEF_HT(HtHandle, HandleRec)
DEF_HT(HtStaged, StagedReq)
DEF_HT(HtResolve, ResolveRec)
DEF_HT(HtRate, RateWin)

typedef struct {
  int64_t boot_id, now_ms, net_ep, quar, next_id, next_hid, next_gen, total_ops, total_resolves;
  int64_t res_id; uint8_t res_addr[4];
  HtPrinc *princs; HtSlot *slots; HtDc *dcs;
  HtOp *ops; HtHandle *handles; HtStaged *staged; HtResolve *resolves; HtRate *dns_rates;
} BrokerState;

static int http_method_allowed(const char *m) {
  return strcmp(m, "GET") == 0 || strcmp(m, "HEAD") == 0 || strcmp(m, "POST") == 0 ||
         strcmp(m, "PUT") == 0 || strcmp(m, "DELETE") == 0 || strcmp(m, "PATCH") == 0;
}

static int broker_admit_s0_s1(const BrokerState *p0, int64_t c_boot, int64_t c_dom, int64_t c_gen,
                              int64_t sid, const char *url_s, size_t url_len) {
  const Principal *pr = HtPrinc_get(p0->princs, c_dom);
  if (!pr || !pr->live || pr->gen != c_gen || p0->boot_id != c_boot || p0->quar != 0) return 0;
  const CapSlot *sl = HtSlot_get(p0->slots, sid);
  if (!sl || !sl->active || sl->owner_dom != c_dom || sl->owner_gen != c_gen || sl->boot_id != c_boot) return 0;
  if (!http_method_allowed("GET")) return 0;
  ParsedUrl pu0;
  if (!url_parse(url_s, url_len, &pu0)) return 0;
  if (!pu0.host_ip && special_use_name_p(pu0.host, strlen(pu0.host))) { parsed_url_free(&pu0); return 0; }
  size_t hcap = 128 + strlen(pu0.target) + strlen(pu0.host);
  char *head_str = (char *)malloc(hcap);
  int hlen = snprintf(head_str, hcap,
      "GET %s HTTP/1.1\r\nHost: %s\r\nConnection: close\r\nAccept-Encoding: identity\r\n\r\n",
      pu0.target, pu0.host);
  if (hlen <= 0 || hlen > 32768) { free(head_str); parsed_url_free(&pu0); return 0; }

  int64_t oid = p0->next_id, hid = p0->next_hid, gen = p0->next_gen + 1;
  int64_t dkey = (c_dom << 16) | c_gen;
  const DomCounters *dc0 = HtDc_get(p0->dcs, dkey);
  DomCounters dc1 = dc0 ? *dc0 : (DomCounters){0, 0, 0, 0, 0, 0};
  dc1.live_ops++; dc1.live_handles++; dc1.staging_bytes += hlen; dc1.head_credit += 65536;
  BrokerState *st1 = (BrokerState *)malloc(sizeof(BrokerState));
  *st1 = *p0;
  st1->ops = HtOp_put_clone(p0->ops, oid, (OpRec){oid, gen, sid, sl->slot_ep, c_dom, c_gen, 0, 0});
  st1->handles = HtHandle_put_clone(p0->handles, hid, (HandleRec){hid, gen, oid, c_dom, c_gen});
  st1->staged = HtStaged_put_clone(p0->staged, oid, (StagedReq){sid, sl->slot_ep, hlen, pu0, head_str});
  st1->dcs = HtDc_put_clone(p0->dcs, dkey, dc1);
  st1->next_id = oid + 1; st1->next_hid = hid + 1; st1->next_gen = gen; st1->total_ops++;

  const HandleRec *hr = HtHandle_get(st1->handles, hid);
  const OpRec *op = hr ? HtOp_get(st1->ops, hr->op_id) : NULL;
  const StagedReq *sr = op ? HtStaged_get(st1->staged, op->op_id) : NULL;
  const CapSlot *sl1 = op ? HtSlot_get(st1->slots, op->slot_id) : NULL;
  int ok = 0;
  if (op && sr && sl1 && !op->cancelled && strcmp(sr->url.canon, url_s) == 0) {
    int hmatch = (sl1->host_pat[0] == '*' && sl1->host_pat[1] == 0) ? 1 : (strcmp(sl1->host_pat, sr->url.host) == 0);
    const RateWin *rw0 = HtRate_get(st1->dns_rates, dkey);
    RateWin rw1 = (rw0 && st1->now_ms - rw0->win_ms < 1000) ? (RateWin){rw0->win_ms, rw0->cnt + 1}
                                                            : (RateWin){st1->now_ms, 1};
    if (os_net_resolve_allowed_core(
            sl1->active, sl1->parent_slot == 0 ? 1 : 0, sl1->boot_id, st1->boot_id,
            sl1->owner_dom, op->owner_dom, sl1->owner_gen, op->owner_gen,
            sl1->net_ep, st1->net_ep, op->slot_ep, sl1->slot_ep,
            st1->now_ms, sl1->lease_exp, st1->quar, pr->untrusted, pr->hwm, pr->fhwm, pr->sinks,
            sl1->cap_kind, sl1->op_mask, sl1->flags, sl1->sink_mask, sl1->scheme_mask, sl1->tls_mode,
            sl1->pmin, sl1->pmax, 1, sr->url.scheme_bit, sr->url.port, hmatch, sr->url.host_ip, 1,
            sl1->max_conns - sl1->active_conns) &&
        sl1->resolver_id == st1->res_id && rw1.cnt <= 20) {
      BrokerState *st2 = (BrokerState *)malloc(sizeof(BrokerState));
      *st2 = *st1;
      CapSlot sl2 = *sl1; sl2.refs++;
      DomCounters dc2 = dc1; dc2.live_resolves++;
      int64_t rid = st1->next_id;
      st2->slots = HtSlot_put_clone(st1->slots, sid, sl2);
      st2->dcs = HtDc_put_clone(st1->dcs, dkey, dc2);
      st2->dns_rates = HtRate_put_clone(st1->dns_rates, dkey, rw1);
      char *hdup = dup_slice(sr->url.host, 0, strlen(sr->url.host));
      st2->resolves = HtResolve_put_clone(st1->resolves, rid,
          (ResolveRec){rid, st1->next_gen, oid, st1->boot_id, c_dom, c_gen, sid, op->slot_ep,
                       sl1->resolver_id, st1->now_ms + 5000, st1->net_ep, hdup, {1, 1, 1, 1}});
      st2->total_resolves++;
      bb_mem(st2);
      ok = (HtResolve_get(st2->resolves, rid) != NULL);
      free(hdup); free(st2->slots); free(st2->dcs); free(st2->dns_rates); free(st2->resolves); free(st2);
    }
  }
  free(head_str); parsed_url_free(&pu0);
  free(st1->ops); free(st1->handles); free(st1->staged); free(st1->dcs); free(st1);
  return ok;
}

typedef struct { const char *id; double p50, p99, min_ns, max_ns; int64_t chk; } BenchRow;
static void print_row(const BenchRow *r, int last) {
  printf("    {\"id\":\"%s\",\"p50_ns\":%.2f,\"p99_ns\":%.2f,\"min_ns\":%.2f,\"max_ns\":%.2f,\"checksum\":%lld}%s\n",
         r->id, r->p50, r->p99, r->min_ns, r->max_ns, (long long)r->chk, last ? "" : ",");
}
static BenchRow summarize(const char *id, double *samples, int n, int64_t chk) {
  qsort(samples, (size_t)n, sizeof(double), cmp_double);
  return (BenchRow){id, samples[n / 2], samples[(n * 99) / 100], samples[0], samples[n - 1], chk};
}

int main(int argc, char **argv) {
  const char *wire_path = (argc > 1) ? argv[1] : "/tmp/an-s2/t2h.wire";
  uint8_t wire[1024]; size_t wire_len = 0;
  FILE *wf = fopen(wire_path, "rb");
  if (!wf) { fprintf(stderr, "cannot open AOSN1 wire fixture: %s\n", wire_path); return 2; }
  wire_len = fread(wire, 1, sizeof(wire), wf); fclose(wf);

  double s[201];
  BenchRow rows[9];
  const int B = 101, B2 = 201;

  /* 1. os_net_zone_v4 (201 x 2,000 = 402,000) */
  uint8_t v4t[4][4] = {{93, 184, 216, 0}, {10, 0, 2, 0}, {127, 0, 0, 0}, {169, 254, 1, 0}};
  bb_mem(v4t);
  int64_t acc = 0;
  for (int i = 2000; i > 0; i--) { const uint8_t *r = v4t[i & 3]; acc += os_net_zone_v4(r[0], r[1], r[2], i & 255); }
  bb_i64(acc);
  int64_t chk = 0;
  for (int b = 0; b < B2; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 2000; i > 0; i--) { const uint8_t *r = v4t[i & 3]; a += os_net_zone_v4(r[0], r[1], r[2], i & 255); }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 2000.0; chk += a;
  }
  if (chk != 603000) { fprintf(stderr, "v4 chk mismatch %lld\n", (long long)chk); return 1; }
  rows[0] = summarize("os_net_zone_v4", s, B2, chk);

  /* 2. os_net_zone_v6 (201 x 2,000 = 402,000) */
  uint16_t v6t[4][8] = {
    {8193, 3512, 0, 0, 0, 0, 0, 0}, {64512, 0, 0, 0, 0, 0, 0, 0},
    {0, 0, 0, 0, 0, 0, 0, 1},       {65152, 0, 0, 0, 0, 0, 0, 0}
  };
  uint64_t v6w[4][2];
  for (int k = 0; k < 4; k++) { memcpy(&v6w[k][0], &v6t[k][0], 8); memcpy(&v6w[k][1], &v6t[k][4], 8); }
  bb_mem(v6w);
  for (int i = 2000; i > 0; i--) {
    int k = i & 3;
    uint64_t w1 = (k == 2) ? v6w[k][1] : ((v6w[k][1] & 0x0000ffffffffffffULL) | ((uint64_t)(i & 255) << 48));
    acc += os_net_zone_v6_words(v6w[k][0], w1);
  }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B2; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 2000; i > 0; i--) {
      int k = i & 3;
      uint64_t w1 = (k == 2) ? v6w[k][1] : ((v6w[k][1] & 0x0000ffffffffffffULL) | ((uint64_t)(i & 255) << 48));
      a += os_net_zone_v6_words(v6w[k][0], w1);
    }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 2000.0; chk += a;
  }
  if (chk != 301500) { fprintf(stderr, "v6 chk mismatch %lld\n", (long long)chk); return 1; }
  rows[1] = summarize("os_net_zone_v6", s, B2, chk);

  /* 3. os_net_tx_chunk_ok (201 x 1,000 = 201,000, 216 B tuple) */
  uint64_t tx_f[27] = {1,0,1,7,7,1,1,5,5,1,1,1,1,2,2,1,1,1000,60000,0,1,0,63,16,0,4096,4194304};
  bb_mem(tx_f);
  for (int i = 1000; i > 0; i--) { tx_f[17] = 1000 + (i & 255); tx_f[24] = (uint64_t)((i & 63) << 10); acc += os_net_tx_chunk_ok_buf(tx_f, 216); }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B2; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 1000; i > 0; i--) { tx_f[17] = 1000 + (i & 255); tx_f[24] = (uint64_t)((i & 63) << 10); a += os_net_tx_chunk_ok_buf(tx_f, 216); }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 1000.0; chk += a;
  }
  if (chk != 201000) { fprintf(stderr, "tx chk mismatch %lld\n", (long long)chk); return 1; }
  rows[2] = summarize("os_net_tx_chunk_ok", s, B2, chk);

  /* 4. os_net_dial_allowed_core (201 x 1,000 = 201,000, 288 B tuple) */
  uint64_t dl_f[36] = {1,1,1,1,5,5,1,1,1,1,7,7,1000,60000,0,0,1,0,63,0,1,0,16,4,1,1,443,443,1,1,443,3,1,0,0,8};
  bb_mem(dl_f);
  for (int i = 1000; i > 0; i--) { dl_f[12] = 1000 + (i & 255); acc += os_net_dial_allowed_buf(dl_f, 288); }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B2; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 1000; i > 0; i--) { dl_f[12] = 1000 + (i & 255); a += os_net_dial_allowed_buf(dl_f, 288); }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 1000.0; chk += a;
  }
  if (chk != 201000) { fprintf(stderr, "dial chk mismatch %lld\n", (long long)chk); return 1; }
  rows[3] = summarize("os_net_dial_allowed_core", s, B2, chk);

  /* 5. os_net_url_parse (exact same alternating 2 HTTPS URLs as aliennet_bench.aln) */
  char u0[] = "https://upload.alienos.example:443/v1/photos?album=summer#top";
  char u1[] = "https://dns.alienos.example/dns-query?name=example.com";
  size_t u0_len = strlen(u0), u1_len = strlen(u1); bb_mem(u0); bb_mem(u1);
  for (int i = 2000; i > 0; i--) {
    const char *u = (i & 1) == 0 ? u0 : u1; size_t ul = (i & 1) == 0 ? u0_len : u1_len;
    ParsedUrl pu; if (url_parse(u, ul, &pu)) { acc++; parsed_url_free(&pu); }
  }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 500; i > 0; i--) {
      char *u = (i & 1) == 0 ? u0 : u1; size_t ul = (i & 1) == 0 ? u0_len : u1_len;
      bb_mem(u); ParsedUrl pu; if (url_parse(u, ul, &pu)) { a++; parsed_url_free(&pu); }
    }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 500.0; chk += a;
  }
  if (chk != 50500) { fprintf(stderr, "url chk mismatch %lld\n", (long long)chk); return 1; }
  rows[4] = summarize("os_net_url_parse", s, B, chk);

  /* 6. os_net_policy_validate (364 B canonical AOSN1 v3 wire) */
  bb_mem(wire);
  for (int i = 500; i > 0; i--) { bb_mem(wire); acc += policy_validate_wire_c(wire, wire_len); }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 500; i > 0; i--) { bb_mem(wire); a += policy_validate_wire_c(wire, wire_len); }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 500.0; chk += a;
  }
  if (chk != 50500) { fprintf(stderr, "pol chk mismatch %lld\n", (long long)chk); return 1; }
  rows[5] = summarize("os_net_policy_validate", s, B, chk);

  /* 7. l2l3_eth_build_pad_a33 (in-place 50->60 B TX DMA buffer) */
  uint8_t l2_in[64] = {0xff,0xff,0xff,0xff,0xff,0xff, 2,0,0,0,0,1, 0x00,0x08, 0,0};
  memset(l2_in + 16, 'A', 36);
  uint8_t l2_out[64];
  bb_mem(l2_in);
  for (int i = 500; i > 0; i--) { l2_in[16] = (uint8_t)i; acc += l2l3_eth_build_pad_c(l2_in, 64, 36, l2_out, 64); bb_mem(l2_out); }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 500; i > 0; i--) { l2_in[16] = (uint8_t)i; bb_mem(l2_in); a += l2l3_eth_build_pad_c(l2_in, 64, 36, l2_out, 64); bb_mem(l2_out); }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 500.0; chk += a;
  }
  if (chk != 3030000) { fprintf(stderr, "l2l3 chk mismatch %lld\n", (long long)chk); return 1; }
  rows[6] = summarize("l2l3_eth_build_pad_a33", s, B, chk);

  /* 8. os_net_http1_resp_feed (exact same 3-header response as aliennet_bench.aln) */
  char h1[] = "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 27\r\nConnection: close\r\n\r\n{\"status\":\"ok\",\"items\":42}\n";
  size_t h1_len = strlen(h1); bb_mem(h1);
  for (int i = 2000; i > 0; i--) { Http1RespOut o; if (http1_resp_feed(h1, h1_len, 65536, &o)) { acc += (int64_t)o.body_len; http1_resp_free(&o); } }
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 500; i > 0; i--) { bb_mem(h1); Http1RespOut o; if (http1_resp_feed(h1, h1_len, 65536, &o)) { a += (int64_t)o.body_len; http1_resp_free(&o); } }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 500.0; chk += a;
  }
  if (chk != 1363500) { fprintf(stderr, "http1 chk mismatch %lld\n", (long long)chk); return 1; }
  rows[7] = summarize("os_net_http1_resp_feed", s, B, chk);

  /* 9. net_broker_admit_s0_s1 (O(1) hash maps) */
  HtPrinc hpr0; memset(&hpr0, 0, sizeof(hpr0));
  HtSlot hsl0; memset(&hsl0, 0, sizeof(hsl0));
  HtDc hdc0; memset(&hdc0, 0, sizeof(hdc0));
  HtOp hop0; memset(&hop0, 0, sizeof(hop0));
  HtHandle hha0; memset(&hha0, 0, sizeof(hha0));
  HtStaged hst0; memset(&hst0, 0, sizeof(hst0));
  HtResolve hrs0; memset(&hrs0, 0, sizeof(hrs0));
  HtRate hrt0; memset(&hrt0, 0, sizeof(hrt0));
  HtPrinc *hpr = HtPrinc_put_clone(&hpr0, 5, (Principal){5, 1, 1, 0, 0, 0, 63});
  CapSlot cs0 = {1, 1, 1, 5, 1, 1, 0, 1, 0, 16, 4, 1, 1, 443, 443, 16, 0, 0, 4194304, 33554432, 1, 0, 1, 0, 0, "*"};
  HtSlot *hsl = HtSlot_put_clone(&hsl0, 1, cs0);
  BrokerState br = {1, 1000, 1, 0, 1, 1, 1, 0, 0, 1, {1, 1, 1, 1}, hpr, hsl, &hdc0, &hop0, &hha0, &hst0, &hrs0, &hrt0};
  char u2[] = "https://api.alienos.example/v1/status";
  size_t u2_len = strlen(u2); bb_mem(u2);
  for (int i = 100; i > 0; i--) acc += broker_admit_s0_s1(&br, 1, 5, 1, 1, u2, u2_len);
  bb_i64(acc); chk = 0;
  for (int b = 0; b < B; b++) {
    uint64_t t0 = now_ns(); int64_t a = 0;
    for (int i = 100; i > 0; i--) { bb_mem(u2); a += broker_admit_s0_s1(&br, 1, 5, 1, 1, u2, u2_len); }
    uint64_t dt = now_ns() - t0; s[b] = (double)dt / 100.0; chk += a;
  }
  free(hpr); free(hsl);
  if (chk != 10100) { fprintf(stderr, "broker chk mismatch %lld\n", (long long)chk); return 1; }
  rows[8] = summarize("net_broker_admit_s0_s1", s, B, chk);

  printf("{\n  \"compiler\": \"gcc -O3 -march=native\",\n  \"benchmarks\": [\n");
  for (int i = 0; i < 9; i++) print_row(&rows[i], i == 8);
  printf("  ]\n}\n");
  return 0;
}
