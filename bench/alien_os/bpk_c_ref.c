/*
 * bench/alien_os/bpk_c_ref.c -- Matched C11 (-O3 -march=native) + OpenSSL 3.5.9 baseline
 * for AlienOS Boot, Packages & Keystore (bench/alien_os/bpk_bench.aln).
 *
 * Implements apples-to-apples native baselines for the 6 core workloads:
 *   1. roots_5_ns            -- Roots 5, 8, 14, 16, 17 (bit-exact Section 3.2 predicates)
 *   2. aosa1_decode_us       -- Canonical AOSA1 manifest decode + SHA-256 digest pin (OpenSSL)
 *   3. blob_1m_ms            -- 1 MiB BlobRef 64 KiB Merkle streaming verify (OpenSSL SHA-256)
 *   4. sig_hybrid_verify_us  -- SIG-HYBRID-1 verify: Ed25519 + ML-DSA-65 (OpenSSL 3.5 FIPS 204,
 *                               including on-the-fly ML-DSA-65 public-key import per Section 6.5)
 *   5. kdf_derive_subkey_us  -- HKDF-SHA256 derive-subkey verified against pinned crypto_safe KAT
 *   6. os_init_64svc_plan_us -- 64-service DAG Kahn start-plan ordering (CSR + binary min-heap)
 *
 * Build: gcc -O3 -march=native -std=c11 -Wall -Wextra -Werror -o bpk_c_ref bpk_c_ref.c -lcrypto
 */

#define _POSIX_C_SOURCE 200809L

#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/params.h>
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

static int cmp_i64(const void *a, const void *b) {
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

static void emit_metric(const char *name, const int64_t *srt, int n, int64_t div, int batch, int comma) {
    int i50 = (n <= 1) ? 0 : ((n - 1) * 50) / 100;
    int i99 = (n <= 1) ? 0 : ((n - 1) * 99) / 100;
    int64_t p50_ns100 = srt[i50];
    int64_t p99_ns100 = srt[i99];
    int64_t h = div / 2;
    int64_t p50_sc = (p50_ns100 + h) / div;
    int64_t p99_sc = (p99_ns100 + h) / div;
    printf("    \"%s\": {\"p50\": %lld.%02lld, \"p99\": %lld.%02lld, \"p50_ns\": %lld.%02lld, \"p99_ns\": %lld.%02lld, \"samples\": %d, \"batch\": %d}%s\n",
           name,
           (long long)(p50_sc / 100), (long long)(p50_sc % 100),
           (long long)(p99_sc / 100), (long long)(p99_sc % 100),
           (long long)(p50_ns100 / 100), (long long)(p50_ns100 % 100),
           (long long)(p99_ns100 / 100), (long long)(p99_ns100 % 100),
           n, batch, comma ? "," : "");
}

/* -------------------------------------------------------------------------
 * 1. Extracted scalar roots (bit-exact Section 3.2, no-inline barrier)
 * ------------------------------------------------------------------------- */
#define BA_MAX_ID  4503599627370495LL
#define BA_MAX_U32 4294967295LL

#if defined(__GNUC__) && !defined(__clang__)
#define BPK_NOINLINE __attribute__((noinline, noipa))
#else
#define BPK_NOINLINE __attribute__((noinline))
#endif

static inline int ba_u32_ok(int64_t x) { return x >= 0 && x <= BA_MAX_U32; }
static inline int ba_bool_ok(int64_t x) { return x == 0 || x == 1; }

BPK_NOINLINE
static int root5_slot_bootable(int64_t st, int64_t tr, int64_t ok) {
    if (st < 0 || st > 3 || tr < 0 || tr > 7 || !ba_bool_ok(ok)) return 0;
    return ok == 1 && (st == 1 || st == 2) && tr >= 1;
}

BPK_NOINLINE
static int root8_confirm_ok(int64_t st_run, int64_t n_crit, int64_t n_ready, int64_t exits_since,
                            int64_t now, int64_t ready_since, int64_t settle) {
    if (st_run < 0 || st_run > 3 || n_crit < 1 || n_crit > 4096 || n_ready < 0 || n_ready > 4096 ||
        exits_since < 0 || exits_since > 65535 || now < 1 || now > BA_MAX_ID ||
        ready_since < 1 || ready_since > BA_MAX_ID || !ba_u32_ok(settle))
        return 0;
    return (st_run == 1 || st_run == 2) && n_ready == n_crit &&
           exits_since == 0 && now >= ready_since && (now - ready_since) >= settle;
}

static inline int64_t ba_tier_bit(int64_t code) {
    if (code < 0 || code > 6) return -1;
    return 1LL << code;
}

BPK_NOINLINE
static int root14_launch_ok(int64_t dig_ok, int64_t cid_ok, int64_t sig_ok, int64_t reg_st,
                            int64_t app_svn, int64_t app_floor, int64_t min_os_svn, int64_t os_svn,
                            int64_t arch_bit, int64_t entry_mask, int64_t iso, int64_t sip_verified,
                            int64_t quarantined, int64_t scope, int64_t lock_st, int64_t tier_code,
                            int64_t tier_mask, int64_t trust_cls, int64_t install_classes) {
    if (!ba_bool_ok(dig_ok) || !ba_bool_ok(cid_ok) || !ba_bool_ok(sig_ok) || reg_st < 0 || reg_st > 5 ||
        app_svn < 1 || app_svn > BA_MAX_U32 || !ba_u32_ok(app_floor) || !ba_u32_ok(min_os_svn) ||
        !ba_u32_ok(os_svn) || arch_bit < 1 || arch_bit > 16 || entry_mask < 0 || entry_mask > 31 ||
        iso < 0 || iso > 2 || !ba_bool_ok(sip_verified) || !ba_bool_ok(quarantined) ||
        scope < 0 || scope > 1 || lock_st < 0 || lock_st > 4 || tier_code < 0 || tier_code > 6 ||
        tier_mask < 0 || tier_mask > 127 || trust_cls < 1 || trust_cls > 8 ||
        install_classes < 0 || install_classes > 15)
        return 0;
    int64_t tb = ba_tier_bit(tier_code);
    if (tb <= 0 || (tier_mask & tb) != tb) return 0;
    if ((arch_bit & (arch_bit - 1)) != 0 || (entry_mask & arch_bit) != arch_bit) return 0;
    if (dig_ok != 1 || cid_ok != 1 || sig_ok != 1 || reg_st != 2) return 0;
    if (app_floor > app_svn || min_os_svn > os_svn) return 0;
    if (iso == 2 && sip_verified != 1) return 0;
    if (quarantined != 0) return 0;
    if (scope != 0 && lock_st != 1) return 0;
    if (!(trust_cls == 1 || trust_cls == 2 || trust_cls == 8)) return 0;
    if (trust_cls != 1 && (trust_cls & install_classes) != trust_cls) return 0;
    return 1;
}

BPK_NOINLINE
static int64_t root16_svc_step(int64_t st, int64_t ev, int64_t act) {
    if (st < 0 || st > 6 || ev < 1 || ev > 7 || act < 0 || act > 3) return -1;
    if (st == 5) return 5;
    if (ev == 7) return 5;
    if (st == 0 && ev == 1) return 1;
    if ((st == 1 || st == 2) && ev == 2) return 2;
    if ((st == 1 || st == 2) && ev == 3) {
        if (act == 0) return 3;
        if (act == 1) return 0;
        if (act == 2) return 4;
        return 5;
    }
    if (st == 3 && ev == 4) return 1;
    if ((st == 1 || st == 2) && ev == 5) return 6;
    if (st == 3 && ev == 5) return 0;
    if (st == 6 && ev == 3) return 0;
    if (st == 4 && ev == 6) return 0;
    return -1;
}

BPK_NOINLINE
static int64_t root17_restart_action(int64_t pol, int64_t ek, int64_t crit, int64_t trial,
                                     int64_t n_after, int64_t max_r) {
    if (pol < 0 || pol > 2 || ek < 0 || ek > 4 || !ba_bool_ok(crit) || !ba_bool_ok(trial) ||
        n_after < 1 || n_after > 65535 || max_r < 0 || max_r > 1000)
        return -1;
    if (ek == 4) return 2;
    if (ek == 0 && pol != 2) return 1;
    if (pol == 0) return (crit == 1 && trial == 1) ? 3 : 1;
    if (n_after <= max_r) return 0;
    if (crit == 1 && trial == 1) return 3;
    return 2;
}

static int bench_roots5(int batch) {
    int acc = 0;
    for (int i = 0; i < batch; i++) {
        int b = i & 1;
        int r5 = root5_slot_bootable(b == 0 ? 2 : 3, 3, 1);
        int r8 = root8_confirm_ok(2, 1, 1, 0, 2000 + (i & 255), b == 0 ? 1000 : 1800, 500);
        int r14 = root14_launch_ok(1, 1, 1, 2, 1, 0, 1, 1, 4, 4, 0, 0, b, 0, 0, 5, 32, 1, 0);
        int64_t r16 = root16_svc_step(1, 2 + b, 0);
        int64_t r17 = root17_restart_action(1, 1, 1, 0, b == 0 ? 1 : 4, 3);
        int ok = (b == 0)
            ? (r5 && r8 && r14 && r16 == 2 && r17 == 0)
            : (!r5 && !r8 && !r14 && r16 == 3 && r17 == 2);
        if (ok) acc++;
    }
    return acc;
}

/* -------------------------------------------------------------------------
 * 2. Canonical AOSA1 manifest decode + SHA-256 digest pin
 * ------------------------------------------------------------------------- */
static uint16_t rd_u16(const uint8_t *p) { return (uint16_t)p[0] | ((uint16_t)p[1] << 8); }
static uint32_t rd_u32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static uint64_t rd_u64(const uint8_t *p) {
    return (uint64_t)rd_u32(p) | ((uint64_t)rd_u32(p + 4) << 32);
}
static void wr_u16(uint8_t *p, uint16_t v) { p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); }
static void wr_u32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static void wr_u64(uint8_t *p, uint64_t v) { wr_u32(p, (uint32_t)v); wr_u32(p + 4, (uint32_t)(v >> 32)); }

static int sha256_buf(EVP_MD_CTX *ctx, const uint8_t *buf, size_t len, uint8_t out[32]) {
    unsigned int olen = 0;
    return EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) == 1 &&
           EVP_DigestUpdate(ctx, buf, len) == 1 &&
           EVP_DigestFinal_ex(ctx, out, &olen) == 1 && olen == 32;
}

static size_t build_aosa1_fixture(uint8_t *out, const uint8_t cid4k[32]) {
    size_t o = 0;
    memcpy(out + o, "AOSA1\0", 6); o += 6;
    wr_u16(out + o, 1); o += 2; /* version */
    const char *app_id = "example.alienos.svc";
    uint16_t alen = (uint16_t)strlen(app_id);
    wr_u16(out + o, alen); o += 2; memcpy(out + o, app_id, alen); o += alen;
    wr_u32(out + o, 1); o += 4; /* ver major */
    wr_u32(out + o, 0); o += 4; /* ver minor */
    wr_u32(out + o, 0); o += 4; /* ver patch */
    wr_u32(out + o, 1); o += 4; /* app_svn */
    wr_u32(out + o, 1); o += 4; /* min_os_svn */
    wr_u32(out + o, 65536); o += 4; /* chunk_size */
    out[o++] = 32; /* tier_mask (u8) */
    out[o++] = 0; /* sig_policy (u8) */
    memset(out + o, 0, 32); o += 32; /* publisher_key_id */
    out[o++] = 1; /* trust_class (u8) */
    out[o++] = 0; /* isolation (u8) */
    out[o++] = 0; /* session_scope (u8) */
    out[o++] = 63; /* dom_sinks_cap (u8) */
    wr_u16(out + o, 1); o += 2; /* data_schema (u16) */
    /* 1 entry */
    wr_u16(out + o, 1); o += 2;
    out[o++] = 4; /* kind */
    memcpy(out + o, cid4k, 32); o += 32;
    wr_u64(out + o, 4096); o += 8;
    wr_u16(out + o, 4); o += 2; memcpy(out + o, "main", 4); o += 4;
    /* 0 resources, fs, net, ipc, ks (u16 each) + 0 ui (u8) */
    for (int k = 0; k < 5; k++) { wr_u16(out + o, 0); o += 2; }
    out[o++] = 0; /* ui count (u8) */
    const char *dname = "BenchSvc";
    uint16_t dlen = (uint16_t)strlen(dname);
    wr_u16(out + o, dlen); o += 2; memcpy(out + o, dname, dlen); o += dlen;
    return o;
}

typedef struct {
    uint32_t app_svn;
    uint32_t chunk_size;
    uint8_t tier_mask;
    uint8_t dom_sinks_cap;
    uint16_t data_schema;
    uint16_t n_entries;
    uint64_t first_entry_size;
} Aosa1Decoded;

static int printable_ascii_ok(const uint8_t *p, size_t n) {
    if (n == 0) return 0;
    for (size_t i = 0; i < n; i++) if (p[i] < 0x20 || p[i] > 0x7e) return 0;
    return 1;
}

BPK_NOINLINE
static int aosa1_decode_and_pin(EVP_MD_CTX *ctx, const uint8_t *buf, size_t len,
                                const uint8_t exp_dig[32], Aosa1Decoded *out) {
    uint8_t dig[32];
    if (!sha256_buf(ctx, buf, len, dig)) return 0;
    if (memcmp(dig, exp_dig, 32) != 0) return 0;
    size_t o = 0;
    if (len < 8 || memcmp(buf, "AOSA1\0", 6) != 0 || rd_u16(buf + 6) != 1) return 0;
    o = 8;
    if (o + 2 > len) return 0;
    uint16_t alen = rd_u16(buf + o); o += 2;
    if (alen == 0 || alen > 128 || o + alen > len) return 0;
    for (uint16_t i = 0; i < alen; i++) {
        uint8_t c = buf[o + i];
        if (!((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '.' || c == '-')) return 0;
    }
    o += alen;
    /* 6*u32 (24B) + u8 tier_mask + u8 sig_policy + 32B pub + 4*u8 + u16 data_schema + u16 n_ent = 66B */
    if (o + 66 > len) return 0;
    uint32_t app_svn = rd_u32(buf + o + 12);
    uint32_t cs = rd_u32(buf + o + 20);
    uint8_t tmask = buf[o + 24];
    uint8_t sig_pol = buf[o + 25];
    const uint8_t *pub = buf + o + 26;
    uint8_t trust_cls = buf[o + 58];
    uint8_t iso = buf[o + 59];
    uint8_t scope = buf[o + 60];
    uint8_t sinks = buf[o + 61];
    uint16_t dschema = rd_u16(buf + o + 62);
    if (app_svn < 1 || (cs != 4096 && cs != 65536) || tmask == 0 || tmask > 127) return 0;
    if (sig_pol != 0 || trust_cls != 1 || iso > 2 || scope != 0 || sinks > 63) return 0;
    for (int i = 0; i < 32; i++) if (pub[i] != 0) return 0;
    if ((tmask & 3) != 0 && cs != 4096) return 0;
    if ((tmask & ~3) != 0 && cs != 65536) return 0;
    o += 64;
    uint16_t n_ent = rd_u16(buf + o); o += 2;
    if (n_ent == 0 || n_ent > 16) return 0;
    uint64_t first_sz = 0;
    for (uint16_t i = 0; i < n_ent; i++) {
        if (o + 1 + 32 + 8 + 2 > len) return 0;
        uint8_t ekind = buf[o];
        if (!(ekind == 1 || ekind == 2 || ekind == 4 || ekind == 8 || ekind == 16)) return 0;
        uint64_t esz = rd_u64(buf + o + 33);
        if (esz == 0) return 0;
        if (i == 0) first_sz = esz;
        o += 1 + 32 + 8;
        uint16_t sl = rd_u16(buf + o); o += 2;
        if (o + sl > len || !printable_ascii_ok(buf + o, sl)) return 0;
        o += sl;
    }
    for (int k = 0; k < 5; k++) {
        if (o + 2 > len || rd_u16(buf + o) != 0) return 0;
        o += 2;
    }
    if (o + 1 > len || buf[o] != 0) return 0;
    o += 1;
    if (o + 2 > len) return 0;
    uint16_t dl = rd_u16(buf + o); o += 2;
    if (o + dl != len || !printable_ascii_ok(buf + o, dl)) return 0;
    out->app_svn = app_svn;
    out->chunk_size = cs;
    out->tier_mask = tmask;
    out->dom_sinks_cap = sinks;
    out->data_schema = dschema;
    out->n_entries = n_ent;
    out->first_entry_size = first_sz;
    return 1;
}

/* -------------------------------------------------------------------------
 * 3. BlobRef 1 MiB 64 KiB Merkle streaming verify (OpenSSL SHA-256)
 * ------------------------------------------------------------------------- */
static int blob_merkle_cid(EVP_MD_CTX *ctx, const uint8_t *data, size_t len, size_t chunk, uint8_t out[32]) {
    uint8_t leaves[64][32];
    size_t n_leaves = 0;
    uint8_t hdr[14];
    if (chunk == 0 || (len > 0 && (len + chunk - 1) / chunk > 64)) return 0;
    memcpy(hdr, "AOSB1", 5);
    hdr[5] = 0;
    size_t off = 0;
    while (off < len || (len == 0 && n_leaves == 0)) {
        if (n_leaves >= 64) return 0;
        size_t clen = (len - off > chunk) ? chunk : (len - off);
        wr_u64(hdr + 6, (uint64_t)clen);
        unsigned int olen = 0;
        if (EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) != 1 ||
            EVP_DigestUpdate(ctx, hdr, 14) != 1 ||
            EVP_DigestUpdate(ctx, data + off, clen) != 1 ||
            EVP_DigestFinal_ex(ctx, leaves[n_leaves], &olen) != 1 || olen != 32)
            return 0;
        n_leaves++;
        off += clen;
        if (len == 0) break;
    }
    if (n_leaves == 1) {
        memcpy(out, leaves[0], 32);
        return 1;
    }
    uint8_t nhdr[10];
    memcpy(nhdr, "AOSB1", 5);
    nhdr[5] = 1;
    wr_u32(nhdr + 6, (uint32_t)n_leaves);
    unsigned int olen = 0;
    return EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) == 1 &&
           EVP_DigestUpdate(ctx, nhdr, 10) == 1 &&
           EVP_DigestUpdate(ctx, leaves[0], n_leaves * 32) == 1 &&
           EVP_DigestFinal_ex(ctx, out, &olen) == 1 && olen == 32;
}

/* -------------------------------------------------------------------------
 * 4. SIG-HYBRID-1 verify (OpenSSL 3.5.9 Ed25519 + ML-DSA-65 pure ctx="AOSTS1")
 * ------------------------------------------------------------------------- */
typedef struct {
    uint8_t stmt[40];
    uint8_t ed_pk[32];
    uint8_t ed_sig[64];
    uint8_t ml_pk[1952];
    uint8_t ml_sig[3309];
    size_t ml_sig_len;
    EVP_PKEY *ed_pkey;
} HybridFixture;

static int init_hybrid_fixture(HybridFixture *fx, EVP_MD_CTX *sha_ctx) {
    uint8_t doc[64];
    memset(doc, 0x42, sizeof(doc));
    memcpy(fx->stmt, "AOSTS1", 6);
    fx->stmt[6] = 0;
    fx->stmt[7] = 2; /* RELEASE */
    if (!sha256_buf(sha_ctx, doc, sizeof(doc), fx->stmt + 8)) return 0;

    /* Generate real Ed25519 keypair + signature */
    EVP_PKEY *ed_kp = EVP_PKEY_Q_keygen(NULL, NULL, "ED25519");
    if (!ed_kp) return 0;
    size_t pklen = 32, siglen = 64;
    if (EVP_PKEY_get_raw_public_key(ed_kp, fx->ed_pk, &pklen) != 1 || pklen != 32) return 0;
    EVP_MD_CTX *sctx = EVP_MD_CTX_new();
    if (!sctx || EVP_DigestSignInit_ex(sctx, NULL, NULL, NULL, NULL, ed_kp, NULL) != 1 ||
        EVP_DigestSign(sctx, fx->ed_sig, &siglen, fx->stmt, 40) != 1 || siglen != 64)
        return 0;
    EVP_MD_CTX_free(sctx);
    EVP_PKEY_free(ed_kp);
    fx->ed_pkey = EVP_PKEY_new_raw_public_key(EVP_PKEY_ED25519, NULL, fx->ed_pk, 32);
    if (!fx->ed_pkey) return 0;

    /* Generate real FIPS 204 ML-DSA-65 keypair + pure-mode ctx="AOSTS1" signature */
    EVP_PKEY *ml_kp = EVP_PKEY_Q_keygen(NULL, NULL, "ML-DSA-65");
    if (!ml_kp) return 0;
    size_t mlpk_len = sizeof(fx->ml_pk);
    if (EVP_PKEY_get_raw_public_key(ml_kp, fx->ml_pk, &mlpk_len) != 1 || mlpk_len != 1952) return 0;
    EVP_PKEY_CTX *vctx = EVP_PKEY_CTX_new_from_pkey(NULL, ml_kp, NULL);
    EVP_SIGNATURE *alg = EVP_SIGNATURE_fetch(NULL, "ML-DSA-65", NULL);
    if (!vctx || !alg) return 0;
    static const uint8_t ctx_str[6] = {'A', 'O', 'S', 'T', 'S', '1'};
    OSSL_PARAM params[2] = {
        OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, (void *)ctx_str, 6),
        OSSL_PARAM_construct_end()
    };
    fx->ml_sig_len = sizeof(fx->ml_sig);
    if (EVP_PKEY_sign_message_init(vctx, alg, params) != 1 ||
        EVP_PKEY_sign(vctx, fx->ml_sig, &fx->ml_sig_len, fx->stmt, 40) != 1)
        return 0;
    EVP_SIGNATURE_free(alg);
    EVP_PKEY_CTX_free(vctx);
    EVP_PKEY_free(ml_kp);
    return 1;
}

BPK_NOINLINE
static int verify_hybrid_once(const HybridFixture *fx, EVP_MD_CTX *ed_ctx, EVP_SIGNATURE *ml_alg) {
    /* 1. Ed25519 verify */
    if (EVP_DigestVerifyInit_ex(ed_ctx, NULL, NULL, NULL, NULL, fx->ed_pkey, NULL) != 1 ||
        EVP_DigestVerify(ed_ctx, fx->ed_sig, 64, fx->stmt, 40) != 1)
        return 0;
    /* 2. ML-DSA-65 on-the-fly public key import + verify (per Section 6.5: no cached expanded pk) */
    EVP_PKEY *ml_pk = EVP_PKEY_new_raw_public_key_ex(NULL, "ML-DSA-65", NULL, fx->ml_pk, 1952);
    if (!ml_pk) return 0;
    EVP_PKEY_CTX *pctx = EVP_PKEY_CTX_new_from_pkey(NULL, ml_pk, NULL);
    static const uint8_t ctx_str[6] = {'A', 'O', 'S', 'T', 'S', '1'};
    OSSL_PARAM params[2] = {
        OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, (void *)ctx_str, 6),
        OSSL_PARAM_construct_end()
    };
    int ok = pctx &&
             EVP_PKEY_verify_message_init(pctx, ml_alg, params) == 1 &&
             EVP_PKEY_verify(pctx, fx->ml_sig, fx->ml_sig_len, fx->stmt, 40) == 1;
    EVP_PKEY_CTX_free(pctx);
    EVP_PKEY_free(ml_pk);
    return ok;
}

/* -------------------------------------------------------------------------
 * 5. HKDF-SHA256 derive-subkey (reusable OpenSSL EVP_KDF_CTX vs pinned crypto_safe KAT)
 * ------------------------------------------------------------------------- */
static int kdf_derive_once(EVP_KDF_CTX *kctx, const OSSL_PARAM *params, const uint8_t exp[32]) {
    uint8_t out[32];
    EVP_KDF_CTX_reset(kctx);
    return EVP_KDF_derive(kctx, out, 32, params) == 1 && memcmp(out, exp, 32) == 0;
}

/* -------------------------------------------------------------------------
 * 6. 64-service Kahn DAG start-plan ordering (CSR + binary min-heap)
 * ------------------------------------------------------------------------- */
typedef struct {
    int64_t dom_id;
    int req_cnt;
    int64_t reqs[2];
} CInitSvc;

BPK_NOINLINE
static int kahn_64svc(const CInitSvc *svcs, int n, int64_t *out) {
    int64_t doms[64];
    int indeg[64], head[64], heap[64], eto[128], enext[128];
    for (int i = 0; i < n; i++) { doms[i] = svcs[i].dom_id; indeg[i] = 0; head[i] = -1; }
    int ec = 0;
    for (int i = 0; i < n; i++) {
        for (int j = 0; j < svcs[i].req_cnt; j++) {
            int64_t req = svcs[i].reqs[j];
            int lo = 0, hi = n - 1, ridx = -1;
            while (lo <= hi) {
                int mid = (lo + hi) >> 1;
                if (doms[mid] == req) { ridx = mid; break; }
                if (doms[mid] < req) lo = mid + 1; else hi = mid - 1;
            }
            if (ridx < 0) return -1;
            eto[ec] = i;
            enext[ec] = head[ridx];
            head[ridx] = ec++;
            indeg[i]++;
        }
    }
    int hsz = 0;
    for (int i = 0; i < n; i++) if (indeg[i] == 0) heap[hsz++] = i;
    int emitted = 0;
    while (hsz > 0) {
        int u = heap[0];
        int last = heap[--hsz];
        if (hsz > 0) {
            int pos = 0;
            for (;;) {
                int l = (pos << 1) + 1;
                if (l >= hsz) break;
                int r = l + 1;
                int best = (r < hsz && heap[r] < heap[l]) ? r : l;
                if (last <= heap[best]) break;
                heap[pos] = heap[best];
                pos = best;
            }
            heap[pos] = last;
        }
        out[emitted++] = doms[u];
        for (int e = head[u]; e >= 0; e = enext[e]) {
            int v = eto[e];
            if (--indeg[v] == 0) {
                int pos = hsz++;
                while (pos > 0) {
                    int par = (pos - 1) >> 1;
                    if (heap[par] <= v) break;
                    heap[pos] = heap[par];
                    pos = par;
                }
                heap[pos] = v;
            }
        }
    }
    return emitted == n ? n : -1;
}

int main(void) {
    EVP_MD_CTX *sha_ctx = EVP_MD_CTX_new();
    if (!sha_ctx) return 1;

    /* Independent golden Alien BlobRef CIDs (from os.boot_blob/bpk-blob-cid) */
    static const uint8_t golden_cid1m[32] = {
        0xec,0x71,0x17,0x2f,0xd7,0x69,0xaf,0x0e,0x46,0x12,0xa9,0x49,0x30,0xc2,0x29,0xac,
        0x92,0x1b,0x17,0x8c,0xbc,0x34,0xbd,0x6c,0x6e,0x16,0x83,0x17,0xeb,0x0e,0x26,0xb6
    };
    static const uint8_t golden_cid4k[32] = {
        0x14,0x15,0xe5,0x45,0xef,0x99,0x39,0x1d,0x22,0xc0,0x0a,0xe2,0x34,0xec,0x77,0xdf,
        0xfa,0x10,0x25,0x34,0xbc,0xb3,0x98,0x84,0xd6,0x10,0x57,0xca,0xbf,0x20,0x10,0x9f
    };

    /* Independent golden Alien AOSA1 digest (163-byte canonical wire from os.boot_codec/bpk-aosa1-encode) */
    static const uint8_t golden_aosa1_sha[32] = {
        0x1f,0x7b,0x4e,0x7d,0x49,0x7c,0xde,0xcd,0x18,0x91,0xf5,0xcd,0x9e,0x44,0x48,0x7e,
        0x23,0xe6,0x1e,0x35,0xd6,0x98,0x39,0x74,0xf1,0x0d,0xe0,0x4f,0xb1,0x46,0xa6,0x23
    };

    /* Boundary self-checks matching lib/os/boot_access.aln Section 3.2 (accepted upper bounds + rejections) */
    if (root5_slot_bootable(1, 0, 1) != 0 || root5_slot_bootable(2, 8, 1) != 0 ||
        root5_slot_bootable(1, 1, 1) != 1 || root5_slot_bootable(2, 7, 1) != 1 ||
        root8_confirm_ok(2, 4097, 4097, 0, 2000, 1000, 500) != 0 ||
        root8_confirm_ok(2, 4096, 4096, 0, BA_MAX_ID, BA_MAX_ID - 500, 500) != 1 ||
        root8_confirm_ok(2, 1, 1, 0, 0, 0, 0) != 0 ||
        root14_launch_ok(1, 1, 1, 2, 1, 0, 1, 1, 4, 4, 0, 0, 0, 0, 0, 5, 32, 1, 0) != 1 ||
        root16_svc_step(4, 6, 0) != 0 || root17_restart_action(1, 4, 1, 0, 1, 3) != 2)
        return 1;

    /* Payloads & fixtures verified against independent golden Alien CIDs */
    uint8_t *pay1m = (uint8_t *)malloc(1048576);
    uint8_t pay4k[4096];
    if (!pay1m) return 1;
    memset(pay1m, 65, 1048576);
    memset(pay4k, 67, 4096);
    uint8_t cid1m[32], cid4k[32];
    if (!blob_merkle_cid(sha_ctx, pay1m, 1048576, 65536, cid1m) || memcmp(cid1m, golden_cid1m, 32) != 0) return 1;
    if (!blob_merkle_cid(sha_ctx, pay4k, 4096, 65536, cid4k) || memcmp(cid4k, golden_cid4k, 32) != 0) return 1;

    uint8_t aosa1_w[256], aosa1_bad[256], aosa1_bad_dig[32];
    size_t aosa1_len = build_aosa1_fixture(aosa1_w, cid4k);
    uint8_t aosa1_dig[32];
    if (aosa1_len != 163 || !sha256_buf(sha_ctx, aosa1_w, aosa1_len, aosa1_dig) ||
        memcmp(aosa1_dig, golden_aosa1_sha, 32) != 0)
        return 1;
    /* Negative AOSA1 checks: invalid entry kind 3 AND truncated symbol with matching digest pin */
    memcpy(aosa1_bad, aosa1_w, aosa1_len);
    aosa1_bad[8 + 2 + 19 + 64 + 2] = 3;
    Aosa1Decoded dec_chk;
    if (!sha256_buf(sha_ctx, aosa1_bad, aosa1_len, aosa1_bad_dig) ||
        aosa1_decode_and_pin(sha_ctx, aosa1_bad, aosa1_len, aosa1_bad_dig, &dec_chk) != 0)
        return 1;
    size_t trunc_len = 8 + 2 + 19 + 64 + 2 + 1 + 32 + 8 + 2;
    if (!sha256_buf(sha_ctx, aosa1_w, trunc_len, aosa1_bad_dig) ||
        aosa1_decode_and_pin(sha_ctx, aosa1_w, trunc_len, aosa1_bad_dig, &dec_chk) != 0)
        return 1;

    HybridFixture hfx;
    if (!init_hybrid_fixture(&hfx, sha_ctx)) { fprintf(stderr, "init_hybrid_fixture failed\n"); return 1; }
    EVP_MD_CTX *ed_ctx = EVP_MD_CTX_new();
    EVP_SIGNATURE *ml_alg = EVP_SIGNATURE_fetch(NULL, "ML-DSA-65", NULL);
    if (!ed_ctx || !ml_alg) return 1;
    /* Positive control + negative ML-DSA-65 context-separation check (setup must succeed on both!) */
    {
        EVP_PKEY *ml_pk = EVP_PKEY_new_raw_public_key_ex(NULL, "ML-DSA-65", NULL, hfx.ml_pk, 1952);
        EVP_PKEY_CTX *pctx_ok = ml_pk ? EVP_PKEY_CTX_new_from_pkey(NULL, ml_pk, NULL) : NULL;
        EVP_PKEY_CTX *pctx_bad = ml_pk ? EVP_PKEY_CTX_new_from_pkey(NULL, ml_pk, NULL) : NULL;
        static const uint8_t good_ctx[6] = {'A', 'O', 'S', 'T', 'S', '1'};
        static const uint8_t bad_ctx[6] = {'W', 'R', 'O', 'N', 'G', '!'};
        OSSL_PARAM gp[2] = {
            OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, (void *)good_ctx, 6),
            OSSL_PARAM_construct_end()
        };
        OSSL_PARAM bp[2] = {
            OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, (void *)bad_ctx, 6),
            OSSL_PARAM_construct_end()
        };
        int setup_ok = ml_pk && pctx_ok && pctx_bad &&
                       EVP_PKEY_verify_message_init(pctx_ok, ml_alg, gp) == 1 &&
                       EVP_PKEY_verify_message_init(pctx_bad, ml_alg, bp) == 1;
        int pos_res = setup_ok ? EVP_PKEY_verify(pctx_ok, hfx.ml_sig, hfx.ml_sig_len, hfx.stmt, 40) : -1;
        int neg_res = setup_ok ? EVP_PKEY_verify(pctx_bad, hfx.ml_sig, hfx.ml_sig_len, hfx.stmt, 40) : -1;
        EVP_PKEY_CTX_free(pctx_ok);
        EVP_PKEY_CTX_free(pctx_bad);
        EVP_PKEY_free(ml_pk);
        if (!setup_ok || pos_res != 1 || neg_res != 0) return 1;
    }

    /* KDF fixture matching bpk_bench.aln pinned crypto_safe KAT with reusable EVP_KDF_CTX */
    uint8_t kdf_seed[32], app_h[32];
    if (!sha256_buf(sha_ctx, (const uint8_t *)"BPK-BENCH-SEED", 14, kdf_seed)) return 1;
    if (!sha256_buf(sha_ctx, (const uint8_t *)"example.alienos.svc", 19, app_h)) return 1;
    uint8_t kdf_info[64];
    size_t ilen = 0;
    memcpy(kdf_info + ilen, "gcm-siv256\0AOSHK1\0app", 21); ilen += 21;
    kdf_info[ilen++] = 1;
    wr_u64(kdf_info + ilen, 3); ilen += 8;
    memcpy(kdf_info + ilen, app_h, 32); ilen += 32;
    static const uint8_t exp_kdf[32] = {
        0xdb,0xe0,0x38,0x2d,0xa9,0x1e,0xee,0x6a,0xf0,0x57,0xaa,0x63,0x11,0xaf,0x21,0x18,
        0xaa,0x4c,0x3e,0x12,0xd5,0x1b,0xf6,0xb4,0x1a,0xfd,0xfc,0x2a,0xd5,0x50,0xa8,0x34
    };
    static const char kdf_salt[] = "alien.crypto_safe.v1";
    static char kdf_digest[] = "SHA256";
    OSSL_PARAM kdf_params[5] = {
        OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, kdf_digest, 0),
        OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, (void *)kdf_seed, 32),
        OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, (void *)kdf_salt, sizeof(kdf_salt) - 1),
        OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_INFO, (void *)kdf_info, ilen),
        OSSL_PARAM_construct_end()
    };
    EVP_KDF *kdf = EVP_KDF_fetch(NULL, "HKDF", NULL);
    EVP_KDF_CTX *kctx = kdf ? EVP_KDF_CTX_new(kdf) : NULL;
    if (!kctx) return 1;

    /* 64-service DAG fixture matching bpk_bench.aln mk-64-svcs */
    CInitSvc svcs[64];
    for (int k = 0; k < 64; k++) {
        svcs[k].dom_id = 3 + k;
        if (k == 0) svcs[k].req_cnt = 0;
        else if (k == 1) { svcs[k].req_cnt = 1; svcs[k].reqs[0] = 3; }
        else { svcs[k].req_cnt = 2; svcs[k].reqs[0] = 3 + (k / 2); svcs[k].reqs[1] = 2 + k; }
    }

    int64_t s1[60], s2[50], s3[25], s4[40], s5[50], s6[40];

    /* 1. roots_5_ns */
    for (int w = 0; w < 5; w++) if (bench_roots5(20000) != 20000) return 2;
    for (int i = 0; i < 60; i++) {
        uint64_t t0 = now_ns();
        int r = bench_roots5(20000);
        uint64_t dt = now_ns() - t0;
        if (r != 20000) return 2;
        s1[i] = (int64_t)((dt * 100ULL) / 20000ULL);
    }
    qsort(s1, 60, sizeof(int64_t), cmp_i64);

    /* 2. aosa1_decode_us */
    Aosa1Decoded aosa_out;
    for (int w = 0; w < 5; w++) for (int j = 0; j < 200; j++) if (!aosa1_decode_and_pin(sha_ctx, aosa1_w, aosa1_len, aosa1_dig, &aosa_out) || aosa_out.first_entry_size != 4096) return 3;
    for (int i = 0; i < 50; i++) {
        uint64_t t0 = now_ns();
        int ok = 0;
        for (int j = 0; j < 200; j++) ok += (aosa1_decode_and_pin(sha_ctx, aosa1_w, aosa1_len, aosa1_dig, &aosa_out) && aosa_out.n_entries == 1);
        uint64_t dt = now_ns() - t0;
        if (ok != 200) return 3;
        s2[i] = (int64_t)((dt * 100ULL) / 200ULL);
    }
    qsort(s2, 50, sizeof(int64_t), cmp_i64);

    /* 3. blob_1m_ms */
    uint8_t got_cid[32];
    for (int w = 0; w < 3; w++) if (!blob_merkle_cid(sha_ctx, pay1m, 1048576, 65536, got_cid) || memcmp(got_cid, golden_cid1m, 32) != 0) return 4;
    for (int i = 0; i < 25; i++) {
        uint64_t t0 = now_ns();
        int ok = blob_merkle_cid(sha_ctx, pay1m, 1048576, 65536, got_cid) && memcmp(got_cid, golden_cid1m, 32) == 0;
        uint64_t dt = now_ns() - t0;
        if (!ok) return 4;
        s3[i] = (int64_t)(dt * 100ULL);
    }
    qsort(s3, 25, sizeof(int64_t), cmp_i64);

    /* 4. sig_hybrid_verify_us */
    for (int w = 0; w < 3; w++) for (int j = 0; j < 5; j++) if (!verify_hybrid_once(&hfx, ed_ctx, ml_alg)) return 5;
    for (int i = 0; i < 40; i++) {
        uint64_t t0 = now_ns();
        int ok = 0;
        for (int j = 0; j < 5; j++) ok += verify_hybrid_once(&hfx, ed_ctx, ml_alg);
        uint64_t dt = now_ns() - t0;
        if (ok != 5) return 5;
        s4[i] = (int64_t)((dt * 100ULL) / 5ULL);
    }
    qsort(s4, 40, sizeof(int64_t), cmp_i64);

    /* 5. kdf_derive_subkey_us */
    for (int w = 0; w < 5; w++) for (int j = 0; j < 500; j++) if (!kdf_derive_once(kctx, kdf_params, exp_kdf)) return 6;
    for (int i = 0; i < 50; i++) {
        uint64_t t0 = now_ns();
        int ok = 0;
        for (int j = 0; j < 500; j++) ok += kdf_derive_once(kctx, kdf_params, exp_kdf);
        uint64_t dt = now_ns() - t0;
        if (ok != 500) return 6;
        s5[i] = (int64_t)((dt * 100ULL) / 500ULL);
    }
    qsort(s5, 50, sizeof(int64_t), cmp_i64);

    /* 6. os_init_64svc_plan_us */
    int64_t plan_out[64];
    for (int w = 0; w < 5; w++) for (int j = 0; j < 20; j++) if (kahn_64svc(svcs, 64, plan_out) != 64) return 7;
    for (int i = 0; i < 40; i++) {
        uint64_t t0 = now_ns();
        int ok = 0;
        for (int j = 0; j < 20; j++) ok += (kahn_64svc(svcs, 64, plan_out) == 64);
        uint64_t dt = now_ns() - t0;
        if (ok != 20) return 7;
        s6[i] = (int64_t)((dt * 100ULL) / 20ULL);
    }
    qsort(s6, 40, sizeof(int64_t), cmp_i64);

    printf("{\n  \"c_openssl_ref\": {\n");
    printf("    \"compiler\": \"gcc -O3 -march=native + %s\",\n", OpenSSL_version(OPENSSL_VERSION));
    emit_metric("roots_5_ns", s1, 60, 1, 20000, 1);
    emit_metric("aosa1_decode_us", s2, 50, 1000, 200, 1);
    emit_metric("blob_1m_ms", s3, 25, 1000000, 1, 1);
    emit_metric("sig_hybrid_verify_us", s4, 40, 1000, 5, 1);
    emit_metric("kdf_derive_subkey_us", s5, 50, 1000, 500, 1);
    emit_metric("os_init_64svc_plan_us", s6, 40, 1000, 20, 0);
    printf("  }\n}\n");

    EVP_KDF_CTX_free(kctx);
    EVP_KDF_free(kdf);
    EVP_SIGNATURE_free(ml_alg);
    EVP_MD_CTX_free(ed_ctx);
    EVP_PKEY_free(hfx.ed_pkey);
    EVP_MD_CTX_free(sha_ctx);
    free(pay1m);
    return 0;
}
