/* bench/alien_os/rivals/alienvault_c_ref.c -- Fair, KAT-Verified C11 -O3 + OpenSSL 3.5.9 Twin for
 * AlienKey Credential Vault & Blind Agent Auth Benchmarks.
 *
 * Compiles with: gcc -O3 -march=native -Wall -Wextra -Werror bench/alien_os/rivals/alienvault_c_ref.c -lcrypto -o ...
 * Implements exact same-work twins (zero unfair constant-folding, zero unchecked crypto, reused KDF ctx):
 *   1. roots18   : ALL 18 scalar access/lease/publish/unlock predicates with runtime-varying inputs
 *                  (identical check work & exact checksum parity vs lib/os/vault_access.aln).
 *   2. siv       : RFC 8452 KAT-verified AES-256-GCM-SIV 256 B seal+open + HKDF-Expand-Only DEK
 *                  (reused EVP_KDF_CTX) + OPENSSL_cleanse (checked decrypt + memcmp).
 *   3. gcm       : Separate labeled OpenSSL 3.5.9 AES-256-GCM 256 B reference row.
 *   4. blind     : Two-phase blind auth cut (Phase 1 Root 12 + prefetched-ctx EVP SHA-256 + Phase 3
 *                  Root 17 + prefetched-ctx EVP SHA-256 hash-chained audit head update) with runtime-varying inputs.
 *   5. argon2    : OpenSSL 3.5.9 EVP_KDF ARGON2ID (19456 KiB, t=2, p=1, single-threaded).
 *   6. version   : Prints OpenSSL_version(OPENSSL_VERSION).
 *
 * Specification: docs/ALIEN-OS-VAULT-DESIGN.md Section 8 (Wave av-4 / Track 3 maturation).
 */

#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include <openssl/core_names.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/kdf.h>
#include <openssl/params.h>

#define VLT_MAX_ID 4503599627370495LL

static volatile uint64_t g_sink = 0;

static inline double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static inline int valid_id(int64_t x) { return x >= 1 && x <= VLT_MAX_ID; }
static inline int valid_ts(int64_t x) { return x >= 0 && x <= VLT_MAX_ID; }
static inline int flag_p(int64_t x) { return x == 0 || x == 1; }
static inline int app_dom_p(int64_t d) { return (d >= 3 && d <= 13) || (d >= 64 && d <= 1048575); }
static inline int lease_time_ok(int64_t nm, int64_t em) { return valid_id(nm) && valid_id(em) && nm <= em; }
static inline int cat_kind_ok(int64_t c, int64_t k, int64_t d) {
    return (c == 1 && k >= 1 && k <= 5 && d == 0) ||
           (c == 2 && (k == 6 || k == 7) && flag_p(d)) ||
           (c == 3 && k >= 8 && k <= 11 && flag_p(d));
}
static inline int action_rcpt_ok(int64_t rv, int64_t ru, int64_t rcd, int64_t rtk, int64_t ro, int64_t eo,
                                 int64_t ram, int64_t rem, int64_t rbe, int64_t rle, int64_t rde,
                                 int64_t rdec, int64_t nm, int64_t rexp) {
    return rv == 1 && ru == 1 && rcd == 18 && rtk == 7 && ro == eo && ram == 1 && rem == 1 &&
           rbe == 1 && rle == 1 && rde == 1 && rdec == 1 && lease_time_ok(nm, rexp);
}

/* All 18 roots declared noinline with full parameter lists matching lib/os/vault_access.aln! */
__attribute__((noinline)) static int r01_valid_id(int64_t x) { return valid_id(x); }
__attribute__((noinline)) static int r02_valid_ts(int64_t x) { return valid_ts(x); }
__attribute__((noinline)) static int r03_flag_p(int64_t x) { return flag_p(x); }
__attribute__((noinline)) static int r04_lease_time(int64_t nm, int64_t em) { return lease_time_ok(nm, em); }
__attribute__((noinline)) static int r05_unlocked(int64_t b, int64_t lb, int64_t ds, int64_t vs,
                                                  int64_t le, int64_t lle, int64_t qs, int64_t fro) {
    return valid_id(b) && b == lb && ds == 1 && vs == 1 && valid_id(le) && le == lle && qs == 0 && fro == 0;
}
__attribute__((noinline)) static int r06_unlock_admit(int64_t nm, int64_t bu, int64_t fs, int64_t pl,
                                                      int64_t ds, int64_t vs, int64_t qs, int64_t fro) {
    return valid_ts(nm) && nm < VLT_MAX_ID && valid_ts(bu) && nm >= bu && fs >= 0 && fs <= 1000 &&
           pl >= 1 && pl <= 128 && ds == 1 && (vs == 0 || vs == 2) && qs == 0 && fro == 0;
}
__attribute__((noinline)) static int r07_entry_crud(int64_t cd, int64_t cu, int64_t op, int64_t unl,
    int64_t oc, int64_t c, int64_t ck, int64_t od, int64_t d, int64_t tv, int64_t mou,
    int64_t rv, int64_t ru, int64_t rcd, int64_t rtk, int64_t ro, int64_t ram, int64_t rem,
    int64_t rbe, int64_t rle, int64_t rde, int64_t rdec, int64_t nm, int64_t rexp) {
    int nr = (oc == 1 || c == 1 || op == 4 || op == 8 || op == 64 || od == 1 || d == 1);
    return cd == 19 && cu == 0 && unl == 1 && (op == 1 || op == 2 || op == 4 || op == 8 || op == 64) &&
           oc >= 0 && oc <= 3 && flag_p(od) && cat_kind_ok(c, ck, d) && tv == 1 && flag_p(mou) &&
           (op != 2 || mou == 1) &&
           (!nr || action_rcpt_ok(rv, ru, rcd, rtk, ro, op, ram, rem, rbe, rle, rde, rdec, nm, rexp));
}
__attribute__((noinline)) static int r08_reveal(int64_t cd, int64_t cu, int64_t unl, int64_t ck, int64_t ti,
    int64_t rv, int64_t ru, int64_t rcd, int64_t rtk, int64_t ro, int64_t ram, int64_t rem,
    int64_t rbe, int64_t rle, int64_t rde, int64_t rdec, int64_t nm, int64_t rexp) {
    return cd == 19 && cu == 0 && unl == 1 && flag_p(ti) &&
           (ck == 5 || ck == 6 || ck == 7 || ck == 8 || ck == 10 || ck == 11) &&
           (ck != 10 || ti == 1) &&
           action_rcpt_ok(rv, ru, rcd, rtk, ro, 16, ram, rem, rbe, rle, rde, rdec, nm, rexp);
}
__attribute__((noinline)) static int r09_consent_admit(int64_t ad, int64_t aa, int64_t ais, int64_t c,
    int64_t ed, int64_t ck, int64_t am, int64_t ru, int64_t rt, int64_t tl, int64_t unl, int64_t tot, int64_t al) {
    return app_dom_p(ad) && ad != 5 && ais == 0 && aa == 1 && ed == 1 && unl == 1 &&
           ru >= 1 && ru <= 8 && rt >= 1 && rt <= 900000 && tl >= 1 && tl <= 96 &&
           tot >= 0 && tot < 16 && al >= 0 && al < 4 &&
           ((c == 3 && ck == 8 && am == 1) || (c == 3 && ck == 9 && am == 2 && ru == 1) ||
            (c == 3 && ck == 10 && am == 3) || (c == 3 && ck == 11 && am == 4) ||
            (c == 2 && (ck == 6 || ck == 7) && am == 5));
}
__attribute__((noinline)) static int r10_lease_mint(int64_t rv, int64_t ru, int64_t rcd, int64_t rtk,
    int64_t ram, int64_t rbe, int64_t rle, int64_t rde, int64_t rdec, int64_t st, int64_t nm, int64_t rexp,
    int64_t mexp, int64_t pmu, int64_t pmt, int64_t ad, int64_t aa, int64_t ais, int64_t c, int64_t ed,
    int64_t ck, int64_t am, int64_t rqu, int64_t rqt, int64_t cu, int64_t ct, int64_t tl, int64_t unl,
    int64_t tot, int64_t al) {
    return rv == 1 && ru == 1 && rcd == 18 && rtk == 6 && ram == 1 && rbe == 1 && rle == 1 && rde == 1 &&
           rdec == 1 && lease_time_ok(nm, rexp) && ct >= 1 && ct <= 900000 &&
           nm <= VLT_MAX_ID - ct && mexp == nm + ct && pmu >= 1 && pmu <= 8 && pmt >= 1 && pmt <= 900000 &&
           cu >= 1 && cu <= pmu && cu <= rqu && ct <= pmt && ct <= rqt &&
           ((st == 1 && cu == 1 && ct <= 300000) || (st == 2 && am != 2 && cu <= 3 && ct <= 900000)) &&
           r09_consent_admit(ad, aa, ais, c, ed, ck, am, rqu, rqt, tl, unl, tot, al);
}
__attribute__((noinline)) static int r11_lease_live(
    int64_t b, int64_t lb, int64_t le, int64_t lle, int64_t de, int64_t lde, int64_t pe, int64_t lpe,
    int64_t la, int64_t ad, int64_t lad, int64_t ag, int64_t lag, int64_t eid, int64_t leid,
    int64_t pv, int64_t lpv, int64_t lm, int64_t rm, int64_t uc, int64_t mu, int64_t nm, int64_t em,
    int64_t ds, int64_t vs, int64_t qs, int64_t fro) {
    return valid_id(b) && b == lb && valid_id(le) && le == lle && valid_id(de) && de == lde &&
           valid_id(pe) && pe == lpe && la == 1 && valid_id(ad) && ad == lad && valid_id(ag) && ag == lag &&
           valid_id(eid) && eid == leid && valid_id(pv) && pv == lpv &&
           lm >= 1 && lm <= 5 && lm == rm && uc >= 0 && mu >= 1 && mu <= 8 && uc < mu &&
           ds == 1 && vs == 1 && qs == 0 && fro == 0 && lease_time_ok(nm, em);
}
__attribute__((noinline)) static int r12_blind_browser(
    int64_t b, int64_t lb, int64_t le, int64_t lle, int64_t de, int64_t lde, int64_t pe, int64_t lpe,
    int64_t la, int64_t ad, int64_t lad, int64_t ag, int64_t lag, int64_t eid, int64_t leid,
    int64_t pv, int64_t lpv, int64_t lm, int64_t rm, int64_t uc, int64_t mu, int64_t nm, int64_t em,
    int64_t ds, int64_t vs, int64_t qs, int64_t fro,
    int64_t ddh, int64_t ih, int64_t tf, int64_t tv, int64_t om, int64_t tsm, int64_t navm, int64_t dgm,
    int64_t td, int64_t ck, int64_t aom, int64_t apm, int64_t mp, int64_t cm, int64_t ti,
    int64_t rpm, int64_t cdc, int64_t chm) {
    return r11_lease_live(b, lb, le, lle, de, lde, pe, lpe, la, ad, lad, ag, lag, eid, leid, pv, lpv,
                          lm, rm, uc, mu, nm, em, ds, vs, qs, fro) &&
           ddh == 1 && ih == 1 && tf == 1 && tv == 1 && om == 1 && tsm == 1 && navm == 1 && dgm == 1 && td == 0 &&
           ((rm == 1 && ck == 1 && aom == 1 && apm == 1 && mp == 1 && cm == 1) ||
            (rm == 3 && ck == 2 && aom == 1 && apm == 1 && mp == 1 && cm == 1 && ti == 1) ||
            (rm == 2 && rpm == 1 && cdc == 1 && chm == 1));
}
__attribute__((noinline)) static int r13_blind_net(
    int64_t b, int64_t lb, int64_t le, int64_t lle, int64_t de, int64_t lde, int64_t pe, int64_t lpe,
    int64_t la, int64_t ad, int64_t lad, int64_t ag, int64_t lag, int64_t eid, int64_t leid,
    int64_t pv, int64_t lpv, int64_t lm, int64_t rm, int64_t uc, int64_t mu, int64_t nm, int64_t em,
    int64_t ds, int64_t vs, int64_t qs, int64_t fro,
    int64_t tm, int64_t sni, int64_t dok, int64_t sok, int64_t rh, int64_t mr, int64_t om, int64_t pm,
    int64_t mo, int64_t nca, int64_t bo) {
    return r11_lease_live(b, lb, le, lle, de, lde, pe, lpe, la, ad, lad, ag, lag, eid, leid, pv, lpv,
                          lm, 4, uc, mu, nm, em, ds, vs, qs, fro) &&
           rm == 4 && (tm == 1 || tm == 2) && sni == 1 && dok == 1 && sok == 1 && rh == 0 && mr == 0 &&
           om == 1 && pm == 1 && mo == 1 && nca == 1 && bo == 1;
}
__attribute__((noinline)) static int r14_blind_app(
    int64_t b, int64_t lb, int64_t le, int64_t lle, int64_t de, int64_t lde, int64_t pe, int64_t lpe,
    int64_t la, int64_t ad, int64_t lad, int64_t ag, int64_t lag, int64_t eid, int64_t leid,
    int64_t pv, int64_t lpv, int64_t lm, int64_t rm, int64_t uc, int64_t mu, int64_t nm, int64_t em,
    int64_t ds, int64_t vs, int64_t qs, int64_t fro,
    int64_t td, int64_t ltd, int64_t tg, int64_t ltg, int64_t tu, int64_t tc, int64_t am, int64_t sr, int64_t cb) {
    return r11_lease_live(b, lb, le, lle, de, lde, pe, lpe, la, ad, lad, ag, lag, eid, leid, pv, lpv,
                          lm, 5, uc, mu, nm, em, ds, vs, qs, fro) &&
           rm == 5 && app_dom_p(td) && td != ad && td == ltd && valid_id(tg) && tg == ltg &&
           tu == 0 && tc == 1 && am == 1 && sr == 1 && cb == 1;
}
__attribute__((noinline)) static int r15_os_cred(int64_t cd, int64_t unl, int64_t ck, int64_t om, int64_t oa,
    int64_t rv, int64_t ru, int64_t rcd, int64_t rtk, int64_t ro, int64_t ram, int64_t rem,
    int64_t rbe, int64_t rle, int64_t rde, int64_t rdec, int64_t nm, int64_t rexp) {
    if (!(unl == 1 && flag_p(om) && flag_p(oa))) return 0;
    if (ck == 1 && cd == 1 && oa == 1) return 1;
    if (ck == 2 && (cd == 1 || cd == 3) && om == 1 && oa == 1) return 1;
    if (ck == 3 && cd == 43 && om == 1 && oa == 1) return 1;
    if (ck == 4) return cd == 18 && action_rcpt_ok(rv, ru, rcd, rtk, ro, 32, ram, rem, rbe, rle, rde, rdec, nm, rexp);
    return 0;
}
__attribute__((noinline)) static int r16_profile_matrix(int64_t pid, int64_t hvm, int64_t hngv, int64_t tpm, int64_t wd) {
    if (!(flag_p(hvm) && flag_p(hngv) && flag_p(tpm) && flag_p(wd) && hngv == 0)) return 0;
    if (pid == 0 || pid == 1 || pid == 2 || pid == 3 || pid == 7 || pid == 8 || pid == 9)
        return hvm == 0 && tpm == 0 && wd == 0;
    if (pid == 4 || pid == 6 || pid == 11) return hvm == 1 && wd == 0;
    if (pid == 5) return hvm == 1 && tpm == 0 && wd == 1;
    if (pid == 10) return hvm == 1 && tpm == 1 && wd == 0;
    return 0;
}
__attribute__((noinline)) static int r17_publish_commit(
    int64_t ps, int64_t b, int64_t lb, int64_t le, int64_t lle, int64_t de, int64_t lde,
    int64_t ds, int64_t vs, int64_t qs, int64_t fro, int64_t rev, int64_t nm, int64_t em,
    int64_t ad, int64_t lad, int64_t ag, int64_t lag, int64_t bg, int64_t lbg, int64_t eid, int64_t leid,
    int64_t pv, int64_t lpv, int64_t pe, int64_t lpe, int64_t td, int64_t ltd, int64_t tg, int64_t ltg,
    int64_t se, int64_t lse, int64_t lm, int64_t rm, int64_t tse) {
    return ps == 1 && ds == 1 && vs == 1 && qs == 0 && fro == 0 && rev == 0 &&
           lease_time_ok(nm, em) && lm >= 1 && lm <= 5 && lm == rm && flag_p(tse) &&
           valid_id(b) && b == lb && valid_id(le) && le == lle && valid_id(de) && de == lde &&
           valid_id(ad) && ad == lad && valid_id(ag) && ag == lag && valid_id(bg) && bg == lbg &&
           valid_id(eid) && eid == leid && valid_id(pv) && pv == lpv && valid_id(pe) && pe == lpe &&
           valid_id(td) && td == ltd && valid_id(tg) && tg == ltg && valid_id(se) && se == lse &&
           (lm != 3 || tse == 1);
}
__attribute__((noinline)) static int r18_unlock_install(
    int64_t aid, int64_t laid, int64_t ast, int64_t au, int64_t b, int64_t lb, int64_t le, int64_t lle,
    int64_t de, int64_t lde, int64_t ieg, int64_t lieg, int64_t bg, int64_t lbg, int64_t vg, int64_t lvg,
    int64_t ide, int64_t ds, int64_t vs, int64_t qs, int64_t fro) {
    return ast == 1 && au == 1 && ide == 1 && ds == 1 && (vs == 0 || vs == 2) && qs == 0 && fro == 0 &&
           valid_id(aid) && aid == laid && valid_id(b) && b == lb && valid_id(le) && le == lle &&
           valid_id(de) && de == lde && valid_id(ieg) && ieg == lieg && valid_id(bg) && bg == lbg &&
           valid_id(vg) && vg == lvg;
}

/* RFC 8452 Appendix C.2 AES-256-GCM-SIV KAT (mandatory before timing!). */
static int verify_rfc8452_kat(EVP_CIPHER *siv) {
    static const uint8_t key[32] = {
        0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,
        0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00
    };
    static const uint8_t nonce[12] = { 0x03,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00,0x00 };
    static const uint8_t pt[8] = { 0x01,0x00,0x00,0x00,0x00,0x00,0x00,0x00 };
    static const uint8_t exp_ct[24] = {
        0xc2,0xef,0x32,0x8e,0x5c,0x71,0xc8,0x3b,0x84,0x31,0x22,0x13,
        0x0f,0x73,0x64,0xb7,0x61,0xe0,0xb9,0x74,0x27,0xe3,0xdf,0x28
    };
    EVP_CIPHER_CTX *ec = EVP_CIPHER_CTX_new();
    if (!ec) return 0;
    uint8_t ct[24], tag[16];
    int l1 = 0, l2 = 0;
    int ok = EVP_EncryptInit_ex2(ec, siv, key, nonce, NULL) == 1 &&
             EVP_EncryptUpdate(ec, ct, &l1, pt, 8) == 1 &&
             EVP_EncryptFinal_ex(ec, ct + l1, &l2) == 1;
    OSSL_PARAM tp[2] = { OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_AEAD_TAG, tag, 16), OSSL_PARAM_construct_end() };
    ok = ok && EVP_CIPHER_CTX_get_params(ec, tp) == 1;
    memcpy(ct + 8, tag, 16);
    EVP_CIPHER_CTX_free(ec);
    return ok && memcmp(ct, exp_ct, 24) == 0;
}

/* Fair expand-only HKDF-SHA256 matching Alien gcm-siv256-slot-key-derive (reused EVP_KDF_CTX, static params set once). */
static int hkdf_expand_32(EVP_KDF_CTX *kctx, uint64_t eid, uint8_t out[32]) {
    uint8_t info[16];
    memcpy(info, "entry:", 6);
    memcpy(info + 6, &eid, 8);
    info[14] = 0; info[15] = 0;
    OSSL_PARAM params[2];
    params[0] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_INFO, info, sizeof(info));
    params[1] = OSSL_PARAM_construct_end();
    return EVP_KDF_derive(kctx, out, 32, params) == 1;
}

static inline void sha256_once(EVP_MD_CTX *mctx, const EVP_MD *md, const uint8_t *d, size_t n, uint8_t out[32]) {
    unsigned int ol = 0;
    if (EVP_DigestInit_ex2(mctx, md, NULL) != 1 || EVP_DigestUpdate(mctx, d, n) != 1 ||
        EVP_DigestFinal_ex(mctx, out, &ol) != 1 || ol != 32) {
        fprintf(stderr, "SHA256 EVP digest failed\n");
        exit(2);
    }
}

/* Execute ALL 18 roots with runtime-varying inputs matching alienvault_bench.aln byte-for-byte. */
static uint64_t run_roots18_once(int iters, double *dt_out) {
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        int64_t fl = i & 1;
        int64_t eid = (int64_t)i + 1;
        int64_t nm = 1000 + (i & 1023);
        int64_t em = 500000;
        int64_t ep = 1 + (i & 7);
        int64_t pid = i & 15;
        int64_t s = 0;
        s += r01_valid_id(eid);
        s += r02_valid_ts(i);
        s += r03_flag_p(fl);
        s += r04_lease_time(nm, em);
        s += r05_unlocked(1, 1, 1, 1, ep, ep, 0, fl);
        s += r06_unlock_admit(nm, 500, fl, 16, 1, 0, 0, 0);
        s += r07_entry_crud(19, 0, 4, 1, 3, 3, 8, 0, fl, 1, 0, 1, 1, 18, 7, 4, 1, 1, 1, 1, 1, 1, nm, em);
        s += r08_reveal(19, 0, 1, 8, 0, 1, 1, 18, 7, 16, 1, 1, 1, 1, 1, fl, nm, em);
        s += r09_consent_admit(13, 1, 0, 3, 1, 8, 1, 3, 600000, 26, 1, fl, 0);
        s += r10_lease_mint(1, 1, 18, 6, 1, 1, 1, 1, 1, 2, nm, em, nm + 600000, 3, 900000,
                            13, 1, 0, 3, 1, 8, 1, 3, 600000, 3, 600000, 26, 1, fl, 0);
        s += r11_lease_live(1, 1, ep, ep, 3, 3, 4, 4, 1, 13, 13, 5, 5, eid, eid, 1, 1, 1, 1, fl, 3, nm, em, 1, 1, 0, 0);
        s += r12_blind_browser(1, 1, ep, ep, 3, 3, 4, 4, 1, 13, 13, 5, 5, eid, eid, 1, 1, 1, 1, fl, 3, nm, em, 1, 1, 0, 0,
                               1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0);
        s += r13_blind_net(1, 1, ep, ep, 3, 3, 4, 4, 1, 13, 13, 5, 5, eid, eid, 1, 1, 4, 4, fl, 3, nm, em, 1, 1, 0, 0,
                           1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1);
        s += r14_blind_app(1, 1, ep, ep, 3, 3, 4, 4, 1, 13, 13, 5, 5, eid, eid, 1, 1, 5, 5, fl, 3, nm, em, 1, 1, 0, 0,
                           6, 6, 2, 2, 0, 1, 1, 1, 1);
        s += r15_os_cred(43, 1, 3, 1, fl, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, nm, em);
        s += r16_profile_matrix(pid, (pid == 4 || pid == 5 || pid == 6 || pid == 10 || pid == 11) ? 1 : 0,
                                0, pid == 10 ? 1 : 0, pid == 5 ? 1 : 0);
        s += r17_publish_commit(1, 1, 1, ep, ep, 3, 3, 1, 1, 0, 0, fl, nm, em,
                                13, 13, 5, 5, 6, 6, eid, eid, 1, 1, 4, 4, 5, 5, 2, 2, 7, 7, 1, 1, 0);
        s += r18_unlock_install(eid, eid, 1, 1, 1, 1, ep, ep, 3, 3, 9, 9, 6, 6, 2, 2, 1, 1, fl ? 0 : 2, 0, 0);
        acc += (uint64_t)s;
    }
    *dt_out = now_ns() - t0;
    g_sink ^= acc;
    return acc;
}

static uint64_t run_aead_once(EVP_KDF *hkdf, EVP_CIPHER *cipher, int iters, double *dt_out) {
    uint8_t vmk[32], dek[32], nonce[12], aad[38], pt[256], ct[288], out[288], tag[16];
    memset(vmk, 0x42, sizeof(vmk));
    memset(nonce, 0x11, sizeof(nonce));
    memset(aad, 0x33, sizeof(aad));
    memset(pt, 0x61, sizeof(pt));
    EVP_KDF_CTX *kctx = EVP_KDF_CTX_new(hkdf);
    EVP_CIPHER_CTX *ec = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *dc = EVP_CIPHER_CTX_new();
    OSSL_PARAM kp[4];
    kp[0] = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_MODE, "EXPAND_ONLY", 0);
    kp[1] = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, "SHA256", 0);
    kp[2] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, (void *)vmk, 32);
    kp[3] = OSSL_PARAM_construct_end();
    if (!kctx || !ec || !dc || EVP_KDF_CTX_set_params(kctx, kp) != 1) { fprintf(stderr, "EVP setup failed\n"); exit(2); }
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        nonce[0] = (uint8_t)(i & 255);
        if (!hkdf_expand_32(kctx, (uint64_t)(i + 1), dek)) { fprintf(stderr, "HKDF fail\n"); exit(2); }
        int l1 = 0, l2 = 0, d1 = 0, d2 = 0;
        if (EVP_EncryptInit_ex2(ec, cipher, dek, nonce, NULL) != 1 ||
            EVP_EncryptUpdate(ec, NULL, &l1, aad, (int)sizeof(aad)) != 1 ||
            EVP_EncryptUpdate(ec, ct, &l1, pt, (int)sizeof(pt)) != 1 ||
            EVP_EncryptFinal_ex(ec, ct + l1, &l2) != 1) { fprintf(stderr, "Enc fail\n"); exit(2); }
        OSSL_PARAM tp[2] = { OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_AEAD_TAG, tag, 16), OSSL_PARAM_construct_end() };
        if (EVP_CIPHER_CTX_get_params(ec, tp) != 1) { fprintf(stderr, "Tag get fail\n"); exit(2); }
        if (EVP_DecryptInit_ex2(dc, cipher, dek, nonce, NULL) != 1 ||
            EVP_CIPHER_CTX_set_params(dc, tp) != 1 ||
            EVP_DecryptUpdate(dc, NULL, &d1, aad, (int)sizeof(aad)) != 1 ||
            EVP_DecryptUpdate(dc, out, &d1, ct, l1 + l2) != 1 ||
            EVP_DecryptFinal_ex(dc, out + d1, &d2) != 1) { fprintf(stderr, "Dec fail\n"); exit(2); }
        if (d1 + d2 != 256 || memcmp(out, pt, 256) != 0) { fprintf(stderr, "Plaintext mismatch\n"); exit(2); }
        OPENSSL_cleanse(dek, sizeof(dek));
        acc += (uint64_t)out[0];
    }
    *dt_out = now_ns() - t0;
    EVP_KDF_CTX_free(kctx); EVP_CIPHER_CTX_free(ec); EVP_CIPHER_CTX_free(dc);
    g_sink ^= acc;
    return acc;
}

static uint64_t run_blind_once(const EVP_MD *sha256, int iters, double *dt_out) {
    uint8_t sec[32], dig[32], ah[32], buf[64];
    memset(sec, 0x55, sizeof(sec));
    memset(ah, 0, sizeof(ah));
    EVP_MD_CTX *mctx = EVP_MD_CTX_new();
    if (!mctx) { fprintf(stderr, "EVP_MD_CTX_new failed\n"); exit(2); }
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        int64_t eid = (int64_t)i + 1;
        int64_t nm = 1000 + (i & 1023);
        int64_t ep = 1 + (i & 7);
        int o1 = r12_blind_browser(1, 1, ep, ep, 3, 3, 4, 4, 1, 13, 13, 5, 5, eid, eid, 1, 1, 1, 1, 0, 3, nm, 500000,
                                   1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0);
        sec[0] = (uint8_t)(i & 255);
        sha256_once(mctx, sha256, sec, sizeof(sec), dig);
        int o3 = r17_publish_commit(1, 1, 1, ep, ep, 3, 3, 1, 1, 0, 0, 0, nm, 500000,
                                    13, 13, 5, 5, 6, 6, eid, eid, 1, 1, 4, 4, 5, 5, 2, 2, 7, 7, 1, 1, 0);
        memcpy(buf, ah, 32);
        memcpy(buf + 32, dig, 32);
        sha256_once(mctx, sha256, buf, 64, ah);
        acc += (uint64_t)((o1 & o3) + ah[0]);
    }
    *dt_out = now_ns() - t0;
    EVP_MD_CTX_free(mctx);
    g_sink ^= acc;
    return acc;
}

static uint64_t run_argon2_once(EVP_KDF *a2, double *dt_out) {
    uint32_t lanes = 1, threads = 1, iter = 2, memcost = 19456;
    uint8_t salt[16], out[32];
    memset(salt, 0x77, sizeof(salt));
    const char *pass = "Correct-Horse-42!";
    OSSL_PARAM params[7];
    params[0] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_PASSWORD, (void *)pass, strlen(pass));
    params[1] = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, salt, sizeof(salt));
    params[2] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ITER, &iter);
    params[3] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ARGON2_LANES, &lanes);
    params[4] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_THREADS, &threads);
    params[5] = OSSL_PARAM_construct_uint32(OSSL_KDF_PARAM_ARGON2_MEMCOST, &memcost);
    params[6] = OSSL_PARAM_construct_end();
    EVP_KDF_CTX *ctx = EVP_KDF_CTX_new(a2);
    if (!ctx) { fprintf(stderr, "Argon2 ctx fail\n"); exit(2); }
    double t0 = now_ns();
    int ok = EVP_KDF_derive(ctx, out, sizeof(out), params) == 1;
    *dt_out = now_ns() - t0;
    EVP_KDF_CTX_free(ctx);
    if (!ok) { fprintf(stderr, "Argon2 derive fail\n"); exit(2); }
    g_sink ^= out[0];
    return (uint64_t)out[0];
}

/* Fair OpenSSL 3.5.9 Passkey Assertion twin: Ed25519 COSE -8 WebAuthn sign(authData || sha256(cdj))
 * + durable sign_count+1 CAS AES-256-GCM-SIV entry re-seal + OPENSSL_cleanse. */
static uint64_t run_passkey_once(EVP_KDF *hkdf, EVP_CIPHER *siv, const EVP_MD *sha256, int iters, double *dt_out) {
    uint8_t seed[32], vmk[32], dek[32], nonce[12], aad[38], rec[256], ct[288], tag[16];
    uint8_t rp_hash[32], cdh[32], to_sign[69], sig[64];
    memset(seed, 0x3A, sizeof(seed));
    memset(vmk, 0x42, sizeof(vmk));
    memset(nonce, 0x19, sizeof(nonce));
    memset(aad, 0x33, sizeof(aad));
    memset(rec, 0x51, sizeof(rec));
    const char *rp = "bank.example";
    const char *cdj = "{\"type\":\"webauthn.get\",\"challenge\":\"MDEyMzQ1Njc4OWFiY2RlZjAxMjM0NTY3ODlhYmNkZWY\",\"origin\":\"https://bank.example\"}";
    EVP_PKEY *pkey = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, seed, 32);
    EVP_MD_CTX *sctx = EVP_MD_CTX_new();
    EVP_MD_CTX *hctx = EVP_MD_CTX_new();
    EVP_KDF_CTX *kctx = EVP_KDF_CTX_new(hkdf);
    EVP_CIPHER_CTX *ec = EVP_CIPHER_CTX_new();
    OSSL_PARAM kp[4] = {
        OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_MODE, "EXPAND_ONLY", 0),
        OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, "SHA256", 0),
        OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, (void *)vmk, 32),
        OSSL_PARAM_construct_end()
    };
    if (!pkey || !sctx || !hctx || !kctx || !ec || EVP_KDF_CTX_set_params(kctx, kp) != 1) {
        fprintf(stderr, "passkey setup fail\n"); exit(2);
    }
    sha256_once(hctx, sha256, (const uint8_t *)rp, strlen(rp), rp_hash);
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        uint32_t sc = (uint32_t)(i + 1);
        nonce[0] = (uint8_t)(i & 255);
        memcpy(rec, &sc, 4);
        if (!hkdf_expand_32(kctx, (uint64_t)(i + 1), dek)) { fprintf(stderr, "pk hkdf fail\n"); exit(2); }
        int l1 = 0, l2 = 0;
        if (EVP_EncryptInit_ex2(ec, siv, dek, nonce, NULL) != 1 ||
            EVP_EncryptUpdate(ec, NULL, &l1, aad, (int)sizeof(aad)) != 1 ||
            EVP_EncryptUpdate(ec, ct, &l1, rec, (int)sizeof(rec)) != 1 ||
            EVP_EncryptFinal_ex(ec, ct + l1, &l2) != 1) { fprintf(stderr, "pk cas seal fail\n"); exit(2); }
        OSSL_PARAM tp[2] = { OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_AEAD_TAG, tag, 16), OSSL_PARAM_construct_end() };
        if (EVP_CIPHER_CTX_get_params(ec, tp) != 1) { fprintf(stderr, "pk tag fail\n"); exit(2); }
        sha256_once(hctx, sha256, (const uint8_t *)cdj, strlen(cdj), cdh);
        memcpy(to_sign, rp_hash, 32);
        to_sign[32] = 0x01;
        to_sign[33] = (uint8_t)((sc >> 24) & 255); to_sign[34] = (uint8_t)((sc >> 16) & 255);
        to_sign[35] = (uint8_t)((sc >> 8) & 255);  to_sign[36] = (uint8_t)(sc & 255);
        memcpy(to_sign + 37, cdh, 32);
        size_t slen = sizeof(sig);
        if (EVP_DigestSignInit_ex(sctx, NULL, NULL, NULL, NULL, pkey, NULL) != 1 ||
            EVP_DigestSign(sctx, sig, &slen, to_sign, sizeof(to_sign)) != 1 || slen != 64) {
            fprintf(stderr, "pk ed25519 sign fail\n"); exit(2);
        }
        OPENSSL_cleanse(dek, sizeof(dek));
        acc += (uint64_t)sc + (uint64_t)sig[0];
    }
    *dt_out = now_ns() - t0;
    EVP_CIPHER_CTX_free(ec); EVP_KDF_CTX_free(kctx); EVP_MD_CTX_free(hctx);
    EVP_MD_CTX_free(sctx); EVP_PKEY_free(pkey);
    g_sink ^= acc;
    return acc;
}

/* Fair OpenSSL 3.5.9 AOSVLTSYNC1 frame twin: per-sender HKDF subkey + 256 B GCM-SIV seal & checked open
 * + Ed25519 sign & verify + OPENSSL_cleanse. */
static uint64_t run_v2_sync_once(EVP_KDF *hkdf, EVP_CIPHER *siv, int iters, double *dt_out) {
    uint8_t seed[32], ep_key[32], sk[32], nonce[12], aad[64], pt[256], ct[288], out[288], tag[16], sig[64];
    memset(seed, 0x4B, sizeof(seed));
    memset(ep_key, 0x5C, sizeof(ep_key));
    memset(nonce, 0x22, sizeof(nonce));
    memset(aad, 0x33, sizeof(aad));
    memset(pt, 0x62, sizeof(pt));
    EVP_PKEY *pkey = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, seed, 32);
    EVP_MD_CTX *sctx = EVP_MD_CTX_new();
    EVP_MD_CTX *vctx = EVP_MD_CTX_new();
    EVP_KDF_CTX *kctx = EVP_KDF_CTX_new(hkdf);
    EVP_CIPHER_CTX *ec = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *dc = EVP_CIPHER_CTX_new();
    OSSL_PARAM kp[4] = {
        OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_MODE, "EXPAND_ONLY", 0),
        OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, "SHA256", 0),
        OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, (void *)ep_key, 32),
        OSSL_PARAM_construct_end()
    };
    if (!pkey || !sctx || !vctx || !kctx || !ec || !dc || EVP_KDF_CTX_set_params(kctx, kp) != 1) {
        fprintf(stderr, "v2_sync setup fail\n"); exit(2);
    }
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        nonce[0] = (uint8_t)(i & 255);
        if (!hkdf_expand_32(kctx, (uint64_t)(i + 1), sk)) { fprintf(stderr, "sy hkdf fail\n"); exit(2); }
        int l1 = 0, l2 = 0, d1 = 0, d2 = 0;
        if (EVP_EncryptInit_ex2(ec, siv, sk, nonce, NULL) != 1 ||
            EVP_EncryptUpdate(ec, NULL, &l1, aad, (int)sizeof(aad)) != 1 ||
            EVP_EncryptUpdate(ec, ct, &l1, pt, (int)sizeof(pt)) != 1 ||
            EVP_EncryptFinal_ex(ec, ct + l1, &l2) != 1) { fprintf(stderr, "sy seal fail\n"); exit(2); }
        OSSL_PARAM tp[2] = { OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_AEAD_TAG, tag, 16), OSSL_PARAM_construct_end() };
        if (EVP_CIPHER_CTX_get_params(ec, tp) != 1) { fprintf(stderr, "sy tag fail\n"); exit(2); }
        memcpy(ct + l1 + l2, tag, 16);
        size_t slen = sizeof(sig);
        if (EVP_DigestSignInit_ex(sctx, NULL, NULL, NULL, NULL, pkey, NULL) != 1 ||
            EVP_DigestSign(sctx, sig, &slen, ct, (size_t)(l1 + l2 + 16)) != 1 || slen != 64) {
            fprintf(stderr, "sy sign fail\n"); exit(2);
        }
        if (EVP_DigestVerifyInit_ex(vctx, NULL, NULL, NULL, NULL, pkey, NULL) != 1 ||
            EVP_DigestVerify(vctx, sig, slen, ct, (size_t)(l1 + l2 + 16)) != 1) {
            fprintf(stderr, "sy verify fail\n"); exit(2);
        }
        if (EVP_DecryptInit_ex2(dc, siv, sk, nonce, NULL) != 1 ||
            EVP_CIPHER_CTX_set_params(dc, tp) != 1 ||
            EVP_DecryptUpdate(dc, NULL, &d1, aad, (int)sizeof(aad)) != 1 ||
            EVP_DecryptUpdate(dc, out, &d1, ct, l1 + l2) != 1 ||
            EVP_DecryptFinal_ex(dc, out + d1, &d2) != 1 ||
            d1 + d2 != 256 || memcmp(out, pt, 256) != 0) { fprintf(stderr, "sy open fail\n"); exit(2); }
        OPENSSL_cleanse(sk, sizeof(sk));
        acc += (uint64_t)out[0] + (uint64_t)sig[0];
    }
    *dt_out = now_ns() - t0;
    EVP_CIPHER_CTX_free(dc); EVP_CIPHER_CTX_free(ec); EVP_KDF_CTX_free(kctx);
    EVP_MD_CTX_free(vctx); EVP_MD_CTX_free(sctx); EVP_PKEY_free(pkey);
    g_sink ^= acc;
    return acc;
}

/* Fair OpenSSL 3.5.9 FIPS 203 Hybrid PQ Epoch Wrap/Unwrap twin:
 * Sender: ML-KEM-768 encaps + fresh ephemeral X25519 + SHA-256(kct) + HKDF-SHA256 + AES-256-GCM-SIV wrap;
 * Receiver: SHA-256(kct) check + ML-KEM-768 decaps + X25519 DH + receiver HKDF-SHA256(ss_m2,ss_x2) -> wk2 + GCM-SIV open + cleanse. */
static uint64_t run_pq_wrap_once(EVP_KDF *hkdf, EVP_CIPHER *siv, const EVP_MD *sha256, int iters, double *dt_out) {
    EVP_PKEY *kem_kp = EVP_PKEY_Q_keygen(NULL, NULL, "ML-KEM-768");
    EVP_PKEY *x_recip = EVP_PKEY_Q_keygen(NULL, NULL, "X25519");
    EVP_PKEY_CTX *ectx = kem_kp ? EVP_PKEY_CTX_new_from_pkey(NULL, kem_kp, NULL) : NULL;
    EVP_PKEY_CTX *dctx = kem_kp ? EVP_PKEY_CTX_new_from_pkey(NULL, kem_kp, NULL) : NULL;
    EVP_PKEY_CTX *dh2 = x_recip ? EVP_PKEY_CTX_new_from_pkey(NULL, x_recip, NULL) : NULL;
    EVP_MD_CTX *hctx = EVP_MD_CTX_new();
    EVP_CIPHER_CTX *ec = EVP_CIPHER_CTX_new();
    EVP_CIPHER_CTX *dc = EVP_CIPHER_CTX_new();
    if (!kem_kp || !x_recip || !ectx || !dctx || !dh2 || !hctx || !ec || !dc) {
        fprintf(stderr, "pq_wrap setup fail\n"); exit(2);
    }
    uint8_t kct[1088], kct_h1[32], kct_h2[32], ss_m1[32], ss_m2[32], ss_x1[32], ss_x2[32], wk[32], wk2[32], ek[32], wek[48], dec_ek[48], nonce[12], aad[64], tag[16];
    memset(ek, 0x7E, sizeof(ek)); memset(nonce, 0x24, sizeof(nonce)); memset(aad, 0x44, sizeof(aad));
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        size_t kct_l = sizeof(kct), ssm_l = sizeof(ss_m1), ssx_l = sizeof(ss_x1);
        nonce[0] = (uint8_t)(i & 255);
        EVP_PKEY *x_eph = EVP_PKEY_Q_keygen(NULL, NULL, "X25519");
        EVP_PKEY_CTX *dh1 = x_eph ? EVP_PKEY_CTX_new_from_pkey(NULL, x_eph, NULL) : NULL;
        if (!x_eph || !dh1) { fprintf(stderr, "x25519 eph keygen fail\n"); exit(2); }
        if (EVP_PKEY_encapsulate_init(ectx, NULL) != 1 ||
            EVP_PKEY_encapsulate(ectx, kct, &kct_l, ss_m1, &ssm_l) != 1 || kct_l != 1088) {
            fprintf(stderr, "mlkem encaps fail\n"); exit(2);
        }
        sha256_once(hctx, sha256, kct, kct_l, kct_h1);
        if (EVP_PKEY_derive_init(dh1) != 1 || EVP_PKEY_derive_set_peer(dh1, x_recip) != 1 ||
            EVP_PKEY_derive(dh1, ss_x1, &ssx_l) != 1) { fprintf(stderr, "x25519 #1 fail\n"); exit(2); }
        EVP_PKEY_CTX_free(dh1);
        EVP_KDF_CTX *kctx = EVP_KDF_CTX_new(hkdf);
        OSSL_PARAM kp[5] = {
            OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, "SHA256", 0),
            OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, ss_m1, 32),
            OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, ss_x1, 32),
            OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_INFO, kct_h1, 32),
            OSSL_PARAM_construct_end()
        };
        if (!kctx || EVP_KDF_derive(kctx, wk, 32, kp) != 1) { fprintf(stderr, "pq hkdf fail\n"); exit(2); }
        EVP_KDF_CTX_free(kctx);
        int l1 = 0, l2 = 0, d1 = 0, d2 = 0;
        if (EVP_EncryptInit_ex2(ec, siv, wk, nonce, NULL) != 1 ||
            EVP_EncryptUpdate(ec, NULL, &l1, aad, (int)sizeof(aad)) != 1 ||
            EVP_EncryptUpdate(ec, wek, &l1, ek, 32) != 1 ||
            EVP_EncryptFinal_ex(ec, wek + l1, &l2) != 1) { fprintf(stderr, "pq wrap seal fail\n"); exit(2); }
        OSSL_PARAM tp[2] = { OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_AEAD_TAG, tag, 16), OSSL_PARAM_construct_end() };
        if (EVP_CIPHER_CTX_get_params(ec, tp) != 1) { fprintf(stderr, "pq wrap tag fail\n"); exit(2); }
        /* Receiver side: verify attachment SHA-256, decaps ML-KEM, DH X25519, derive own wk2, open GCM-SIV! */
        sha256_once(hctx, sha256, kct, kct_l, kct_h2);
        if (memcmp(kct_h1, kct_h2, 32) != 0) { fprintf(stderr, "kct hash mismatch\n"); exit(2); }
        ssm_l = sizeof(ss_m2); ssx_l = sizeof(ss_x2);
        if (EVP_PKEY_decapsulate_init(dctx, NULL) != 1 ||
            EVP_PKEY_decapsulate(dctx, ss_m2, &ssm_l, kct, kct_l) != 1 || memcmp(ss_m1, ss_m2, 32) != 0) {
            fprintf(stderr, "mlkem decaps fail\n"); exit(2);
        }
        if (EVP_PKEY_derive_init(dh2) != 1 || EVP_PKEY_derive_set_peer(dh2, x_eph) != 1 ||
            EVP_PKEY_derive(dh2, ss_x2, &ssx_l) != 1 || memcmp(ss_x1, ss_x2, 32) != 0) {
            fprintf(stderr, "x25519 #2 fail\n"); exit(2);
        }
        EVP_PKEY_free(x_eph);
        EVP_KDF_CTX *kctx2 = EVP_KDF_CTX_new(hkdf);
        OSSL_PARAM kp2[5] = {
            OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_DIGEST, "SHA256", 0),
            OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_SALT, ss_m2, 32),
            OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_KEY, ss_x2, 32),
            OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_INFO, kct_h2, 32),
            OSSL_PARAM_construct_end()
        };
        if (!kctx2 || EVP_KDF_derive(kctx2, wk2, 32, kp2) != 1) { fprintf(stderr, "pq hkdf2 fail\n"); exit(2); }
        EVP_KDF_CTX_free(kctx2);
        if (EVP_DecryptInit_ex2(dc, siv, wk2, nonce, NULL) != 1 ||
            EVP_CIPHER_CTX_set_params(dc, tp) != 1 ||
            EVP_DecryptUpdate(dc, NULL, &d1, aad, (int)sizeof(aad)) != 1 ||
            EVP_DecryptUpdate(dc, dec_ek, &d1, wek, l1 + l2) != 1 ||
            EVP_DecryptFinal_ex(dc, dec_ek + d1, &d2) != 1 || memcmp(dec_ek, ek, 32) != 0) {
            fprintf(stderr, "pq wrap open fail\n"); exit(2);
        }
        OPENSSL_cleanse(wk, sizeof(wk)); OPENSSL_cleanse(wk2, sizeof(wk2));
        OPENSSL_cleanse(ss_m1, sizeof(ss_m1)); OPENSSL_cleanse(ss_m2, sizeof(ss_m2));
        acc += (uint64_t)dec_ek[0] + (uint64_t)kct[0];
    }
    *dt_out = now_ns() - t0;
    EVP_CIPHER_CTX_free(dc); EVP_CIPHER_CTX_free(ec); EVP_MD_CTX_free(hctx);
    EVP_PKEY_CTX_free(dh2); EVP_PKEY_CTX_free(dctx); EVP_PKEY_CTX_free(ectx);
    EVP_PKEY_free(x_recip); EVP_PKEY_free(kem_kp);
    g_sink ^= acc;
    return acc;
}

/* Fair OpenSSL 3.5.9 Blind SSH Agent Ed25519 twin: SHA-256 transcript + Ed25519 sign + self-verify. */
static uint64_t run_ssh_blind_once(const EVP_MD *sha256, int iters, double *dt_out) {
    uint8_t seed[32], chal[32], msg[96], sig[64];
    memset(seed, 0x6B, sizeof(seed)); memset(chal, 0x33, sizeof(chal));
    EVP_PKEY *kp = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, seed, 32);
    EVP_MD_CTX *hc = EVP_MD_CTX_new();
    EVP_MD_CTX *sc = EVP_MD_CTX_new();
    EVP_MD_CTX *vc = EVP_MD_CTX_new();
    if (!kp || !hc || !sc || !vc) { fprintf(stderr, "ssh setup fail\n"); exit(2); }
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        chal[0] = (uint8_t)(i & 255);
        memcpy(msg, "ALIEN-SSH-AGENT-V1\0prod.example.com\0ssh-userauth", 48);
        sha256_once(hc, sha256, chal, sizeof(chal), msg + 48);
        sha256_once(hc, sha256, msg, 80, msg + 64);
        size_t sl = sizeof(sig);
        if (EVP_DigestSignInit_ex(sc, NULL, NULL, NULL, NULL, kp, NULL) != 1 ||
            EVP_DigestSign(sc, sig, &sl, msg, 80) != 1 || sl != 64) { fprintf(stderr, "ssh sign fail\n"); exit(2); }
        if (EVP_DigestVerifyInit_ex(vc, NULL, NULL, NULL, NULL, kp, NULL) != 1 ||
            EVP_DigestVerify(vc, sig, sl, msg, 80) != 1) { fprintf(stderr, "ssh verify fail\n"); exit(2); }
        acc += (uint64_t)sig[0] + (uint64_t)msg[64];
    }
    *dt_out = now_ns() - t0;
    EVP_MD_CTX_free(vc); EVP_MD_CTX_free(sc); EVP_MD_CTX_free(hc); EVP_PKEY_free(kp);
    g_sink ^= acc;
    return acc;
}

/* Fair OpenSSL 3.5.9 FIPS 204 Dual Control-Plane Signature twin: ML-DSA-65 + Ed25519 sign & verify. */
static uint64_t run_pq_sig_once(int iters, double *dt_out) {
    EVP_PKEY *dsa_kp = EVP_PKEY_Q_keygen(NULL, NULL, "ML-DSA-65");
    uint8_t ed_seed[32]; memset(ed_seed, 0x5A, sizeof(ed_seed));
    EVP_PKEY *ed_kp = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, NULL, ed_seed, 32);
    EVP_MD_CTX *sc = EVP_MD_CTX_new();
    EVP_MD_CTX *vc = EVP_MD_CTX_new();
    EVP_MD_CTX *esc = EVP_MD_CTX_new();
    EVP_MD_CTX *evc = EVP_MD_CTX_new();
    if (!dsa_kp || !ed_kp || !sc || !vc || !esc || !evc) { fprintf(stderr, "pq_sig setup fail\n"); exit(2); }
    uint8_t msg[32], sig_dsa[4096], sig_ed[64];
    memset(msg, 0x91, sizeof(msg));
    uint64_t acc = 0;
    double t0 = now_ns();
    for (int i = 0; i < iters; i++) {
        msg[0] = (uint8_t)(i & 255);
        size_t dl = sizeof(sig_dsa), el = sizeof(sig_ed);
        if (EVP_DigestSignInit_ex(sc, NULL, NULL, NULL, NULL, dsa_kp, NULL) != 1 ||
            EVP_DigestSign(sc, sig_dsa, &dl, msg, sizeof(msg)) != 1) { fprintf(stderr, "mldsa sign fail\n"); exit(2); }
        if (EVP_DigestVerifyInit_ex(vc, NULL, NULL, NULL, NULL, dsa_kp, NULL) != 1 ||
            EVP_DigestVerify(vc, sig_dsa, dl, msg, sizeof(msg)) != 1) { fprintf(stderr, "mldsa ver fail\n"); exit(2); }
        if (EVP_DigestSignInit_ex(esc, NULL, NULL, NULL, NULL, ed_kp, NULL) != 1 ||
            EVP_DigestSign(esc, sig_ed, &el, msg, sizeof(msg)) != 1) { fprintf(stderr, "ed sign fail\n"); exit(2); }
        if (EVP_DigestVerifyInit_ex(evc, NULL, NULL, NULL, NULL, ed_kp, NULL) != 1 ||
            EVP_DigestVerify(evc, sig_ed, el, msg, sizeof(msg)) != 1) { fprintf(stderr, "ed ver fail\n"); exit(2); }
        acc += (uint64_t)sig_dsa[0] + (uint64_t)sig_ed[0];
    }
    *dt_out = now_ns() - t0;
    EVP_MD_CTX_free(evc); EVP_MD_CTX_free(esc); EVP_MD_CTX_free(vc); EVP_MD_CTX_free(sc); EVP_PKEY_free(ed_kp); EVP_PKEY_free(dsa_kp);
    g_sink ^= acc;
    return acc;
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "roots18";
    if (strcmp(mode, "version") == 0) {
        printf("%s\n", OpenSSL_version(OPENSSL_VERSION));
        return 0;
    }
    double dt = 0.0;
    uint64_t sum = 0;
    if (strcmp(mode, "roots18") == 0) {
        (void)run_roots18_once(2000, &dt);
        sum = run_roots18_once(20000, &dt);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "siv") == 0) {
        EVP_KDF *hkdf = EVP_KDF_fetch(NULL, "HKDF", NULL);
        EVP_CIPHER *siv = EVP_CIPHER_fetch(NULL, "AES-256-GCM-SIV", NULL);
        if (!hkdf || !siv || !verify_rfc8452_kat(siv)) { fprintf(stderr, "RFC 8452 KAT FAILED\n"); return 2; }
        (void)run_aead_once(hkdf, siv, 100, &dt);
        sum = run_aead_once(hkdf, siv, 500, &dt);
        EVP_CIPHER_free(siv); EVP_KDF_free(hkdf);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "gcm") == 0) {
        EVP_KDF *hkdf = EVP_KDF_fetch(NULL, "HKDF", NULL);
        EVP_CIPHER *gcm = EVP_CIPHER_fetch(NULL, "AES-256-GCM", NULL);
        if (!hkdf || !gcm) return 2;
        (void)run_aead_once(hkdf, gcm, 100, &dt);
        sum = run_aead_once(hkdf, gcm, 500, &dt);
        EVP_CIPHER_free(gcm); EVP_KDF_free(hkdf);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "blind") == 0) {
        EVP_MD *sha256 = EVP_MD_fetch(NULL, "SHA256", NULL);
        if (!sha256) return 2;
        (void)run_blind_once(sha256, 2000, &dt);
        sum = run_blind_once(sha256, 10000, &dt);
        EVP_MD_free(sha256);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "passkey") == 0) {
        EVP_KDF *hkdf = EVP_KDF_fetch(NULL, "HKDF", NULL);
        EVP_CIPHER *siv = EVP_CIPHER_fetch(NULL, "AES-256-GCM-SIV", NULL);
        EVP_MD *sha256 = EVP_MD_fetch(NULL, "SHA256", NULL);
        if (!hkdf || !siv || !sha256 || !verify_rfc8452_kat(siv)) return 2;
        (void)run_passkey_once(hkdf, siv, sha256, 2, &dt);
        sum = run_passkey_once(hkdf, siv, sha256, 20, &dt);
        EVP_MD_free(sha256); EVP_CIPHER_free(siv); EVP_KDF_free(hkdf);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "v2_sync") == 0) {
        EVP_KDF *hkdf = EVP_KDF_fetch(NULL, "HKDF", NULL);
        EVP_CIPHER *siv = EVP_CIPHER_fetch(NULL, "AES-256-GCM-SIV", NULL);
        if (!hkdf || !siv || !verify_rfc8452_kat(siv)) return 2;
        (void)run_v2_sync_once(hkdf, siv, 5, &dt);
        sum = run_v2_sync_once(hkdf, siv, 40, &dt);
        EVP_CIPHER_free(siv); EVP_KDF_free(hkdf);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "argon2") == 0) {
        EVP_KDF *a2 = EVP_KDF_fetch(NULL, "ARGON2ID", NULL);
        if (!a2) return 2;
        (void)run_argon2_once(a2, &dt);
        sum = run_argon2_once(a2, &dt);
        EVP_KDF_free(a2);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "pq_wrap") == 0) {
        EVP_KDF *hkdf = EVP_KDF_fetch(NULL, "HKDF", NULL);
        EVP_CIPHER *siv = EVP_CIPHER_fetch(NULL, "AES-256-GCM-SIV", NULL);
        EVP_MD *sha256 = EVP_MD_fetch(NULL, "SHA256", NULL);
        if (!hkdf || !siv || !sha256 || !verify_rfc8452_kat(siv)) return 2;
        (void)run_pq_wrap_once(hkdf, siv, sha256, 2, &dt);
        sum = run_pq_wrap_once(hkdf, siv, sha256, 20, &dt);
        EVP_MD_free(sha256); EVP_CIPHER_free(siv); EVP_KDF_free(hkdf);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "pq_sig") == 0) {
        (void)run_pq_sig_once(2, &dt);
        sum = run_pq_sig_once(10, &dt);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    if (strcmp(mode, "ssh_blind") == 0) {
        EVP_MD *sha256 = EVP_MD_fetch(NULL, "SHA256", NULL);
        if (!sha256) return 2;
        (void)run_ssh_blind_once(sha256, 5, &dt);
        sum = run_ssh_blind_once(sha256, 40, &dt);
        EVP_MD_free(sha256);
        printf("%.0f %llu\n", dt, (unsigned long long)sum);
        return 0;
    }
    fprintf(stderr, "unknown mode: %s\n", mode);
    return 1;
}
