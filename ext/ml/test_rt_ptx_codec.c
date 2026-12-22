/* ext/ml/test_rt_ptx_codec.c -- Minimal C11 ABI/header smoke shim for ext/ml/rt_ptx_codec.h.
 * All corpus loading, round-trip, fail-closed mutation generation, and test orchestration live in
 * Pure Alien inside tests/ml/m15_ptx_diet_test.aln, which feeds a binary command stream via argv[1] plus the exact
 * manifest record counts it wrote (argv[2..4] = images mutations shims). The gate fails closed unless the stream
 * holds exactly those non-zero counts (so a stream with zero mutations can never pass) and ends at a clean EOF. */
#define RT_PTXZ_TEST_REGISTRY 1
#include "rt_ptx_codec.h"
#include <stdio.h>
#include <stdlib.h>

static const unsigned char *g_exp = NULL;
static size_t g_elen = 0;
static int g_calls = 0;
static int g_exact = 0;
static const void *g_last = NULL;

static int fk_load(struct CUmod_st **m, const void *i, unsigned n, int *o, void **v) {
    (void)m; (void)n; (void)o; (void)v;
    ++g_calls;
    g_last = i;
    g_exact = g_exp && strlen((const char *)i) == g_elen && memcmp(i, g_exp, g_elen) == 0;
    return 0;
}

static int fk_opq(struct CUmod_st **m, const void *i, unsigned n, int *o, void **v) {
    (void)m; (void)n; (void)o; (void)v;
    ++g_calls;
    g_last = i;
    return 0;
}

int cuModuleLoadDataEx(struct CUmod_st **m, const void *i, unsigned n, int *o, void **v);
int cuModuleLoadDataEx(struct CUmod_st **m, const void *i, unsigned n, int *o, void **v) {
    return fk_load(m, i, n, o, v) + 7;
}

static int chk(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "[FAIL] test_rt_ptx_codec: %s\n", msg);
        return 1;
    }
    return 0;
}

static int run_shim(const unsigned char *b, size_t n, const unsigned char *p, size_t pl) {
    struct CUmod_st *mod = NULL;
    int fail = 0;
    const char *plain = ".version 8.0\n.target sm_80\n";
    size_t cut = n < 300u ? n : 300u;
    unsigned char *ub = (unsigned char *)malloc(cut ? cut : 1u);
    if (!ub) return chk(0, "shim OOM (ub)");
    memcpy(ub, b, cut);
    g_calls = 0;
    fail += chk(rt_ptxz_load_with(fk_opq, &mod, ub, 0, NULL, NULL) == 0 && g_calls == 1 && g_last == ub,
                "unregistered truncated image must pass through untouched");
    rt_ptxz_test_register(ub, cut);
    fail += chk(rt_ptxz_load_with(fk_opq, &mod, ub, 0, NULL, NULL) == RT_PTXZ_CUDA_ERROR_INVALID_IMAGE && g_calls == 1,
                "registered truncated image must fail closed with INVALID_IMAGE");
    rt_ptxz_test_register(b, n);
    g_exp = p; g_elen = pl; g_calls = 0;
    fail += chk(rt_ptxz_load_with(fk_load, &mod, b, 0, NULL, NULL) == 0 && g_calls == 1 && g_exact,
                "registered packed image must decode byte-for-byte");
    g_exp = (const unsigned char *)plain; g_elen = strlen(plain);
    fail += chk(rt_ptxz_load_with(fk_load, &mod, plain, 0, NULL, NULL) == 0 && g_calls == 2 && g_last == plain,
                "plain PTX must pass through directly");
    unsigned char *bad = (unsigned char *)malloc(n ? n : 1u);
    if (!bad) { free(ub); return fail + chk(0, "shim OOM (bad)"); }
    memcpy(bad, b, n);
    if (n > 12u) bad[12] ^= 0x55u;
    rt_ptxz_test_register(bad, n);
    fail += chk(rt_ptxz_load_with(fk_load, &mod, bad, 0, NULL, NULL) == RT_PTXZ_CUDA_ERROR_INVALID_IMAGE && g_calls == 2,
                "corrupted registered blob must fail closed without calling driver");
    fail += chk(rt_ptxz_load_with(NULL, &mod, b, 0, NULL, NULL) == RT_PTXZ_CUDA_ERROR_INVALID_VALUE,
                "NULL loader must return INVALID_VALUE");
    void *sym = dlsym(RTLD_DEFAULT, "cuModuleLoadDataEx");
    void *again = dlsym(RTLD_DEFAULT, "cuModuleLoadDataEx");
    void *oth = dlsym(RTLD_DEFAULT, "strlen");
    rt_ptxz_load_fn sh = NULL;
    if (sym) memcpy(&sh, &sym, sizeof(sh));
    g_exp = p; g_elen = pl;
    fail += chk(sh && sh(&mod, b, 0, NULL, NULL) == 7 && g_calls == 3 && g_exact && again == sym && oth && oth != sym,
                "dlsym interposer must wrap cuModuleLoadDataEx deterministically");
    free(bad);
    free(ub);
    return fail;
}

/* Parses a strictly positive decimal record count (rejects empty, signed, trailing junk and overflow). */
static int parse_count(const char *s, size_t *out) {
    char *e = NULL;
    unsigned long long v;
    if (!s || !*s || *s < '0' || *s > '9') return 0;
    v = strtoull(s, &e, 10);
    if (*e || v == 0ull || v > 100000000ull) return 0;
    *out = (size_t)v;
    return 1;
}

int main(int argc, char **argv) {
    size_t want_i = 0, want_m = 0, want_s = 0;
    FILE *f = (argc == 5 && parse_count(argv[2], &want_i) && parse_count(argv[3], &want_m) &&
               parse_count(argv[4], &want_s)) ? fopen(argv[1], "rb") : NULL;
    if (!f) {
        fprintf(stderr, "[FAIL] test_rt_ptx_codec: usage: %s <stream> <images> <mutations> <shims> (non-zero counts)\n", argv[0]);
        return 2;
    }
    size_t imgs = 0, muts = 0, shims = 0, pbytes = 0, bbytes = 0;
    int fail = 0;
    unsigned char hdr[9];
    size_t r = 0;
    while ((r = fread(hdr, 1, 9, f)) == 9) {
        uint32_t bl = rt_ptxz_rd32(hdr + 1), pl = rt_ptxz_rd32(hdr + 5);
        unsigned char *b = (unsigned char *)malloc(bl ? bl : 1u);
        unsigned char *p = (unsigned char *)malloc(pl ? pl : 1u);
        if (!b || !p || (bl && fread(b, 1, bl, f) != bl) || (pl && fread(p, 1, pl, f) != pl)) {
            free(b); free(p);
            fail += chk(0, "truncated record body or OOM");
            break;
        }
        if (hdr[0] == 'S') {
            fail += run_shim(b, bl, p, pl);
            shims++;
        } else if (hdr[0] == 'R' || hdr[0] == 'F' || hdr[0] == 'M') {
            char *out = NULL;
            size_t ol = 0;
            int rc = rt_ptxz_decode(b, bl, &out, &ol);
            int same = (rc == RT_PTXZ_OK && ol == pl && memcmp(out, p, pl) == 0 && out[ol] == '\0');
            free(out);
            if (hdr[0] == 'R') {
                fail += chk(rc == RT_PTXZ_OK && same && rt_ptxz_blob_size(b) == bl && bl > 0 && b[0] != 0,
                            "round-trip decode mismatch");
                imgs++; pbytes += pl; bbytes += bl;
            } else if (hdr[0] == 'F') {
                fail += chk(rc != RT_PTXZ_OK, "fail-closed mutation unexpectedly decoded");
                muts++;
            } else {
                fail += chk(rc != RT_PTXZ_OK || same, "payload mutation decoded to wrong plaintext");
                muts++;
            }
        } else {
            fprintf(stderr, "[FAIL] test_rt_ptx_codec: unknown stream opcode 0x%02x\n", (unsigned)hdr[0]);
            fail++;
        }
        free(b);
        free(p);
    }
    if (r != 0) fail += chk(0, "short trailing command header");
    fail += chk(ferror(f) == 0 && feof(f) != 0, "stream must end at a clean EOF");
    fclose(f);
    if (fail || imgs == 0 || shims == 0 || muts == 0 || imgs != want_i || muts != want_m || shims != want_s) {
        fprintf(stderr, "[FAIL] test_rt_ptx_codec: fail=%d imgs=%zu/%zu mutations=%zu/%zu shims=%zu/%zu (got/manifest)\n",
                fail, imgs, want_i, muts, want_m, shims, want_s);
        return 1;
    }
    printf("[PASS] test_rt_ptx_codec images=%zu ptx_bytes=%zu packed_bytes=%zu mutations=%zu shims=%zu\n",
           imgs, pbytes, bbytes, muts, shims);
    return 0;
}
