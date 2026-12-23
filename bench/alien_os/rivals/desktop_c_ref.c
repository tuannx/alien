/* bench/alien_os/rivals/desktop_c_ref.c -- Exact C11 -O3 comparison twin for AlienOS Desktop Shell
 * composite/blend, strip self-check, and 29-arg Root 6 commit kernel (Section 11.1).
 * Compile: gcc -O3 -std=c11 bench/alien_os/rivals/desktop_c_ref.c -o /tmp/desktop_c_ref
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

static int cmp_u64(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
  return (x > y) - (x < y);
}

/* Exact 95-entry 5x8->8x16 glyph bitmap table from lib/os/ui_font.aln (ASCII 0x20..0x7e). */
static const uint64_t k_font_bits[95] = {
  0ULL, 141872464000ULL, 354334801920ULL, 377229770048ULL, 154231044224ULL,
  887049440352ULL, 432068479392ULL, 141733920768ULL, 73291534400ULL, 279242150144ULL,
  5014982656ULL, 4461826048ULL, 4232ULL, 32505856ULL, 128ULL,
  36578796032ULL, 499950339520ULL, 150462403008ULL, 499325740000ULL, 1031914162112ULL,
  75517364288ULL, 1083339490752ULL, 215317267904ULL, 1066297204992ULL, 499875628480ULL,
  499876137344ULL, 134221824ULL, 134221960ULL, 73299923008ULL, 1041203200ULL,
  279241101568ULL, 499325730944ULL, 500084490720ULL, 499893454368ULL, 1049648220096ULL,
  499844138432ULL, 981988854656ULL, 1082900628448ULL, 1082900627968ULL, 499851511264ULL,
  602972669472ULL, 485469852096ULL, 242734942592ULL, 604139833888ULL, 567489872864ULL,
  613833819680ULL, 611684238880ULL, 499878774208ULL, 1049648185856ULL, 499878906272ULL,
  1049648319008ULL, 533127530432ULL, 1069585404032ULL, 602957989312ULL, 602957981824ULL,
  602962318656ULL, 602709247520ULL, 602709037184ULL, 1066297213920ULL, 489903366592ULL,
  558618445856ULL, 483253094848ULL, 148746797056ULL, 992ULL, 279172874240ULL,
  471320032ULL, 567960717248ULL, 520634848ULL, 35955197408ULL, 488620512ULL,
  216120172800ULL, 521714734ULL, 567960716832ULL, 137845936576ULL, 68922968652ULL,
  567561441856ULL, 416750375360ULL, 895145632ULL, 1025033760ULL, 488162752ULL,
  1025047056ULL, 521714721ULL, 764953088ULL, 520554432ULL, 284416025792ULL,
  588828064ULL, 588818560ULL, 588961088ULL, 581052960ULL, 588823598ULL,
  1042424800ULL, 107533701216ULL, 141872468096ULL, 829066187520ULL, 324599808ULL
};

static inline uint8_t os_ui_font_row(uint8_t ch, int y) {
  if (y < 0 || y >= 16) return 0;
  int idx = (ch >= 32 && ch <= 126) ? (int)(ch - 32) : 31;
  int r = y >> 1;
  return (uint8_t)(((k_font_bits[idx] >> (5 * (7 - r))) & 31ULL) << 2);
}

static inline uint32_t pack_rgba(int r, int g, int b) {
  return ((uint32_t)(r & 255) << 24) | ((uint32_t)(g & 255) << 16) |
         ((uint32_t)(b & 255) << 8) | 255U;
}

static void fill_rect_clipped(uint8_t *fb, int fw, int fh, int x, int y, int w, int h,
                              uint32_t rgba, int cx0, int cy0, int cx1, int cy1) {
  if (w <= 0 || h <= 0) return;
  if (cx0 < 0) cx0 = 0;
  if (cy0 < 0) cy0 = 0;
  if (cx1 > fw) cx1 = fw;
  if (cy1 > fh) cy1 = fh;
  int x0 = x > cx0 ? x : cx0;
  int y0 = y > cy0 ? y : cy0;
  int x1 = x + w < cx1 ? x + w : cx1;
  int y1 = y + h < cy1 ? y + h : cy1;
  if (x1 <= x0 || y1 <= y0) return;
  int rw = x1 - x0;
  uint8_t px[4] = {
    (uint8_t)((rgba >> 24) & 255U),
    (uint8_t)((rgba >> 16) & 255U),
    (uint8_t)((rgba >> 8) & 255U),
    255U
  };
  uint8_t *r0 = fb + ((size_t)y0 * fw + x0) * 4;
  for (int i = 0; i < rw; i++) memcpy(r0 + (size_t)i * 4, px, 4);
  for (int ry = y0 + 1; ry < y1; ry++) {
    memcpy(fb + ((size_t)ry * fw + x0) * 4, r0, (size_t)rw * 4);
  }
}

static void draw_text_clipped(uint8_t *fb, int fw, int fh, int x, int y, const char *s,
                              uint32_t rgba, int cx0, int cy0, int cx1, int cy1) {
  if (cx0 < 0) cx0 = 0;
  if (cy0 < 0) cy0 = 0;
  if (cx1 > fw) cx1 = fw;
  if (cy1 > fh) cy1 = fh;
  uint8_t px[4] = {
    (uint8_t)((rgba >> 24) & 255U),
    (uint8_t)((rgba >> 16) & 255U),
    (uint8_t)((rgba >> 8) & 255U),
    255U
  };
  for (int ci = 0; s[ci]; ci++) {
    int gx = x + ci * 8;
    if (gx >= cx1) break;
    if (gx + 8 <= cx0) continue;
    uint8_t ch = (uint8_t)s[ci];
    for (int row = 0; row < 16; row++) {
      int py = y + row;
      if (py < cy0 || py >= cy1) continue;
      uint8_t bits = os_ui_font_row(ch, row);
      if (bits == 0) continue;
      for (int col = 0; col < 8; col++) {
        if ((bits & (1U << (7 - col))) && gx + col >= cx0 && gx + col < cx1) {
          memcpy(fb + ((size_t)py * fw + (gx + col)) * 4, px, 4);
        }
      }
    }
  }
}

/* Exact match of lib/os/display_paint.aln os-paint-strip-scratch(1280, 40, st-strip, "12:00"). */
static void render_strip_matched(uint8_t *buf, int w, int sh) {
  const int btn_w = 40;
  const int slot_w = 136;
  const int clock_w = 64;
  const int lx = btn_w;
  const int lw = w - (btn_w + 3 * slot_w + clock_w);
  const int cx = w - clock_w;
  fill_rect_clipped(buf, w, sh, 0, 0, w, sh, pack_rgba(10, 26, 35), 0, 0, w, sh);
  fill_rect_clipped(buf, w, sh, 0, 0, btn_w, sh, pack_rgba(15, 118, 110), 0, 0, w, sh);
  draw_text_clipped(buf, w, sh, 16, 12, "A", pack_rgba(255, 255, 255), 0, 0, w, sh);
  draw_text_clipped(buf, w, sh, lx + 8, 3, "Keys: AlienPic", pack_rgba(240, 253, 250), lx, 0, lx + lw, sh);
  draw_text_clipped(buf, w, sh, lx + 8, 21, "app", pack_rgba(94, 234, 212), lx, 0, lx + lw, sh);
  /* Slot 0: active camera owned by AlienPic */
  int sx0 = btn_w + lw;
  fill_rect_clipped(buf, w, sh, sx0, 2, slot_w - 2, sh - 4, pack_rgba(185, 28, 28), sx0, 0, sx0 + slot_w, sh);
  draw_text_clipped(buf, w, sh, sx0 + 4, 3, "C camera", pack_rgba(255, 255, 255), sx0, 0, sx0 + slot_w, sh);
  draw_text_clipped(buf, w, sh, sx0 + 4, 21, "AlienPic", pack_rgba(232, 250, 246), sx0, 0, sx0 + slot_w, sh);
  /* Slot 1 & 2: idle */
  int sx1 = sx0 + slot_w;
  fill_rect_clipped(buf, w, sh, sx1, 2, slot_w - 2, sh - 4, pack_rgba(16, 36, 46), sx1, 0, sx1 + slot_w, sh);
  int sx2 = sx1 + slot_w;
  fill_rect_clipped(buf, w, sh, sx2, 2, slot_w - 2, sh - 4, pack_rgba(16, 36, 46), sx2, 0, sx2 + slot_w, sh);
  /* Clock */
  draw_text_clipped(buf, w, sh, cx + 4, 12, "12:00", pack_rgba(153, 246, 228), cx, 0, w, sh);
}

static inline void rgba_to_bytes(uint32_t rgba, uint8_t out[4]) {
  out[0] = (uint8_t)((rgba >> 24) & 255U);
  out[1] = (uint8_t)((rgba >> 16) & 255U);
  out[2] = (uint8_t)((rgba >> 8) & 255U);
  out[3] = 255U;
}

static inline void fill_row_span(uint8_t *row, int x0, int count, const uint8_t px[4]) {
  uint8_t *dst = row + (size_t)x0 * 4;
  for (int i = 0; i < count; i++) memcpy(dst + (size_t)i * 4, px, 4);
}

/* Delta-skipping 1-row glyph overwriter matching lib/os/display_paint.aln (draw-row-ow-full! + write-glyph-delta!).
 * Each 5x8 glyph is < 2^40, so (packed >> (sh + 5)) is 0 on row 0 and the prior row's 5-bit mask on rows 1..7. */
static inline void draw_text_delta_1row(uint8_t *row, int x, const char *s, int sh,
                                        const uint8_t fg[4], const uint8_t bg[4]) {
  for (int ci = 0; s[ci]; ci++) {
    uint8_t ch = (uint8_t)s[ci];
    if (ch == 32) continue;
    int idx = (ch >= 32 && ch <= 126) ? (int)(ch - 32) : 31;
    uint64_t packed = k_font_bits[idx];
    unsigned b5 = (unsigned)((packed >> sh) & 31ULL);
    unsigned diff = b5 ^ (unsigned)((packed >> (sh + 5)) & 31ULL);
    if (diff == 0) continue;
    uint8_t *cell = row + (size_t)(x + ci * 8) * 4;
    if (diff & 16U) memcpy(cell + 4, (b5 & 16U) ? fg : bg, 4);
    if (diff & 8U)  memcpy(cell + 8, (b5 & 8U) ? fg : bg, 4);
    if (diff & 4U)  memcpy(cell + 12, (b5 & 4U) ? fg : bg, 4);
    if (diff & 2U)  memcpy(cell + 16, (b5 & 2U) ? fg : bg, 4);
    if (diff & 1U)  memcpy(cell + 20, (b5 & 1U) ? fg : bg, 4);
  }
}

/* Algorithm-matched 1-row L1 scratch strip verifier mirroring lib/os/display_paint.aln (os-paint-strip-verify).
 * Rasterizes every row 0..sh-1 into caller-owned w*4-byte scratch row and compares all w*sh*4 bytes via memcmp. */
#if defined(__GNUC__) && !defined(__clang__)
__attribute__((noinline, noipa))
#else
__attribute__((noinline))
#endif
int verify_strip_1row(const uint8_t *fb, uint8_t *row, int w, int sh) {
  const int btn_w = 40;
  const int slot_w = 136;
  const int clock_w = 64;
  if (w < btn_w + 3 * slot_w + clock_w || sh < 40) return 0;
  const int lx = btn_w;
  const int lw = w - (btn_w + 3 * slot_w + clock_w);
  const int sx0 = btn_w + lw;
  const int sx1 = sx0 + slot_w;
  const int sx2 = sx1 + slot_w;
  const int cx = w - clock_w;
  const size_t rbytes = (size_t)w * 4;

  uint8_t px_bg[4], px_btn[4], px_s0[4], px_idle[4];
  uint8_t px_white[4], px_r1[4], px_r2[4], px_own[4], px_clk[4];
  rgba_to_bytes(pack_rgba(10, 26, 35), px_bg);
  rgba_to_bytes(pack_rgba(15, 118, 110), px_btn);
  rgba_to_bytes(pack_rgba(185, 28, 28), px_s0);
  rgba_to_bytes(pack_rgba(16, 36, 46), px_idle);
  rgba_to_bytes(pack_rgba(255, 255, 255), px_white);
  rgba_to_bytes(pack_rgba(240, 253, 250), px_r1);
  rgba_to_bytes(pack_rgba(94, 234, 212), px_r2);
  rgba_to_bytes(pack_rgba(232, 250, 246), px_own);
  rgba_to_bytes(pack_rgba(153, 246, 228), px_clk);

  /* Border rows: 0, 1, sh-2, sh-1 */
  fill_row_span(row, 0, w, px_bg);
  fill_row_span(row, 0, btn_w, px_btn);
  if (memcmp(fb, row, rbytes) != 0) return 0;
  if (memcmp(fb + rbytes, row, rbytes) != 0) return 0;
  if (memcmp(fb + (size_t)(sh - 2) * rbytes, row, rbytes) != 0) return 0;
  if (memcmp(fb + (size_t)(sh - 1) * rbytes, row, rbytes) != 0) return 0;

  /* Pure body rows: row 2 and rows 37..sh-3 */
  fill_row_span(row, sx0, slot_w - 2, px_s0);
  fill_row_span(row, sx1, slot_w - 2, px_idle);
  fill_row_span(row, sx2, slot_w - 2, px_idle);
  if (memcmp(fb + 2 * rbytes, row, rbytes) != 0) return 0;
  for (int y = 37; y < sh - 2; y++) {
    if (memcmp(fb + (size_t)y * rbytes, row, rbytes) != 0) return 0;
  }

  /* Text-bearing rows 3..10 (mid1 only, 2x vertical glyph pairs) */
  for (int y = 3; y <= 9; y += 2) {
    int sh1 = 5 * (7 - ((y - 3) >> 1));
    draw_text_delta_1row(row, lx + 8, "Keys: AlienPic", sh1, px_r1, px_bg);
    draw_text_delta_1row(row, sx0 + 4, "C camera", sh1, px_white, px_s0);
    if (memcmp(fb + (size_t)y * rbytes, row, rbytes) != 0) return 0;
    if (memcmp(fb + (size_t)(y + 1) * rbytes, row, rbytes) != 0) return 0;
  }

  /* Text-bearing rows 11..28 (interleaved mid1/mid2 and button/clock ends) */
  for (int y = 11; y <= 28; y++) {
    if (y == 19) {
      fill_row_span(row, lx + 8, 14 * 8, px_bg);
      fill_row_span(row, sx0, slot_w - 2, px_s0);
    } else if (y == 28) {
      fill_row_span(row, 16, 8, px_btn);
      fill_row_span(row, cx + 4, 5 * 8, px_bg);
    } else if ((y & 1) == 0) {
      int she = 5 * (7 - ((y - 12) >> 1));
      draw_text_delta_1row(row, 16, "A", she, px_white, px_btn);
      draw_text_delta_1row(row, cx + 4, "12:00", she, px_clk, px_bg);
    } else if (y < 19) {
      int sh1 = 5 * (7 - ((y - 3) >> 1));
      draw_text_delta_1row(row, lx + 8, "Keys: AlienPic", sh1, px_r1, px_bg);
      draw_text_delta_1row(row, sx0 + 4, "C camera", sh1, px_white, px_s0);
    } else {
      int sh2 = 5 * (7 - ((y - 21) >> 1));
      draw_text_delta_1row(row, lx + 8, "app", sh2, px_r2, px_bg);
      draw_text_delta_1row(row, sx0 + 4, "AlienPic", sh2, px_own, px_s0);
    }
    if (memcmp(fb + (size_t)y * rbytes, row, rbytes) != 0) return 0;
  }

  /* Text-bearing rows 29..36 (mid2 only, 2x vertical glyph pairs) */
  for (int y = 29; y <= 35; y += 2) {
    int sh2 = 5 * (7 - ((y - 21) >> 1));
    draw_text_delta_1row(row, lx + 8, "app", sh2, px_r2, px_bg);
    draw_text_delta_1row(row, sx0 + 4, "AlienPic", sh2, px_own, px_s0);
    if (memcmp(fb + (size_t)y * rbytes, row, rbytes) != 0) return 0;
    if (memcmp(fb + (size_t)(y + 1) * rbytes, row, rbytes) != 0) return 0;
  }
  return 1;
}

/* Exact 52-bit FNV-1a digest matching paint/os-paint-fb-digest-fnv. */
static uint64_t fnv_digest_52(const uint8_t *buf, size_t n) {
  uint64_t h = 2166136261ULL;
  for (size_t i = 0; i < n; i++) {
    h = ((h ^ (uint64_t)buf[i]) * 16777619ULL) & 0x000FFFFFFFFFFFFFULL;
  }
  return h;
}

static void blit_opaque_2d(uint8_t *dst, int dw, int dx, int dy, const uint8_t *src, int sw, int w, int h) {
  for (int row = 0; row < h; row++) {
    uint8_t *d = dst + ((size_t)(dy + row) * dw + dx) * 4;
    const uint8_t *s = src + ((size_t)row * sw) * 4;
    memcpy(d, s, (size_t)w * 4);
  }
}

static volatile uint64_t g_sink = 0;

/* Algorithm-matched 29-argument Root 6 predicate from lib/os/ui_access.aln (os-ui-commit-allowed-core),
 * using the identical branchless 64-bit bitwise range/equality fold (uint64_t arithmetic avoids signed
 * overflow UB in C11). Non-static + noinline/noipa prevents GCC IPA-CP from cloning
 * root6_commit_ok.constprop.0 and folding 23 of the 29 arguments into constants across the benchmark call site. */
#if defined(__GNUC__) && !defined(__clang__)
__attribute__((noinline, noipa))
#else
__attribute__((noinline))
#endif
int root6_commit_ok(int64_t cap_active, int64_t tgt_dead, int64_t anc_alive,
                    int64_t cap_boot, int64_t live_boot, int64_t cap_owner, int64_t caller_dom,
                    int64_t cap_gen, int64_t caller_gen, int64_t cap_tgt_ep, int64_t live_tgt_ep,
                    int64_t cap_slot_ep, int64_t live_slot_ep,
                    int64_t cap_kind, int64_t rights, int64_t kind, int64_t layer, int64_t holder,
                    int64_t frame_seq, int64_t last_seq, int64_t frame_bytes, int64_t max_frame_bytes,
                    int64_t cap_sinks, int64_t dom_hwm, int64_t dom_fhwm, int64_t dom_sinks_ceil,
                    int64_t quarantined, int64_t now_ms, int64_t lease_exp) {
  if (quarantined != 0) return 0;
  if (((uint64_t)cap_sinks & ~(uint64_t)61ULL) != 2ULL) return 0;
  uint64_t mask_ok =
    ((((uint64_t)dom_sinks_ceil & ~(uint64_t)61ULL) ^ 2ULL) |
     (((uint64_t)rights & ~(uint64_t)14ULL) ^ 1ULL) |
     (((uint64_t)cap_active ^ 1ULL) | (uint64_t)tgt_dead |
      ((uint64_t)anc_alive ^ 1ULL) | ((uint64_t)cap_kind ^ 1ULL)) |
     ((uint64_t)cap_boot ^ (uint64_t)live_boot) |
     ((uint64_t)cap_owner ^ (uint64_t)caller_dom) |
     ((uint64_t)cap_gen ^ (uint64_t)caller_gen) |
     ((uint64_t)cap_tgt_ep ^ (uint64_t)live_tgt_ep) |
     ((uint64_t)cap_slot_ep ^ (uint64_t)live_slot_ep) |
     (((uint64_t)dom_hwm | (uint64_t)dom_fhwm) & ~(uint64_t)7ULL) |
     (((uint64_t)frame_bytes | (uint64_t)max_frame_bytes) & ~(uint64_t)67108863ULL) |
     (((uint64_t)cap_boot | (uint64_t)cap_owner | (uint64_t)cap_gen |
       (uint64_t)cap_tgt_ep | (uint64_t)cap_slot_ep | (uint64_t)frame_seq |
       (uint64_t)last_seq | (uint64_t)now_ms | (uint64_t)lease_exp) & ~(uint64_t)4503599627370495ULL));
  if (mask_ok != 0ULL) return 0;
  uint64_t diff_or =
    ((uint64_t)cap_boot - 1ULL) | ((uint64_t)cap_owner - 1ULL) |
    ((uint64_t)cap_gen - 1ULL) | ((uint64_t)cap_tgt_ep - 1ULL) |
    ((uint64_t)cap_slot_ep - 1ULL) |
    (4ULL - (uint64_t)dom_hwm) | (4ULL - (uint64_t)dom_fhwm) |
    ((uint64_t)frame_seq - (uint64_t)last_seq - 1ULL) |
    ((uint64_t)frame_bytes - 1ULL) |
    ((uint64_t)max_frame_bytes - (uint64_t)frame_bytes) |
    (33177600ULL - (uint64_t)max_frame_bytes);
  if ((int64_t)diff_or < 0) return 0;
  if (lease_exp != 0 &&
      (int64_t)(((uint64_t)now_ms - 1ULL) | ((uint64_t)lease_exp - (uint64_t)now_ms)) < 0) {
    return 0;
  }
  if (layer == 1) {
    return (holder == 3 && ((uint64_t)kind & ~(uint64_t)1ULL) == 0ULL) ||
           (kind == 1 && holder == 4) ||
           (kind == 3 && holder == 2);
  }
  return holder == 0 && ((kind == 4 && layer == 3) || (kind == 5 && (layer == 0 || layer == 2)));
}

int main(void) {
  enum { W = 1280, H = 800, SH = 40, SURF100_H = H - SH - 4, ITERS = 60 };
  uint8_t *fb = (uint8_t *)calloc((size_t)W * H * 4, 1);
  uint8_t *surf10 = (uint8_t *)malloc(400 * 256 * 4);
  uint8_t *surf100 = (uint8_t *)malloc((size_t)W * SURF100_H * 4);
  uint8_t *strip_ref = (uint8_t *)calloc((size_t)W * SH * 4, 1);
  memset(surf10, 0x55, 400 * 256 * 4);
  memset(surf100, 0x66, (size_t)W * SURF100_H * 4);
  render_strip_matched(strip_ref, W, SH);
  uint64_t strip_fnv = fnv_digest_52(strip_ref, (size_t)W * SH * 4);
  memcpy(fb, strip_ref, (size_t)W * SH * 4);

  /* 1. Root 6 commit decision (exact 29-arg predicate, mixed accept/reject, batch 100k per sample) */
  uint64_t r6[60];
  for (int i = 0; i < ITERS; i++) {
    uint64_t t0 = now_ns();
    uint64_t acc = 0;
    int64_t b = 7 + (i & 1);
    for (int k = 0; k < 100000; k++) {
      int m = k & 3;
      int64_t quar = (m == 1) ? 1 : 0;
      int64_t sinks = (m == 2) ? 25 : 2;
      acc += (uint64_t)root6_commit_ok(
        1, 0, 1, b, b, 6, 6, 1, 1, 1, 1, 1, 1,
        1, 5, 0, 1, 3, (int64_t)k + 1, (int64_t)k, 4096, 4096000,
        sinks, 0, 0, 63, quar, 1000, 0);
    }
    uint64_t t1 = now_ns();
    if (acc != 50000ULL) return 4;
    g_sink ^= acc;
    r6[i] = (t1 - t0) / 100000;
  }
  qsort(r6, ITERS, sizeof(uint64_t), cmp_u64);

  /* 2. Composite 1280x800 @ 10% clustered damage (400x256 = 102,400 px = 10.0% of 1,024,000 px) */
  uint64_t c10[60];
  for (int i = 0; i < 5; i++) blit_opaque_2d(fb, W, 80, 120, surf10, 400, 400, 256);
  for (int i = 0; i < ITERS; i++) {
    uint64_t t0 = now_ns();
    blit_opaque_2d(fb, W, 80, 120, surf10, 400, 400, 256);
    uint64_t t1 = now_ns();
    /* Anti-DCE: sample inside the damaged rect (x=80..479, y=120..375). */
    g_sink ^= fb[((size_t)(120 + (i & 255)) * W + (80 + (i & 255))) * 4];
    c10[i] = t1 - t0;
  }
  qsort(c10, ITERS, sizeof(uint64_t), cmp_u64);

  /* 3. Composite 1280x800 @ 100% full damage (bg fill + 1280x756 surf + 1280x40 strip, 4 bg rows visible) */
  uint64_t c100[60];
  for (int i = 0; i < 5; i++) {
    memset(fb, 0x11, (size_t)W * H * 4);
    memcpy(fb + (size_t)SH * W * 4, surf100, (size_t)W * SURF100_H * 4);
    memcpy(fb, strip_ref, (size_t)W * SH * 4);
  }
  for (int i = 0; i < ITERS; i++) {
    uint64_t t0 = now_ns();
    memset(fb, 0x11, (size_t)W * H * 4);
    memcpy(fb + (size_t)SH * W * 4, surf100, (size_t)W * SURF100_H * 4);
    memcpy(fb, strip_ref, (size_t)W * SH * 4);
    uint64_t t1 = now_ns();
    uint8_t b_strip = fb[0];
    uint8_t b_surf = fb[(size_t)SH * W * 4];
    uint8_t b_bg = fb[(size_t)W * H * 4 - 1];
    if (b_strip != strip_ref[0] || b_surf != 0x66 || b_bg != 0x11) return 5;
    g_sink ^= (uint64_t)b_strip ^ ((uint64_t)b_surf << 8) ^ ((uint64_t)b_bg << 16);
    c100[i] = t1 - t0;
  }
  qsort(c100, ITERS, sizeof(uint64_t), cmp_u64);

  /* 4a. Algorithm-matched 1-row L1 scratch strip verifier (primary strip_us, checks all 204,800 bytes) */
  uint64_t st[ITERS];
  uint8_t row_scratch[W * 4];
  render_strip_matched(fb, W, SH);
  const size_t probe_offs[7] = {
    0, (size_t)2 * W * 4 + 100, (size_t)12 * W * 4 + 68, (size_t)19 * W * 4 + 200,
    (size_t)28 * W * 4 + 68, (size_t)36 * W * 4 + 200, (size_t)39 * W * 4 + (size_t)W * 4 - 1
  };
  for (int p = 0; p < 7; p++) {
    fb[probe_offs[p]] ^= 1U;
    if (verify_strip_1row(fb, row_scratch, W, SH) != 0) return 6;
    fb[probe_offs[p]] ^= 1U;
  }
  for (int i = 0; i < 5; i++) {
    if (!verify_strip_1row(fb, row_scratch, W, SH)) return 2;
  }
  for (int i = 0; i < ITERS; i++) {
    uint64_t t0 = now_ns();
    int eq = verify_strip_1row(fb, row_scratch, W, SH);
    uint64_t t1 = now_ns();
    if (!eq) return 3;
    g_sink ^= (uint64_t)eq;
    st[i] = t1 - t0;
  }
  qsort(st, ITERS, sizeof(uint64_t), cmp_u64);

  /* 4b. Full 204,800-byte scratch alloc + render + memcmp baseline (strip_full_us) */
  uint64_t st_full[ITERS];
  for (int i = 0; i < 5; i++) {
    uint8_t *sc = (uint8_t *)calloc((size_t)W * SH * 4, 1);
    render_strip_matched(sc, W, SH);
    if (memcmp(fb, sc, (size_t)W * SH * 4) != 0) return 7;
    free(sc);
  }
  for (int i = 0; i < ITERS; i++) {
    uint64_t t0 = now_ns();
    uint8_t *sc = (uint8_t *)calloc((size_t)W * SH * 4, 1);
    render_strip_matched(sc, W, SH);
    int eq = memcmp(fb, sc, (size_t)W * SH * 4) == 0;
    free(sc);
    uint64_t t1 = now_ns();
    if (!eq) return 8;
    g_sink ^= (uint64_t)eq;
    st_full[i] = t1 - t0;
  }
  qsort(st_full, ITERS, sizeof(uint64_t), cmp_u64);

  printf("{\"root6_ns\":{\"p50\":%llu,\"p99\":%llu},"
         "\"comp10_us\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"comp100_us\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"strip_us\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"strip_full_us\":{\"p50\":%.2f,\"p99\":%.2f},"
         "\"strip_fnv\":%llu}\n",
         (unsigned long long)r6[ITERS / 2], (unsigned long long)r6[ITERS - 1],
         c10[ITERS / 2] / 1000.0, c10[ITERS - 1] / 1000.0,
         c100[ITERS / 2] / 1000.0, c100[ITERS - 1] / 1000.0,
         st[ITERS / 2] / 1000.0, st[ITERS - 1] / 1000.0,
         st_full[ITERS / 2] / 1000.0, st_full[ITERS - 1] / 1000.0,
         (unsigned long long)strip_fnv);
  free(fb); free(surf10); free(surf100); free(strip_ref);
  return 0;
}
