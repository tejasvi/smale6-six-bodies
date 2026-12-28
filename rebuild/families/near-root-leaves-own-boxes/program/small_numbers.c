/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
/* small_numbers.c: a list of whole numbers, most of them 0, as few bytes: a binary range coder with one adaptive probability for each context.  Build:  gcc -O2 -shared -fPIC -o small_numbers.so small_numbers.c */
#include <stdint.h>
#include <stdlib.h>
typedef struct { uint16_t p; uint8_t n; } bit;                    /* probability of a 0 in 1/65536, number of uses */
typedef struct { uint64_t low; uint32_t range; uint8_t cache; uint64_t run; uint8_t *o; long n, cap; } enc;
typedef struct { uint32_t code, range; const uint8_t *i; long n, len; } dec;
static void put(enc *e, uint8_t b) { if (e->n < e->cap) e->o[e->n] = b; e->n++; }
static void shift(enc *e) { if ((uint32_t)e->low < 0xFF000000u || (e->low >> 32)) { uint8_t c = e->cache; do { put(e, (uint8_t)(c + (uint8_t)(e->low >> 32))); c = 0xFF; } while (--e->run); e->cache = (uint8_t)(e->low >> 24); } e->run++; e->low = (e->low & 0x00FFFFFF) << 8; }
static void learn(bit *b, int v) { int r = b->n < 60 ? b->n + 2 : 62; if (b->n < 60) b->n++; int t = v ? 0 : 65535, d = (t - (int)b->p) / r; int q = (int)b->p + d; b->p = (uint16_t)(q < 64 ? 64 : q > 65472 ? 65472 : q); }
static void ebit(enc *e, bit *b, int v) { uint32_t m = (e->range >> 16) * b->p; if (!v) e->range = m; else { e->low += m; e->range -= m; } learn(b, v); while (e->range < (1u << 24)) { e->range <<= 8; shift(e); } }
static void eraw(enc *e, int v) { e->range >>= 1; if (v) e->low += e->range; while (e->range < (1u << 24)) { e->range <<= 8; shift(e); } }
static uint8_t next(dec *d) { return d->n < d->len ? d->i[d->n++] : (d->n++, 0); }
static int dbit(dec *d, bit *b) { uint32_t m = (d->range >> 16) * b->p; int v; if (d->code < m) { d->range = m; v = 0; } else { d->code -= m; d->range -= m; v = 1; } learn(b, v); while (d->range < (1u << 24)) { d->range <<= 8; d->code = d->code << 8 | next(d); } return v; }
static int draw(dec *d) { d->range >>= 1; int v = d->code >= d->range; if (v) d->code -= d->range; while (d->range < (1u << 24)) { d->range <<= 8; d->code = d->code << 8 | next(d); } return v; }
/* a context has 1 (zero or not) + 1 (sign) + 64 (length) probabilities */
#define W 66
static bit *fresh(int nc) { bit *b = malloc(sizeof(bit) * (size_t)nc * W); for (long i = 0; i < (long)nc * W; i++) { b[i].p = 32768; b[i].n = 0; } return b; }
long encode_numbers(const int64_t *v, const int32_t *c, long n, int nc, uint8_t *out, long cap)
{ enc e = { 0, 0xFFFFFFFFu, 0, 1, out, 0, cap }; bit *B = fresh(nc);
  for (long i = 0; i < n; i++) { bit *b = B + (size_t)c[i] * W; int64_t x = v[i]; ebit(&e, b, x != 0); if (!x) continue; ebit(&e, b + 1, x < 0); uint64_t a = x < 0 ? (uint64_t)(-x) : (uint64_t)x; int L = 64 - __builtin_clzll(a); for (int k = 1; k < L; k++) ebit(&e, b + 1 + k, 1); if (L < 64) ebit(&e, b + 1 + L, 0); for (int k = L - 2; k >= 0; k--) eraw(&e, (a >> k) & 1); }
  for (int i = 0; i < 5; i++) shift(&e);
  free(B); return e.n; }
long decode_numbers(const uint8_t *in, long len, const int32_t *c, long n, int nc, int64_t *v)
{ dec d = { 0, 0xFFFFFFFFu, in, 0, len }; for (int i = 0; i < 5; i++) d.code = d.code << 8 | next(&d); bit *B = fresh(nc);
  for (long i = 0; i < n; i++) { bit *b = B + (size_t)c[i] * W; if (!dbit(&d, b)) { v[i] = 0; continue; } int s = dbit(&d, b + 1), L = 1; while (L < 64 && dbit(&d, b + 1 + L)) L++; uint64_t a = 1; for (int k = L - 2; k >= 0; k--) a = a << 1 | (uint64_t)draw(&d); v[i] = s ? -(int64_t)a : (int64_t)a; }
  free(B); return d.n; }
