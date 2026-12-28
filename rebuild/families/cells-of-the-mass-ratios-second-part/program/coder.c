/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
/* coder.c: small differences between two lists of numbers, packed.
   A list is a table of m rows and K numbers a row (K = 165: a centre polynomial of degree 8, K = 20: an inverse polynomial of degree 3), in units 2^-64.  base holds it as
   pairs of doubles (h, l), truth as doubles.  A number of the size 2^e has the unit u = 2^max(0, e - 52) (the last place of a double, but never less than 1); stored is the
   whole number  d = truth / u - nearest(base / u).
   The size of d is predicted from the numbers before it in the row and from the place in the row; the number of binary digits of d, seen from there, and its next two digits
   go through an adaptive arithmetic coder, the other digits and the sign as they are.  Whole numbers only, so writer and reader stay in step on every machine.
   cc -O3 -ffp-contract=off -shared -fPIC -o coder.so coder.c -lm */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
enum { MR = 2048, CT = 24, LV = 32 };
typedef struct { uint16_t a, b; } Pr;                                       /* two estimates of a probability, quick and slow, 16 bits */
typedef struct {
    int write; uint64_t low; uint32_t range, code; uint8_t cache; uint64_t pend; int first;
    uint8_t *buf; size_t n, cap;
    int32_t B[2][165], A[2][MR]; int seen[2];
    Pr t[2][CT][LV], m1[2][CT][LV], m2[2][CT][LV][2];
} H;
static void out(H *h, uint8_t c) { if (h->n == h->cap) { h->cap = h->cap * 2 + 4096; h->buf = realloc(h->buf, h->cap); } h->buf[h->n++] = c; }
static uint8_t in(H *h) { return h->n < h->cap ? h->buf[h->n++] : (h->n++, 0); }
static void shift(H *h)
{
    if ((uint32_t)h->low < 0xff000000u || (h->low >> 32)) {
        const uint8_t c = (uint8_t)(h->low >> 32);
        if (!h->first) out(h, (uint8_t)(h->cache + c)); else h->first = 0;
        for (; h->pend; h->pend--) out(h, (uint8_t)(0xff + c));
        h->cache = (uint8_t)(h->low >> 24);
    } else h->pend++;
    h->low = (uint32_t)h->low << 8;
}
static void norm(H *h) { while (h->range < (1u << 24)) { h->range <<= 8; if (h->write) shift(h); else h->code = h->code << 8 | in(h); } }
static int bit(H *h, Pr *p, int v)
{
    const uint32_t q = ((uint32_t)p->a + p->b) >> 1, r = (h->range >> 16) * (q < 64 ? 64 : q > 65472 ? 65472 : q);       /* probability of 0 */
    if (h->write) { if (v) { h->low += r; h->range -= r; } else h->range = r; }
    else { v = h->code >= r; if (v) { h->code -= r; h->range -= r; } else h->range = r; }
    if (v) { p->a -= p->a >> 4; p->b -= p->b >> 7; } else { p->a += (65535 - p->a) >> 4; p->b += (65535 - p->b) >> 7; }
    norm(h);
    return v;
}
static uint64_t raw(H *h, int n, uint64_t v)
{
    uint64_t x = 0;
    while (n > 0) {
        const int k = n > 16 ? 16 : n;
        h->range >>= k; n -= k;
        if (h->write) h->low += (uint64_t)h->range * (uint32_t)(v >> n & ((1u << k) - 1));
        else { uint32_t c = h->code / h->range; if (c >> k) c = (1u << k) - 1; h->code -= c * h->range; x = x << k | c; }
        norm(h);
    }
    return x;
}
static int digits(uint64_t n) { return n ? 64 - __builtin_clzll(n) : 0; }
static int size8(uint64_t n) { const int b = digits(n); return n ? 256 * b + (int)(((n << (64 - b)) >> 55) & 255) : 0; }          /* about 256 (1 + log2 n) */
/* one whole number with the predicted size s (256 a binary digit); ESC = the number is no whole one and follows as 64 bits */
#define ESC INT64_MIN
static int64_t one(H *h, int kind, int s, int64_t d)
{
    const int c = s < 0 ? 0 : s >> 6, w = c >> 2, ct = w < 5 ? c : 20 + (c & 3), lo = w < 12 ? 0 : w - 12;
    int t = 0, b = 0, x;
    uint64_t n = 0;
    if (h->write) { if (d == ESC) t = LV - 1; else { n = d < 0 ? 0 - (uint64_t)d : (uint64_t)d; b = digits(n); t = b < lo || b - lo >= LV - 2 ? LV - 2 : b - lo; } }
    for (int i = 4, k = 1, v = 0; i >= 0; i--) { x = bit(h, &h->t[kind][ct][k], t >> i & 1); v = v << 1 | x; k = k << 1 | x; if (!i) t = v; }
    if (t == LV - 1) return ESC;
    if (t == LV - 2) { const int y = (int)raw(h, 6, b); if (!h->write) b = y; n = b > 1 ? raw(h, b - 1, h->write ? n & ((1ull << (b - 1)) - 1) : 0) | (h->write ? 0 : 1ull << (b - 1)) : b; if (h->write) n = d < 0 ? 0 - (uint64_t)d : (uint64_t)d; }
    else {
        b = t + lo;
        if (b > 1) {
            const uint64_t y = n;
            n = 2 | bit(h, &h->m1[kind][ct][t], y >> (b - 2) & 1);
            if (b > 2) n = n << 1 | bit(h, &h->m2[kind][ct][t][n & 1], y >> (b - 3) & 1);
            if (b > 3) { const uint64_t z = raw(h, b - 3, y & ((1ull << (b - 3)) - 1)); n = n << (b - 3) | (h->write ? y & ((1ull << (b - 3)) - 1) : z); }
        } else n = b;
    }
    if (!n) return 0;
    x = (int)raw(h, 1, d < 0);
    if (h->write) return d;
    return x ? (int64_t)(0 - n) : (int64_t)n;
}
H *coder_open(int write, const uint8_t *data, size_t len, const int32_t *prior)       /* prior: 165 + 20 sizes by the place in the row */
{
    H *h = calloc(1, sizeof(H));
    if (!h) return 0;
    h->write = write; h->range = 0xffffffffu; h->first = 1;
    for (int i = 0; i < 165; i++) h->B[0][i] = prior[i];
    for (int i = 0; i < 20; i++) h->B[1][i] = prior[165 + i];
    Pr *p = (Pr *)h->t; const size_t n = (sizeof h->t + sizeof h->m1 + sizeof h->m2) / sizeof(Pr);
    for (size_t i = 0; i < n; i++) p[i] = (Pr){32768, 32768};
    if (!write) { h->buf = (uint8_t *)data; h->cap = len; for (int i = 0; i < 4; i++) h->code = h->code << 8 | in(h); }
    return h;
}
/* a table; writing: truth is read, reading: truth is filled.  1 = a number did not fit */
int coder_table(H *h, int K, int m, const double *base, double *truth)
{
    const int kind = K == 20;
    if (m > MR) return 1;
    for (int r = 0; r < m; r++) {
        int32_t A = r < h->seen[kind] ? h->A[kind][r] : r ? h->A[kind][r - 1] : 12 * 256;
        for (int k = 0; k < K; k++) {
            const double *v = base + 2 * ((size_t)r * K + k);
            int e = 0;
            if (v[0] != 0) frexp(v[0], &e);
            const double u = e > 53 ? ldexp(1., e - 53) : 1., q = v[0] / u, f = floor(q), nb = f + floor((q - f) + v[1] / u + .5);
            double *t = truth + (size_t)r * K + k;
            int64_t d = 0;
            if (h->write) { const double z = *t / u; d = z != floor(z) || !(fabs(z - nb) < 0x1p61) ? ESC : (int64_t)(z - nb); }
            const int s = A + h->B[kind][k];
            d = one(h, kind, s, d);
            if (d == ESC) { union { double d; uint64_t i; } w = {h->write ? *t : 0}; const uint64_t x = raw(h, 64, w.i); if (!h->write) { w.i = x; *t = w.d; } continue; }
            if (!h->write) *t = (nb + (double)d) * u;
            const int g = size8(d < 0 ? 0 - (uint64_t)d : (uint64_t)d) - s;
            A += k < 6 ? g / 4 : k < 24 ? g / 12 : g / 28;
            h->B[kind][k] += g / 96;
        }
        h->A[kind][r] = A;
    }
    if (m > h->seen[kind]) h->seen[kind] = m;
    return 0;
}
size_t coder_close(H *h, uint8_t *to, size_t room)                         /* writing: the bytes (to may be 0 to ask for their number); reading: the bytes used */
{
    if (h->write && h->first != 2) { for (int i = 0; i < 5; i++) shift(h); h->first = 2; }
    const size_t n = h->n;
    if (to && h->write && n <= room) memcpy(to, h->buf, n);
    if (to || !h->write) { if (h->write) free(h->buf); free(h); }
    return n;
}

/* bytes with 7 binary digits each and the highest one always set, so that no word can stand in a table by accident: n bytes -> (8 n + 6) / 7 bytes, and back */
size_t seven(const uint8_t *x, size_t n, uint8_t *o) { size_t m = 0; uint32_t a = 0; int k = 0; for (size_t i = 0; i < n; i++) { a = a << 8 | x[i]; k += 8; while (k >= 7) { k -= 7; o[m++] = 128 | (a >> k & 127); } a &= (1u << k) - 1; } if (k) o[m++] = 128 | (a << (7 - k) & 127); return m; }
size_t eight(const uint8_t *x, size_t n, uint8_t *o) { size_t m = 0; uint32_t a = 0; int k = 0; for (size_t i = 0; i < n; i++) { a = a << 7 | (x[i] & 127); k += 7; if (k >= 8) { k -= 8; o[m++] = a >> k & 255; } a &= (1u << k) - 1; } return m; }
