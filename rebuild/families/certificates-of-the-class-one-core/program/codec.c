/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
/* codec.c: the numbers of a tube as what a new computation leaves out.
   A tube: the solution X (nu power series of degree cd over the box, whole multiples of 2^-64), the inverse Y of the Jacobian along it (nu x nu series of degree yd), radii.
   X is predicted from the box and a rough start (Newton steps, then the mean of eight runs of centre_series): the true series, but for rounding errors.  Y is predicted from X
   itself by inverse_series, the same operations in the same order as when Y was made, so most of its numbers come out exactly.  What is left, in units of the last place of
   the prediction, is written by an adaptive arithmetic coder.  Whole numbers and double precision in a fixed order only: the same result on every machine. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
int centre_series(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, const double *x0, int cd, int form, double *X);
int inverse_series(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, const double *X, int cd, int yd, int form, double *Yo);

/* ---- arithmetic coder with adaptive bits: probability of a one in 1/65536, the first steps quick, then 1/40 */
typedef struct { uint16_t p, n; } Bit;
enum { CTX = 256, TREE = 64 };
typedef struct {
    int enc; uint8_t *buf; size_t cap, pos, len; uint64_t low; uint32_t range, code; uint8_t cache; uint64_t pend; int bad;
    Bit tree[CTX][TREE], top[CTX][TREE], esc[4];
} Coder;
static int RT[64];
static void put(Coder *c, uint8_t x)
{
    if (c->pos == c->cap) { uint8_t *q = realloc(c->buf, c->cap * 2 + 1024); if (!q) { c->bad = 1; return; } c->buf = q; c->cap = c->cap * 2 + 1024; }
    c->buf[c->pos++] = x;
}
static void shift(Coder *c)
{
    if ((uint32_t)c->low < 0xFF000000u || c->low >> 32) {
        uint8_t x = c->cache;
        do { put(c, (uint8_t)(x + (uint8_t)(c->low >> 32))); x = 0xFF; } while (--c->pend);
        c->cache = (uint8_t)(c->low >> 24);
    }
    c->pend++;
    c->low = (uint32_t)c->low << 8;
}
static uint8_t get(Coder *c) { return c->pos < c->len ? c->buf[c->pos++] : (c->pos++, 0); }
Coder *coder_open(const uint8_t *in, size_t len)
{
    Coder *c = calloc(1, sizeof(Coder));
    if (!c) return 0;
    for (int n = 0; n < 64; n++) RT[n] = 131072 / (2 * (n < 38 ? n : 38) + 3);
    for (int i = 0; i < CTX; i++) for (int j = 0; j < TREE; j++) c->tree[i][j].p = c->top[i][j].p = 32768;
    for (int i = 0; i < 4; i++) c->esc[i].p = 32768;
    c->range = 0xFFFFFFFFu;
    if (in) { c->buf = (uint8_t *)in; c->len = len; get(c); for (int i = 0; i < 4; i++) c->code = c->code << 8 | get(c); } else { c->enc = 1; c->pend = 1; }
    return c;
}
size_t coder_end(Coder *c) { if (c->enc) for (int i = 0; i < 5; i++) shift(c); return c->bad ? 0 : c->pos; }
const uint8_t *coder_bytes(Coder *c) { return c->buf; }
void coder_free(Coder *c) { if (c->enc) free(c->buf); free(c); }
static int bit(Coder *c, Bit *m, int b)
{
    uint32_t p = m->p < 64 ? 64 : m->p > 65472 ? 65472 : m->p;
    const uint32_t w = (c->range >> 16) * p;
    if (c->enc) { if (b) c->range = w; else { c->low += w; c->range -= w; } }
    else if (c->code < w) { b = 1; c->range = w; } else { b = 0; c->code -= w; c->range -= w; }
    while (c->range < 1u << 24) { c->range <<= 8; if (c->enc) shift(c); else c->code = c->code << 8 | get(c); }
    const int r = RT[m->n];
    m->p = (uint16_t)(m->p + (b ? ((65535 - m->p) * (int64_t)r >> 16) : -(m->p * (int64_t)r >> 16)));
    if (m->n < 38) m->n++;
    return b;
}
static u128 raw(Coder *c, u128 v, int n)
{
    u128 x = 0;
    for (int i = n - 1; i >= 0; i--) {
        c->range >>= 1;
        int b = (int)(v >> i & 1);
        if (c->enc) { if (b) c->low += c->range; } else { b = c->code >= c->range; if (b) c->code -= c->range; }
        while (c->range < 1u << 24) { c->range <<= 8; if (c->enc) shift(c); else c->code = c->code << 8 | get(c); }
        x = x << 1 | (unsigned)b;
    }
    return x;
}
static int size(u128 v) { int n = 0; while (v) { n++; v >>= 1; } return n; }
/* a whole number below 2^63 in size; returns its number of bits */
static int number(Coder *c, int ctx, i128 *v)
{
    int n = c->enc ? size(*v < 0 ? -(u128)*v : (u128)*v) : 0, m = 1, neg;
    if (n > 63) { c->bad = 1; n = 63; }
    for (int i = 5; i >= 0; i--) { const int b = bit(c, &c->tree[ctx][m], n >> i & 1); m = 2 * m + b; }
    n = m - 64;
    if (!n) { *v = 0; return 0; }
    neg = (int)raw(c, *v < 0, 1);
    u128 x = c->enc ? (*v < 0 ? -(u128)*v : (u128)*v) : 0, y = 1;
    if (n > 1) { y = 2 | (unsigned)bit(c, &c->top[ctx][n], (int)(x >> (n - 2) & 1)); if (n > 2) y = y << (n - 2) | raw(c, x & (((u128)1 << (n - 2)) - 1), n - 2); }
    *v = neg ? -(i128)y : (i128)y;
    return n;
}
void coder_number(Coder *c, int ctx, int64_t *v) { i128 x = *v; number(c, 200 + ctx, &x); *v = (int64_t)x; }

/* the prediction p of a number and its last place; the text has the double, rounded to a multiple of 2^-64 */
static i128 fixed(double p, int *lu)
{
    int e;
    if (p == 0) { *lu = 0; return 0; }
    frexp(p, &e);
    *lu = e + 11 > 0 ? e + 11 : 0;                                       /* last place 2^(e - 53) in units of 2^-64 */
    if (e > 62) { *lu = 0; return 0; }
    return (i128)rint(ldexp(p, 64));
}
static void left(Coder *c, int esc, int base, int lo, int hi, int *s, double p, i128 *v)
{
    int lu, n;
    const i128 q = fixed(p, &lu);
    int e = (s[0] + s[1] + 1 >> 1) - lu;
    e = e < lo ? lo : e > hi ? hi : e;
    i128 d = c->enc ? *v - q : 0;
    const int odd = bit(c, &c->esc[esc], (int)((d & (((i128)1 << lu) - 1)) != 0));
    if (!odd) d >>= lu;                                                  /* a multiple of the last place */
    n = number(c, base + e - lo, &d);
    if (!odd) d = (i128)((u128)d << lu);
    if (!c->enc) *v = q + d;
    s[1] = s[0]; s[0] = n ? n + (odd ? 0 : lu) : lu > 0 ? lu - 1 : 0;
}
/* one tube.  X: nu x 2 x nX, Y: nu x nu x 2 x nY whole numbers of 128 bits; start: 2 nu whole numbers in units of 2^-bits */
int tube(Coder *c, int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, int cd, int yd, int form, const int64_t *start, int bits, i128 *X, i128 *Y)
{
    const int nX = (cd + 1) * (cd + 2) * (cd + 3) / 6, nY = (yd + 1) * (yd + 2) * (yd + 3) / 6, N = 2 * nu * nX;
    double x[48], *P = malloc(sizeof(double) * (size_t)N), *M = calloc((size_t)N, sizeof(double)), *Q = malloc(sizeof(double) * (size_t)(2 * nu * nu * nY));
    int rc = 1;
    if (!P || !M || !Q || nu > 24) goto end;
    for (int i = 0; i < 2 * nu; i++) x[i] = ldexp((double)start[i], -bits);
    for (int r = 0; r < 4; r++) if (centre_series(np, op, a, b, kr, ki, nu, out, pc, h, x, 0, form, x)) goto end;
    for (int r = 0; r < 9; r++) {
        if (centre_series(np, op, a, b, kr, ki, nu, out, pc, h, x, cd, form, P)) goto end;
        for (int i = 0; i < nu; i++) { x[2 * i] = P[2 * i * nX]; x[2 * i + 1] = P[2 * i * nX + 1]; }
        if (r) for (int i = 0; i < N; i++) M[i] += P[i];
    }
    for (int i = 0; i < N; i++) { M[i] /= 8; if (!isfinite(M[i]) || fabs(M[i]) > 1e9) goto end; }
    for (int i = 0; i < nu; i++) for (int q = 0; q < 2; q++) {
        int s[2] = {12, 12};
        for (int k = 0; k < nX; k++) left(c, 0, k ? 24 : 0, -3, 20, s, M[2 * (i * nX + k) + q], X + (2 * i + q) * nX + k);
    }
    for (int i = 0; i < nu; i++) for (int k = 0; k < nX; k++) for (int q = 0; q < 2; q++) P[2 * (i * nX + k) + q] = ldexp((double)X[(2 * i + q) * nX + k], -64);
    if (inverse_series(np, op, a, b, kr, ki, nu, out, pc, h, P, cd, yd, form, Q)) goto end;
    for (int i = 0; i < nu * nu; i++) for (int q = 0; q < 2; q++) {
        int s[2] = {0, 0}, d = 0, e = 1;
        for (int k = 0; k < nY; k++) { if (k == e) { d++; e = (d + 1) * (d + 2) * (d + 3) / 6; } left(c, 1, 48 + 19 * d, -6, 12, s, Q[2 * (i * nY + k) + q], Y + (2 * i + q) * nY + k); }
    }
    rc = c->bad;
end:
    free(P); free(M); free(Q);
    return rc;
}
