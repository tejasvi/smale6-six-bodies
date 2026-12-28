/* products.c: PRODUCTS OF PACKED POLYNOMIALS IN WHOLE NUMBERS.  A polynomial in three letters to order d with whole coefficients is kept as one number: the coefficient of the monomial with
   exponents (e0, e1, e2) stands at place e0 + B e1 + B^2 e2, B = 2 d + 1, a place has `size` bytes, and negative coefficients borrow from the next place.  With 2^(8 size - 1) added
   at every place all places hold numbers >= 0; in this form (`biased`) the polynomials come in.  The Lean kernel multiplies the big numbers; only (d + 1)(d + 2)(d + 3) / 6 of the places
   are used, so here the coefficients themselves are multiplied, exactly, in 128 bits or in three sums of 128 bits.  Every routine returns 1 when a coefficient is out of its range; the
   caller (ptmc1_fast_v1.py) then does the step with python's whole numbers.  Compile with a compiler that knows __int128 (gcc, clang). */
#include <stdint.h>
#include <string.h>
typedef __int128 I;
typedef unsigned __int128 U;
enum { TOP = 10, BASE = 2 * TOP + 1, KEPT = (TOP + 1) * (TOP + 2) * (TOP + 3) / 6, ALL = BASE * BASE * BASE, LOW = 40 };
typedef struct { int n; int at[KEPT]; I r[KEPT], i[KEPT]; I norm, most; } Model;            /* the coefficients that are not zero, their places; norm: sum, most: largest of |r| + |i| */
typedef struct { uint64_t w[4]; } X;                                                          /* 256 bits, two's complement */

static int kept(int d, int *at) { int n = 0; const int b = 2 * d + 1; for (int x = 0; x <= d; x++) for (int y = 0; x + y <= d; y++) for (int z = 0; x + y + z <= d; z++) at[n++] = x + b * y + b * b * z; return n; }
static X wide(I v) { const uint64_t s = v < 0 ? ~0ull : 0; return (X){{(uint64_t)v, (uint64_t)((U)v >> 64), s, s}}; }
static X plus(X a, X b) { X c; U t = 0; for (int k = 0; k < 4; k++) { t += (U)a.w[k] + b.w[k]; c.w[k] = (uint64_t)t; t >>= 64; } return c; }
static X left(X a, int s) { X c; const int q = s / 64, r = s % 64; for (int k = 3; k >= 0; k--) c.w[k] = (k >= q ? a.w[k - q] << r : 0) | (r && k > q ? a.w[k - q - 1] >> (64 - r) : 0); return c; }
static X absolute(X a) { if (!(a.w[3] >> 63)) return a; for (int k = 0; k < 4; k++) a.w[k] = ~a.w[k]; return plus(a, wide(1)); }
/* one place: size bytes -> number less 2^(8 size - 1); 1 if it has more than 100 bits */
static int coefficient(const unsigned char *x, int size, I *out)
{
    X v = {{0, 0, 0, 0}};
    memcpy(v.w, x, size);
    const int b = 8 * size - 1;
    X m = {{0, 0, 0, 0}};
    m.w[b / 64] = 1ull << (b % 64);
    for (int k = 0; k < 4; k++) m.w[k] = ~m.w[k];
    v = plus(plus(v, m), wide(1));
    const I q = (I)((U)v.w[1] << 64 | v.w[0]);
    const uint64_t s = q < 0 ? ~0ull : 0;
    *out = q;
    return v.w[2] != s || v.w[3] != s || q >= (I)1 << 100 || q <= -((I)1 << 100);
}
/* a biased number of `places` places -> 1 if a place that is not kept holds anything */
static int empty(const unsigned char *x, int size, int places, const char *keep)
{
    unsigned char z[32] = {0};
    z[size - 1] = 128;
    for (int p = 0; p < places; p++) if (!keep[p] && memcmp(x + (size_t)p * size, z, size)) return 1;
    return 0;
}
/* the complex polynomial re + i im out of its two biased numbers of B^2 d + 1 places; m: room for one Model */
int unpack(int d, int size, const unsigned char *re, const unsigned char *im, Model *m)
{
    int at[KEPT];
    char keep[ALL] = {0};
    if (d > TOP || size > 31) return 1;
    const int n = kept(d, at), places = (2 * d + 1) * (2 * d + 1) * d + 1;
    for (int k = 0; k < n; k++) keep[at[k]] = 1;
    if (empty(re, size, places, keep) || empty(im, size, places, keep)) return 1;
    m->n = 0; m->norm = m->most = 0;
    for (int k = 0; k < n; k++) {
        I r, i;
        if (coefficient(re + (size_t)at[k] * size, size, &r) || coefficient(im + (size_t)at[k] * size, size, &i)) return 1;
        if (!r && !i) continue;
        const I s = (r < 0 ? -r : r) + (i < 0 ? -i : i);
        m->at[m->n] = at[k]; m->r[m->n] = r; m->i[m->n++] = i; m->norm += s;
        if (s > m->most) m->most = s;
    }
    return 0;
}
int size_of_model(void) { return sizeof(Model); }
/* sums at all places: small, when every one stays below 2^126 and all factors below 2^63: one number a place; else three, for the factors cut at 2^LOW */
typedef struct { int small; I r[ALL], i[ALL], r1[ALL], i1[ALL], r2[ALL], i2[ALL]; } Sums;
static _Thread_local Sums S;
static double real(I v) { return (double)v; }
static void clear(int all, int small)
{
    S.small = small;
    memset(S.r, 0, sizeof(I) * all); memset(S.i, 0, sizeof(I) * all);
    if (!small) { memset(S.r1, 0, sizeof(I) * all); memset(S.i1, 0, sizeof(I) * all); memset(S.r2, 0, sizeof(I) * all); memset(S.i2, 0, sizeof(I) * all); }
}
static void add_product(const Model *a, const Model *b)
{
    if (a->n > b->n) { const Model *t = a; a = b; b = t; }
    if (S.small) {
        int64_t r[KEPT], i[KEPT];
        for (int k = 0; k < b->n; k++) { r[k] = (int64_t)b->r[k]; i[k] = (int64_t)b->i[k]; }
        for (int j = 0; j < a->n; j++) {
            const int64_t x = (int64_t)a->r[j], y = (int64_t)a->i[j];
            I *p = S.r + a->at[j], *q = S.i + a->at[j];
            if (y == 0) for (int k = 0; k < b->n; k++) { p[b->at[k]] += (I)x * r[k]; q[b->at[k]] += (I)x * i[k]; }
            else for (int k = 0; k < b->n; k++) { p[b->at[k]] += (I)x * r[k] - (I)y * i[k]; q[b->at[k]] += (I)x * i[k] + (I)y * r[k]; }
        }
        return;
    }
    const I low = ((I)1 << LOW) - 1;
    for (int j = 0; j < a->n; j++) {
        const I x1 = a->r[j] >> LOW, y1 = a->i[j] >> LOW, x0 = a->r[j] & low, y0 = a->i[j] & low;
        const int t = a->at[j];
        for (int k = 0; k < b->n; k++) {
            const int64_t u1 = (int64_t)(b->r[k] >> LOW), v1 = (int64_t)(b->i[k] >> LOW), u0 = (int64_t)(b->r[k] & low), v0 = (int64_t)(b->i[k] & low);
            const int s = t + b->at[k];
            S.r[s] += x0 * u0 - y0 * v0; S.i[s] += x0 * v0 + y0 * u0;
            S.r1[s] += x1 * u0 + x0 * u1 - y1 * v0 - y0 * v1; S.i1[s] += x1 * v0 + x0 * v1 + y1 * u0 + y0 * u1;
            S.r2[s] += x1 * u1 - y1 * v1; S.i2[s] += x1 * v1 + y1 * u1;
        }
    }
}
static X place(int s, int im)
{
    if (S.small) return wide(im ? S.i[s] : S.r[s]);
    return plus(plus(wide(im ? S.i[s] : S.r[s]), left(wide(im ? S.i1[s] : S.r1[s]), LOW)), left(wide(im ? S.i2[s] : S.r2[s]), 2 * LOW));
}
/* can the sum of |products| stay below 2^126, with factors below 2^63? */
static int fits(const Model *a, const Model *b, double *bound) { *bound += real(a->norm) * real(b->most); return real(a->most) < 9e18 && real(b->most) < 9e18; }
/* a b: every kept coefficient divided by 2^shift and rounded down, as biased numbers (2^(8 size - 1 - shift) added at the kept places, the others 0);
   sums: |coefficients| before the division, over the kept places and over the others (32 bytes each) */
int product(int d, int size, int shift, const Model *a, const Model *b, unsigned char *re, unsigned char *im, unsigned char *sums)
{
    int at[KEPT];
    static _Thread_local char keep[ALL];
    const int n = kept(d, at), all = (2 * d + 1) * (2 * d + 1) * (2 * d + 1), places = (2 * d + 1) * (2 * d + 1) * d + 1, top = 8 * size - 1 - shift;
    double bound = 0;
    clear(all, fits(a, b, &bound) && bound < 8e37);
    if (bound > 1e54 || top > 126) return 1;
    add_product(a, b);
    memset(keep, 0, all);
    for (int k = 0; k < n; k++) keep[at[k]] = 1;
    memset(re, 0, (size_t)places * size); memset(im, 0, (size_t)places * size);
    X in = wide(0), out = wide(0);
    for (int s = 0; s < all; s++) {
        const X r = place(s, 0), i = place(s, 1);
        if (!keep[s]) { out = plus(out, plus(absolute(r), absolute(i))); continue; }
        in = plus(in, plus(absolute(r), absolute(i)));
        for (int c = 0; c < 2; c++) {
            const X v = c ? i : r;
            const U lo = (U)v.w[1] << 64 | v.w[0], hi = (U)v.w[3] << 64 | v.w[2];
            const I q = (I)(lo >> shift | hi << (128 - shift));                             /* below 2^126, because the bound is below 2^180 */
            const U z = (U)(q + ((I)1 << top));
            memcpy((c ? im : re) + (size_t)s * size, &z, size < 16 ? size : 16);
        }
    }
    memcpy(sums, in.w, 32); memcpy(sums + 32, out.w, 32);
    return 0;
}
/* first + sum over k of a[k] b[k], first: a whole number of 128 bits at place 0; total: the sum of |coefficients| over all places, real and imaginary parts */
int row(int d, int n, const unsigned char *first, const Model *const *a, const Model *const *b, unsigned char *total)
{
    const int all = (2 * d + 1) * (2 * d + 1) * (2 * d + 1);
    I f;
    memcpy(&f, first, 16);
    double bound = real(f < 0 ? -f : f);
    int small = 1;
    for (int k = 0; k < n; k++) small &= fits(a[k], b[k], &bound);
    clear(all, small && bound < 8e37);
    if (bound > 1e54) return 1;
    S.r[0] = f;
    for (int k = 0; k < n; k++) add_product(a[k], b[k]);
    X t = wide(0);
    if (S.small) { U u = 0; int m = 0; for (int s = 0; s < all; s++) { const I r = S.r[s], i = S.i[s]; u += (U)(r < 0 ? -r : r) + (U)(i < 0 ? -i : i); if (++m == 1) { t = plus(t, (X){{(uint64_t)u, (uint64_t)(u >> 64), 0, 0}}); u = 0; m = 0; } } }
    else for (int s = 0; s < all; s++) t = plus(t, plus(absolute(place(s, 0)), absolute(place(s, 1))));
    memcpy(total, t.w, 32);
    return 0;
}
/* the sum of |coefficients| of a biased number with `places` places, and whether each of them has at most `top` bits and only kept places are used (`good`) */
int norm(int d, int size, const unsigned char *x, unsigned char *sum)
{
    int at[KEPT];
    char keep[ALL] = {0};
    if (d > TOP || size > 31) return 1;
    const int n = kept(d, at), places = (2 * d + 1) * (2 * d + 1) * d + 1;
    I s = 0;
    for (int k = 0; k < n; k++) keep[at[k]] = 1;
    if (empty(x, size, places, keep)) return 1;
    for (int k = 0; k < n; k++) { I c; if (coefficient(x + (size_t)at[k] * size, size, &c)) return 1; s += c < 0 ? -c : c; }
    memcpy(sum, &s, 16);
    return 0;
}
