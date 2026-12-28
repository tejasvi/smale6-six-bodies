/* product.c: the product of two complex polynomials with a rest, in whole numbers, the same numbers as mul() in exact.py computes with Python's long integers, some ten times faster.
   A polynomial of degree 8 in two variables is one whole number: the coefficient of x^e y^f stands in the 184 bits from 184 (e + 17 f) on (45 places of 137), signed.  Every operand
   comes with 2^183 added in each place, so every place is 23 bytes without a sign.  The product is cut to degree 8 and divided by 2^60, rounded down in every place.
   Returns 1 without a result when a number is larger than these steps allow (then exact.py takes its own way): exact or not at all.
   cc -O3 -shared -fPIC -o product.so product.c */
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef uint64_t u64; typedef int64_t i64;
enum { D = 8, B = 2 * D + 1, SLOTS = B * D + 1, KEPT = 45, WIDTH = 23, SHIFT = 60 };
typedef struct { int e, f; u64 l; i64 h; } Term;                 /* h 2^64 + l */

/* the coefficients of one operand; size: sum of their absolute values; -1: too large, or a place that must be empty is not */
static int read(const unsigned char *s, i128 *c, double *size)
{
    int k = 0;
    for (int j = 0; j < SLOTS; j++) {
        const int e = j % B, f = j / B;
        u64 w[3] = {0, 0, 0};
        memcpy(w, s + WIDTH * j, WIDTH);
        const u64 t = w[2] - ((u64)1 << 55);                       /* the third word of the signed number */
        const i64 top = (i64)w[1];
        if (e + f > D) { if (w[0] | w[1] | t) return -1; continue; }
        if (t != (top < 0 ? ~(u64)0 : 0) || top >= (i64)1 << 40 || top < -((i64)1 << 40)) return -1;
        c[k] = (i128)(((u128)w[1] << 64) | w[0]);
        *size += c[k] < 0 ? -(double)c[k] : (double)c[k];
        k++;
    }
    return 0;
}
static int terms(const i128 *c, Term *t)
{
    int n = 0, k = 0;
    for (int f = 0; f <= D; f++) for (int e = 0; e + f <= D; e++, k++) if (c[k]) t[n++] = (Term){e, f, (u64)c[k], (i64)(c[k] >> 64)};
    return n;
}
/* the sums of one place in three parts: low + 2^64 middle + 2^128 high */
typedef struct { i128 low, mid, high; } Sum;
static void add_product(int n, const Term *a, int m, const Term *b, Sum (*S)[B])
{
    for (int i = 0; i < n; i++) {
        const u64 l = a[i].l; const i64 h = a[i].h;
        Sum (*T)[B] = S + a[i].f;
        for (int k = 0; k < m; k++) {
            Sum *s = &T[b[k].f][a[i].e + b[k].e];
            const u128 p = (u128)l * b[k].l;
            s->low += (u64)p;
            s->mid += (i128)(u64)(p >> 64) + (i128)h * b[k].l + (i128)b[k].h * l;
            s->high += (i128)h * b[k].h;
        }
    }
}
/* one place of the result: rounded into out, or only counted; the absolute value goes into total (three words side by side) */
static void place(i128 low, i128 mid, i128 high, unsigned char *out, u128 *total)
{
    u64 t0 = (u64)low, t1, t2;
    mid += low >> 64; t1 = (u64)mid; high += mid >> 64; t2 = (u64)high;
    if (out) {
        u64 r[3] = {t0 >> SHIFT | t1 << (64 - SHIFT), t1 >> SHIFT | t2 << (64 - SHIFT), (u64)((i64)t2 >> SHIFT) + ((u64)1 << 55)};
        memcpy(out, r, WIDTH);
    }
    if ((i64)t2 < 0) { t0 = ~t0 + 1; t1 = ~t1 + (t0 == 0); t2 = ~t2 + (t0 == 0 && t1 == 0); }
    total[0] += t0; total[1] += t1; total[2] += t2;
}
static void words(u128 *t, u64 *w) { w[0] = (u64)t[0]; t[1] += t[0] >> 64; w[1] = (u64)t[1]; t[2] += t[1] >> 64; w[2] = (u64)t[2]; w[3] = (u64)(t[2] >> 64); }

/* a = a0 + i a1, b = b0 + i b1; re, im: 137 places; sums: the absolute values of all kept places (four words), then of all places cut off (four words) */
int product(const unsigned char *a0, const unsigned char *a1, const unsigned char *b0, const unsigned char *b1, unsigned char *re, unsigned char *im, u64 *sums)
{
    i128 x[4][KEPT], y[3][KEPT];
    double p = 0, q = 0;
    if (read(a0, x[0], &p) || read(a1, x[1], &p) || read(b0, x[2], &q) || read(b1, x[3], &q) || !(p * q < 0x1p180)) return 1;
    for (int k = 0; k < KEPT; k++) { y[0][k] = x[0][k] + x[1][k]; y[1][k] = x[3][k] - x[2][k]; y[2][k] = x[2][k] + x[3][k]; }
    Term t[6][KEPT];
    int n[6];
    n[0] = terms(x[2], t[0]); n[1] = terms(y[0], t[1]);            /* b0 (a0 + a1) */
    n[2] = terms(x[0], t[2]); n[3] = terms(y[1], t[3]);            /* a0 (b1 - b0) */
    n[4] = terms(x[1], t[4]); n[5] = terms(y[2], t[5]);            /* a1 (b0 + b1) */
    static __thread Sum S[3][B][B];
    memset(S, 0, sizeof S);
    for (int k = 0; k < 3; k++) add_product(n[2 * k], t[2 * k], n[2 * k + 1], t[2 * k + 1], S[k]);
    u128 kept[3] = {0, 0, 0}, cut[3] = {0, 0, 0};
    memset(re, 0, WIDTH * SLOTS); memset(im, 0, WIDTH * SLOTS);
    for (int f = 0; f <= 2 * D; f++) for (int e = 0; e + f <= 2 * D; e++) {
        const Sum u = S[0][f][e], v = S[1][f][e], w = S[2][f][e];
        const int in = e + f <= D, j = WIDTH * (e + B * f);
        place(u.low - w.low, u.mid - w.mid, u.high - w.high, in ? re + j : 0, in ? kept : cut);
        place(u.low + v.low, u.mid + v.mid, u.high + v.high, in ? im + j : 0, in ? kept : cut);
    }
    words(kept, sums); words(cut, sums + 4);
    return 0;
}
