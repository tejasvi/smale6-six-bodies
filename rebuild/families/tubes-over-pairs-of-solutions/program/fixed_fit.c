/* fixed_fit.c: two least squares fits, a real product and a real norm with the last digits of numpy 2.5.3 and its own OpenBLAS on a processor with AVX-512, on any x86-64 processor.
   numpy calls LAPACK's zgelsd: QR by reflections, bidiagonal form, singular values. The steps below are the same, in the same order, with the same fused operations.
   digits.sh compiles this file together with fixed_linear_v5.c.
   Origin of the order of the operations: LAPACK 3.12 and OpenBLAS 0.3.34. Copyright (c) 1992-2023 The University of Tennessee and The University of Tennessee Research Foundation;
   Copyright (c) 2000-2023 The University of California Berkeley; Copyright (c) 2006-2023 The University of Colorado Denver; Copyright (c) 2011-2014, The OpenBLAS Project. All rights reserved.
   All are under the BSD-3-Clause licence, whose texts stand once in the release. */
#include <math.h>
#include "fit_table.h"
typedef struct { double r, i; } C;

/* sum of conj(c[k]) v[k]: rows in fours with two pairs of sums, the last rows (at most three) one by one */
static C against(int m, const C *c, const C *v, int s)
{
    const int e = m & -4;
    double rr[2] = {0, 0}, ir[2] = {0, 0}, ri[2] = {0, 0}, ii[2] = {0, 0};
    for (int k = 0; k < e; k++) {
        const C a = c[k], x = v[k * s];
        const int l = k & 1;
        rr[l] = fma(a.r, x.r, rr[l]); ir[l] = fma(a.i, x.r, ir[l]); ri[l] = fma(a.r, x.i, ri[l]); ii[l] = fma(a.i, x.i, ii[l]);
    }
    C z = {(ii[0] + rr[0]) + (ii[1] + rr[1]), (ri[0] - ir[0]) + (ri[1] - ir[1])};
    if (e < m) {
        C u = {0, 0};
        for (int k = e; k < m; k++) {
            const C a = c[k], x = v[k * s];
            const double p = fma(a.r, x.r, a.i * x.i), q = fma(a.r, x.i, -(a.i * x.r));
            if (k == e) { u.r = p; u.i = q; } else { u.r += p; u.i += q; }
        }
        z.r += u.r; z.i += u.i;
    }
    return z;
}
/* y += d x */
static void add(int m, C d, const C *x, int s, C *y)
{
    const int e = m & -16;
    for (int k = 0; k < m; k++) {
        const C a = x[k * s];
        if (k < e) { y[k].r = fma(-d.i, a.i, fma(d.r, a.r, y[k].r)); y[k].i = fma(d.i, a.r, fma(d.r, a.i, y[k].i)); }
        else { y[k].r += fma(d.r, a.r, -(d.i * a.i)); y[k].i += fma(d.r, a.i, d.i * a.r); }
    }
}
static void scale(int m, C a, C *x, int s)
{
    if (a.r == 1 && a.i == 0) return;
    for (int k = 0; k < m; k++) { C *z = x + k * s; const double p = a.r * z->r - a.i * z->i, q = a.r * z->i + a.i * z->r; z->r = p; z->i = q; }
}
/* n columns c of m rows, each less t v (v* c); v[0] counts as 1 */
static void reflect(int m, int n, const C *v, int s, C t, C *c, int ld)
{
    if (t.r == 0 && t.i == 0) return;
    while (m > 1 && v[(m - 1) * s].r == 0 && v[(m - 1) * s].i == 0) m--;
    for (; n > 0; n--) { int k = 0; while (k < m && c[(n - 1) * ld + k].r == 0 && c[(n - 1) * ld + k].i == 0) k++; if (k < m) break; }
    if (m == 1) { scale(n, (C){1 - t.r, -t.i}, c, ld); return; }
    for (int j = 0; j < n; j++) {
        C *b = c + j * ld, w = against(m - 1, b + 1, v + s, s);
        w.r += b->r; w.i -= b->i;
        b->r -= t.r * w.r + t.i * w.i; b->i -= t.i * w.r - t.r * w.i;
        const C d = {fma(-t.r, w.r, -t.i * w.i), fma(t.r, w.i, -t.i * w.r)};
        add(m - 1, d, v + s, s, b + 1);
    }
}
/* the norm of a complex vector, with the 64 bit numbers of the x87 unit */
static double norm(int n, const C *x, int s)
{
    long double q[4] = {0, 0, 0, 0};
    for (int k = 0; k < n; k++) {
        const int l = k < (n & -4) ? 2 * (k & 1) : 0;
        const long double a = x[k * s].r, b = x[k * s].i;
        q[l] += a * a; q[l + 1] += b * b;
    }
    return n > 0 ? (double)sqrtl(((q[2] + q[0]) + q[1]) + q[3]) : 0;
}
/* the reflection that takes (alpha, x) to (beta, 0) */
static void reflection(int n, C *alpha, C *x, int s, C *t)
{
    const double q = norm(n - 1, x, s), a = alpha->r, b = alpha->i;
    if (q == 0 && b == 0) { *t = (C){0, 0}; return; }
    const double w = fmax(fmax(fabs(a), fabs(b)), q), A = fabs(a) / w, B = fabs(b) / w, Q = q / w, beta = -copysign(w * sqrt((A * A + B * B) + Q * Q), a);
    *t = (C){(beta - a) / beta, -b / beta};
    const double c = a - beta, r = b / c, u = 1 / (c + b * r);
    scale(n - 1, (C){u, r != 0 ? -r * u : 0}, x, s);
    *alpha = (C){beta, 0};
}
/* singular values of (f, g; 0, h) */
static void two(double f, double g, double h, double *lo, double *hi, double *snr, double *csr, double *snl, double *csl)
{
    double ft = f, fa = fabs(f), ht = h, ha = fabs(h), clt, crt, slt, srt;
    int big = 1, tiny = 1;
    const int turn = ha > fa;
    if (turn) { double z = ft; ft = ht; ht = z; z = fa; fa = ha; ha = z; big = 3; }
    const double gt = g, ga = fabs(g);
    if (ga == 0) { *lo = ha; *hi = fa; clt = crt = 1; slt = srt = 0; }
    else {
        if (ga > fa) { big = 2; if (fa / ga < 0x1p-53) { tiny = 0; *hi = ga; *lo = ha > 1 ? fa / (ga / ha) : (fa / ga) * ha; clt = 1; slt = ht / gt; srt = 1; crt = ft / gt; } }
        if (tiny) {
            const double d = fa - ha, m = gt / ft, mm = m * m;
            double l = d == fa ? 1 : d / fa, t = 2 - l;
            const double tt = t * t, s = sqrt(tt + mm), r = l == 0 ? fabs(m) : sqrt(l * l + mm), a = 0.5 * (s + r);
            *lo = ha / a; *hi = fa * a;
            if (mm == 0) t = l == 0 ? copysign(2, ft) * copysign(1, gt) : gt / copysign(d, ft) + m / t;
            else t = (m / (s + t) + m / (r + l)) * (1 + a);
            l = sqrt(t * t + 4);
            crt = 2 / l; srt = t / l; clt = (crt + srt * m) / a; slt = (ht / ft) * srt / a;
        }
    }
    if (turn) { *csl = srt; *snl = crt; *csr = slt; *snr = clt; } else { *csl = clt; *snl = slt; *csr = crt; *snr = srt; }
    const double z = big == 1 ? copysign(1, *csr) * copysign(1, *csl) * copysign(1, f) : big == 2 ? copysign(1, *snr) * copysign(1, *csl) * copysign(1, g) : copysign(1, *snr) * copysign(1, *snl) * copysign(1, h);
    *hi = copysign(*hi, z); *lo = copysign(*lo, z * copysign(1, f) * copysign(1, h));
}
/* b := T' b, T real with n columns of n numbers, for the real and the imaginary parts */
static void turn_by(int n, const double *T, C *b)
{
    C o[6];
    for (int i = 0; i < n; i++) {
        double p = 0, q = 0;
        for (int k = 0; k < n; k++) { p = fma(T[i * n + k], b[k].r, p); q = fma(T[i * n + k], b[k].i, q); }
        o[i] = (C){p, q};
    }
    for (int i = 0; i < n; i++) b[i] = o[i];
}
static void times(int n, double f, C *b) { for (int i = 0; i < n; i++) { b[i].r *= f; b[i].i *= f; } }

/* least squares for the fixed matrix (1, u, v, u u, u v, v v), u and v = -1, -1/2, 0, 1/2, 1 (v runs first): 25 values in b, the 6 coefficients in x */
void fit_quadratic(const C *values, C *x)
{
    C b[25], v[25];
    for (int k = 0; k < 25; k++) b[k] = values[k];
    for (int j = 0; j < 6; j++) { for (int k = j; k < 25; k++) v[k] = (C){V1[25 * j + k], 0}; reflect(25 - j, 1, v + j, 1, (C){T1[j], 0}, b + j, 25); }
    for (int j = 0; j < 6; j++) { for (int k = j; k < 6; k++) v[k] = (C){V2[6 * j + k], 0}; reflect(6 - j, 1, v + j, 1, (C){T2[j], 0}, b + j, 25); }
    turn_by(6, U6, b);
    for (int k = 0; k < 6; k++) times(1, 1 / S6[k], b + k);
    turn_by(6, W6, b);
    times(6, 1 / G6, b);
    for (int j = 4; j >= 0; j--) { for (int k = j; k < 5; k++) v[k] = (C){V3[5 * j + k], 0}; reflect(5 - j, 1, v + j, 1, (C){T3[j], 0}, b + 1 + j, 25); }
    for (int k = 0; k < 6; k++) x[k] = b[k];
}
/* least squares A X = B with 2 columns in A and n in B, m rows (3 to 25), both stored by rows; X: 2 x n by rows. 1: outside of what is written here */
int fit_two(int m, int n, const C *A, const C *B, C *X)
{
    C a[50], b[25 * 16], t[2], p, q;
    double big = 0, d[2], e, U[4], V[4];
    if (m < 4 || m > 25 || n > 16) return 1;
    for (int k = 0; k < m; k++) { for (int j = 0; j < 2; j++) a[j * m + k] = A[2 * k + j]; for (int j = 0; j < n; j++) b[j * m + k] = B[n * k + j]; }
    for (int k = 0; k < 2 * m; k++) big = fmax(big, fmax(fabs(a[k].r), fabs(a[k].i)));
    if (!(big > 1e-200 && big < 1e200)) return 1;
    reflection(m, a, a + 1, 1, t);
    reflect(m, 1, a, 1, (C){t[0].r, -t[0].i}, a + m, m);
    reflection(m - 1, a + m + 1, a + m + 2, 1, t + 1);
    reflect(m, n, a, 1, (C){t[0].r, -t[0].i}, b, m);
    reflect(m - 1, n, a + m + 1, 1, (C){t[1].r, -t[1].i}, b + 1, m);
    /* the triangle (a0, a1; 0, a2) becomes real */
    C r = {a[m].r, -a[m].i}, z = a[m + 1];
    d[0] = a[0].r;
    reflection(1, &r, 0, 1, &p);
    e = r.r;
    if (p.r != 0 || p.i != 0) scale(1, (C){1 - p.r, -p.i}, &z, 1);
    reflection(1, &z, 0, 1, &q);
    d[1] = z.r;
    if (q.r != 0 || q.i != 0) reflect(1, n, &z, 1, (C){q.r, -q.i}, b + 1, m);
    /* its singular values, the smaller one first */
    const double g = fmax(fmax(fabs(d[1]), fabs(d[0])), fabs(e)), f = 1 / g;
    d[0] *= f; d[1] *= f; e *= f;
    double low = fabs(d[0]);
    low = fmin(low, fabs(d[1]) * (low / (low + fabs(e)))) / sqrt(2);
    if (fabs(e) <= pow(0x1p-53, -0.125) * 0x1p-53 * low) { U[0] = U[3] = V[0] = V[3] = 1; U[1] = U[2] = V[1] = V[2] = 0; }
    else {
        double lo, hi, snr, csr, snl, csl;
        two(d[0], e, d[1], &lo, &hi, &snr, &csr, &snl, &csl);
        d[0] = hi; d[1] = lo; V[0] = csr; V[2] = snr; V[1] = -snr; V[3] = csr; U[0] = csl; U[1] = snl; U[2] = -snl; U[3] = csl;
    }
    for (int i = 0; i < 2; i++) if (d[i] < 0) { d[i] = -d[i]; V[i] = -V[i]; V[2 + i] = -V[2 + i]; }
    if (d[1] < d[0]) { double s = d[0]; d[0] = d[1]; d[1] = s; for (int i = 0; i < 2; i++) { s = U[i]; U[i] = U[2 + i]; U[2 + i] = s; s = V[2 * i]; V[2 * i] = V[2 * i + 1]; V[2 * i + 1] = s; } }
    for (int j = 0; j < n; j++) {
        C *c = b + j * m;
        turn_by(2, U, c);
        times(1, 1 / d[0], c); times(1, 1 / d[1], c + 1);
        turn_by(2, V, c);
        times(2, f, c);
    }
    if (p.r != 0 || p.i != 0) reflect(1, n, &z, 1, p, b + 1, m);
    for (int j = 0; j < n; j++) { X[j] = b[j * m]; X[n + j] = b[j * m + 1]; }
    return 0;
}
/* w = M v for a real 7 x 7 matrix (by rows) */
void product_seven(const double *M, const double *v, double *w)
{
    for (int i = 0; i < 7; i++, M += 7) {
        const double s = (M[0] * v[0] + M[2] * v[2]) + (M[1] * v[1] + M[3] * v[3]);
        w[i] = s + fma(M[6], v[6], fma(M[4], v[4], M[5] * v[5]));
    }
}
double norm_seven(const double *v) { double s = 0; for (int k = 0; k < 7; k++) s = fma(v[k], v[k], s); return sqrt(s); }
