/* tiles.c: the numbers of tiles and seams, with the same last digits on every processor.
   form 0: the order of operations of numpy and its matrix library on processors with AVX-512, form 1: on processors with AVX2.
   cc -O2 -ffp-contract=off -shared -fPIC -o tiles.so tiles.c fixed_linear.c -lm
   Origin: the order of the operations of the least squares step is that of LAPACK 3.12 and OpenBLAS 0.3.34, that of single numbers numpy's 2.5.3. Copyright (c) 1992-2023, The
   University of Tennessee and others (LAPACK); Copyright (c) 2011-2014, The OpenBLAS Project; Copyright (c) 2005-2025, NumPy Developers. All under the BSD-3-Clause licence, whose
   texts stand once in the release. */
#include <math.h>
#include <string.h>
#include "base.h"
#include "fit.h"
#include "rows_near.h"
#include "rows_far.h"
int inverse(int cnt, int N, const double *A, double *out, int form);
void solve_one(int N, const C *A, C *b, int form);
int small_product(int n, int k, int m, const double *A, const double *B, double *out, int form);

/* numpy's power of an array goes another way on processors with AVX-512; where it differs from the C library by one unit of the last place stands in a table (sorted by s) */
static const double *odd_s;
static const signed char *odd_way;                          /* two numbers for each s: the unit for s^8 and for s^16 */
static int odd_n;
void odd_powers(const double *s, const signed char *way, int n) { odd_s = s; odd_way = way; odd_n = n; }
static double array_power(double s, int n, int form)
{
    const double p = whole(s, n);
    if (form) return p;
    int a = 0, b = odd_n;
    while (a < b) { const int m = (a + b) / 2; if (odd_s[m] < s) a = m + 1; else b = m; }
    if (a == odd_n || odd_s[a] != s) return p;
    const int w = odd_way[2 * a + (n == 16)];
    return w ? nextafter(p, w > 0 ? INFINITY : 0) : p;
}

static void equations(int far, int form, double s, double g, const C *x, C *f, C *J)
{
    if (!far) { near_powers_and_rows(s, g, x, f, J); return; }
    const double m2 = whole(s, 8), m3 = whole(s, 12) * (1 - g * whole(s, 2)), d = 1.0 / whole(s, 8), t = -1.0 / whole(s, 8);
    const double p8 = array_power(s, 8, form), p16 = array_power(s, 16, form), P[6] = {p16, p16, 1, 1, p8, p16};
    C y[6];
    memcpy(y, x, sizeof y);
    y[2] = neg(prc(1.0, x[2]));
    y[2].r *= d; y[2].i *= d;
    far_equations(m2, m3, y, f);
    far_derivatives(m2, m3, y, J);
    for (int i = 0; i < 6; i++) {
        J[6 * i + 2] = mcr(J[6 * i + 2], t);
        f[i] = mrc(P[i], f[i]);
        for (int j = 0; j < 6; j++) J[6 * i + j] = mrc(P[i], J[6 * i + j]);
    }
}

static double largest(const C *x) { double m = 0; for (int i = 0; i < 6; i++) { const double a = hypot(x[i].r, x[i].i); if (a > m) m = a; } return m; }

/* Newton steps from x; 1 when the last step is small enough */
static int newton(int far, int form, double s, double g, C *x)
{
    for (int it = 0; it < (far ? 50 : 40); it++) {
        C f[6], J[36];
        equations(far, form, s, g, x, f, J);
        for (int i = 0; i < 6; i++) f[i] = neg(f[i]);
        solve_one(6, J, f, form);
        for (int i = 0; i < 6; i++) x[i] = pcc(x[i], f[i]);
        if (largest(f) < (far ? 1e-14 : 1e-13) * (1 + largest(x))) return 1;
    }
    return 0;
}

/* second chart: from (s0, g0) to (s1, g1), in shorter steps where a step is too large */
static int follow(int form, double s0, double g0, const C *x0, double s1, double g1, C *x)
{
    double t = 0.0, h = 1.0;
    memcpy(x, x0, 6 * sizeof(C));
    while (t < 1 - 1e-15) {
        const double n = t + h < 1.0 ? t + h : 1.0;
        C y[6], d[6];
        memcpy(y, x, sizeof y);
        const int ok = newton(1, form, s0 + (s1 - s0) * n, g0 + (g1 - g0) * n, y);
        for (int i = 0; i < 6; i++) d[i] = qcc(y[i], x[i]);
        if (ok && largest(d) < 0.2 * (1 + largest(x))) { memcpy(x, y, sizeof y); t = n; h = 2 * h < 1.0 ? 2 * h : 1.0; }
        else if ((h /= 2) < 1.0 / 4096) return 0;
    }
    return 1;
}

/* ---- least squares: numpy.linalg.lstsq (zgelsd) for this one matrix, one right side at a time -------------------------------------------------------- */
static inline C mulf(C a, C b, int sky) { return sky ? (C){fma(a.r, b.r, -(a.i * b.i)), fma(a.r, b.i, a.i * b.r)} : mcc(a, b); }
static inline C conj_mul(C a, C b, int sky) { return sky ? (C){fma(a.r, b.r, a.i * b.i), fma(a.r, b.i, -(a.i * b.r))} : (C){a.r * b.r + a.i * b.i, a.r * b.i - a.i * b.r}; }

static void reflect(C *c, const C *q, int n, int sky)       /* q[0] the factor, q[1 ..] the vector behind its first entry 1 */
{
    const C tau = q[0], *v = q + 1;
    if (tau.r == 0 && tau.i == 0) return;
    while (n && v[n - 1].r == 0 && v[n - 1].i == 0) n--;
    const double a = -tau.r, b = -tau.i;
    if (!n) { c[0] = mcc((C){1.0 - tau.r, b}, c[0]); return; }
    const int m = n - n % 4, w16 = n - n % 16;
    C w = {0, 0};
    if (m) {
        double p[8] = {0};
        for (int i = 0; i < m; i++) {
            double *l = p + 4 * (i % 2);
            const C x = c[1 + i], y = v[i];
            l[0] = fma(x.r, y.r, l[0]); l[1] = fma(x.i, y.r, l[1]); l[2] = fma(x.r, y.i, l[2]); l[3] = fma(x.i, y.i, l[3]);
        }
        w = (C){(p[3] + p[0]) + (p[7] + p[4]), (p[2] - p[1]) + (p[6] - p[5])};
    }
    if (m < n) {
        C t = conj_mul(c[1 + m], v[m], sky);
        for (int i = m + 1; i < n; i++) t = pcc(t, conj_mul(c[1 + i], v[i], sky));
        w = pcc(w, t);
    }
    w = (C){w.r + c[0].r, w.i - c[0].i};
    c[0] = qcc(c[0], mcc(tau, (C){w.r, -w.i}));
    const C z = sky ? (C){fma(a, w.r, b * w.i), fma(-a, w.i, b * w.r)} : (C){a * w.r + b * w.i, -a * w.i + b * w.r};
    for (int i = 0; i < n; i++) {
        const C e = c[1 + i];
        if (i < w16) c[1 + i] = (C){fma(-z.i, v[i].i, fma(z.r, v[i].r, e.r)), fma(z.i, v[i].r, fma(z.r, v[i].i, e.i))};
        else c[1 + i] = pcc(e, mulf(z, v[i], sky));
    }
}

static void fit(const C *column, C *x, int form)            /* 25 values -> 6 coefficients */
{
    const int sky = !form;
    C c[25];
    memcpy(c, column, sizeof c);
    for (int i = 0; i < 6; i++) reflect(c + i, FIT[form].first[i], 24 - i, sky);
    for (int i = 0; i < 6; i++) reflect(c + i, FIT[form].second[i], 5 - i, sky);
    for (int h = 0; h < 2; h++) {
        double b[6], z[6];
        for (int i = 0; i < 6; i++) {
            double s = 0;
            for (int j = 0; j < 6; j++) s = fma(FIT[form].left[i][j], h ? c[j].i : c[j].r, s);
            b[i] = s * FIT[form].inverse[i];
        }
        for (int i = 0; i < 6; i++) {
            double s = 0;
            for (int j = 0; j < 6; j++) s = fma(FIT[form].right[i][j], b[j], s);
            z[i] = s * FIT[form].scale;
        }
        for (int i = 0; i < 6; i++) if (h) x[i].i = z[i]; else x[i].r = z[i];
    }
    for (int i = 4; i >= 0; i--) reflect(x + i + 1, FIT[form].third[i], 4 - i, sky);
}

static double units(double x) { return rint(x * 0x1p60) + 0.0; }

/* box: s0, s1, sigma0, sigma1; centre: the solution in the middle. out: 6 x 6 coefficients of the solution, then 6 x 6 x 6 of the inverse, complex, in units of 2^-60 */
int tile(const double *box, const C *centre, int real, int far, int form, C *out)
{
    const double sc = (box[0] + box[1]) / 2, hs = (box[1] - box[0]) / 2, gc = (box[2] + box[3]) / 2, hg = (box[3] - box[2]) / 2;
    static const double at[5] = {-1, -0.5, 0, 0.5, 1};
    C V[25][42];
    for (int k = 0; k < 25; k++) {
        const double s = sc + hs * at[k / 5], g = gc + hg * at[k % 5];
        C x[6], f[6], J[36];
        memcpy(x, centre, sizeof x);
        if (!(far ? follow(form, sc, gc, centre, s, g, x) : newton(0, form, s, g, x))) return 1;
        equations(far, form, s, g, x, f, J);
        memcpy(V[k], x, sizeof x);
        inverse(1, 6, (const double *)J, (double *)(V[k] + 6), form);
    }
    for (int j = 0; j < 42; j++) {
        C c[25], x[6];
        for (int k = 0; k < 25; k++) c[k] = V[k][j];
        fit(c, x, form);
        for (int i = 0; i < 6; i++) out[42 * i + j] = (C){units(x[i].r), real ? 0.0 : units(x[i].i)};
    }
    return 0;
}

/* the certificate at a point (s, g) of a common edge: coef = the 6 x 6 coefficients of the tile, (a, b) the point in its box, conj: start from the conjugate. out: solution and inverse */
int seam(const C *coef, double a, double b, int conj, double s, double g, int far, int form, C *out)
{
    const C v[6] = {{1, 0}, {a, 0}, {b, 0}, {a * a, 0}, {a * b, 0}, {b * b, 0}};
    C x[6], f[6], J[36], Y[36];
    small_product(1, 6, 6, (const double *)v, (const double *)coef, (double *)x, form);
    if (conj) for (int i = 0; i < 6; i++) x[i].i = -x[i].i;
    if (!newton(far, form, s, g, x)) return 1;
    equations(far, form, s, g, x, f, J);
    inverse(1, 6, (const double *)J, (double *)Y, form);
    for (int i = 0; i < 6; i++) out[i] = (C){units(x[i].r), units(x[i].i)};
    for (int i = 0; i < 36; i++) out[6 + i] = (C){units(Y[i].r), units(Y[i].i)};
    return 0;
}
