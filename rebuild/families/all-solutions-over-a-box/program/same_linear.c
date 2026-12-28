/* same_linear.c: numpy's np.linalg.solve (one right side), np.linalg.inv and products of small matrices, with the last digits of numpy 2.5.3 and its own OpenBLAS, on any processor.
   form 0 = as on processors with AVX-512 (OPENBLAS_CORETYPE=SkylakeX), form 1 = as on processors with AVX2 (Haswell).
   Linear systems and inverses up to 32 rows; products of small matrices.   cc -O2 -ffp-contract=off -shared -fPIC -o same_linear.so same_linear.c -lm
   The order of the steps is that of OpenBLAS (Copyright (c) 2011-2014, The OpenBLAS Project, licence BSD-3-Clause, text in LICENSE_OpenBLAS.txt) and of LAPACK as OpenBLAS builds it. */
#include <math.h>
#include <stddef.h>
typedef struct { double r, i; } C;

/* ------------------------------------------------------------------ complex linear systems, at most 32 rows; matrices by columns with step ld
   f = 1: the products of a sum of two are fused (form 0), f = 0: every product is rounded */
static inline double pm(double a, double b, double c, double d, int f) { return f ? fma(a, b, -(c * d)) : a * b - c * d; }
static inline double pp(double a, double b, double c, double d, int f) { return f ? fma(a, b, c * d) : a * b + c * d; }
static void axpy(int n, C d, const C *x, C *y, int f)
{
    for (int i = 0; i < n; i++) { const double u = pm(d.r, x[i].r, d.i, x[i].i, f), v = pp(d.r, x[i].i, d.i, x[i].r, f); y[i].r += u; y[i].i += v; }
}
static C reciprocal(C z, int f)
{
    double q, d;
    if (fabs(z.r) >= fabs(z.i)) { q = z.i / z.r; d = 1. / (z.r * (f ? fma(q, q, 1.) : 1. + q * q)); return (C){d, -q * d}; }
    q = z.r / z.i; d = 1. / (z.i * (f ? fma(q, q, 1.) : 1. + q * q));
    return (C){q * d, -d};
}
static void swap(C *a, C *b) { const C t = *a; *a = *b; *b = t; }

/* y -= A x; rows in fours: the columns by 4, 2, 1 with four sums side by side */
static void minus_vector(int m, int n, const C *a, int ld, const C *x, C *y, int f)
{
    const int m1 = m - m % 4;
    if (n < 1) return;
    for (int i = 0; i < m; i++) {
        C s = {0, 0};
        if (i < m1)
            for (int j = 0; j < n;) {
                const int g = n - j >= 4 ? 4 : n - j >= 2 ? 2 : 1;
                const C z = a[i + j * ld];
                double rr = z.r * x[j].r, ir = z.i * x[j].r, ri = z.r * x[j].i, ii = z.i * x[j].i;
                for (int k = j + 1; k < j + g; k++) { const C w = a[i + k * ld]; rr = fma(w.r, x[k].r, rr); ir = fma(w.i, x[k].r, ir); ri = fma(w.r, x[k].i, ri); ii = fma(w.i, x[k].i, ii); }
                s.r += rr - ii; s.i += ir + ri; j += g;
            }
        else for (int j = 0; j < n; j++) { const C z = a[i + j * ld]; s.r += pm(z.r, x[j].r, z.i, x[j].i, f); s.i += pp(z.r, x[j].i, z.i, x[j].r, f); }
        y[i].r -= s.r; y[i].i -= s.i;
    }
}
/* c -= sum over k of a(., k) b(k) for a block of M = 4, 2 or 1 rows; wide: one of four and more columns done together */
static void minus_block(int M, int K, const C *a, int ld, const C *b, C *c, int form, int wide)
{
    for (int i = 0; i < M; i++) {
        double pr = 0, pi = 0;
        if (form && M == 4 && wide)
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; pr = fma(-z.i, b[k].i, fma(z.r, b[k].r, pr)); pi = fma(z.r, b[k].i, fma(z.i, b[k].r, pi)); }
        else if (form || M == 4) {
            double rr = 0, ri = 0, ir = 0, ii = 0;
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; rr = fma(z.r, b[k].r, rr); ri = fma(z.r, b[k].i, ri); ir = fma(z.i, b[k].r, ir); ii = fma(z.i, b[k].i, ii); }
            pr = rr - ii; pi = ri + ir;
        } else
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; const double t = fma(z.i, b[k].i, -pr), s = fma(z.r, b[k].i, pi); pr = fma(z.r, b[k].r, -t); pi = fma(z.i, b[k].r, s); }
        c[i].r -= pr; c[i].i -= pi;
    }
}
static void minus_scaled(const C u, const C z, C *c, int f) { const double p = pm(u.r, z.r, u.i, z.i, f), q = pp(u.r, z.i, u.i, z.r, f); c->r -= p; c->i -= q; }

/* elimination with row exchanges, column by column */
static void eliminate(int m, int n, C *a, int ld, int *piv, int form)
{
    for (int j = 0; j < n; j++) {
        C *b = a + j * ld;
        const int len = j < m ? j : m;
        for (int i = 0; i < len; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
        for (int i = 0; i < len - 1; i++) axpy(len - i - 1, (C){-b[i].r, -b[i].i}, a + i + 1 + i * ld, b + i + 1, !form);
        if (j >= m) continue;
        minus_vector(m - j, j, a + j, ld, b, b + j, !form);
        int p = j;
        double best = -1;
        for (int i = j; i < m; i++) { const double q = fabs(b[i].r) + fabs(b[i].i); if (q > best) { best = q; p = i; } }
        piv[j] = p;
        if (b[p].r == 0 && b[p].i == 0) continue;
        const C t = reciprocal(b[p], 0);
        if (p != j) for (int k = 0; k <= j; k++) swap(a + j + k * ld, a + p + k * ld);
        for (int i = j + 1; i < m; i++) { const double u = t.r * b[i].r - t.i * b[i].i, v = t.r * b[i].i + t.i * b[i].r; b[i].r = u; b[i].i = v; }
    }
}
/* one right side under the lower triangle with ones on the diagonal */
static void lower(int m, const C *a, int ld, C *c, int form)
{
    for (int r = 0; r < m;) {
        const int M = m - r >= 4 ? 4 : m - r >= 2 ? 2 : 1;
        if (r) minus_block(M, r, a + r, ld, c, c + r, form, 0);
        for (int i = r; i < r + M; i++) for (int k = i + 1; k < r + M; k++) minus_scaled(c[i], a[k + i * ld], c + k, !form);
        r += M;
    }
}
/* one right side under the upper triangle; d: reciprocals of the diagonal */
static void upper(int m, const C *a, int ld, const C *d, C *c, int form)
{
    int done = m;
    for (int s = 0; done > 0; s++) {
        if ((s == 0 && !(m & 1)) || (s == 1 && !(m & 2))) continue;
        const int M = s == 0 ? 1 : s == 1 ? 2 : 4, r = done - M;
        if (done < m) minus_block(M, m - done, a + r + done * ld, ld, c + done, c + r, form, 0);
        for (int i = done - 1; i >= r; i--) {
            c[i] = (C){pm(d[i].r, c[i].r, d[i].i, c[i].i, !form), pp(d[i].r, c[i].i, d[i].i, c[i].r, !form)};
            for (int k = r; k < i; k++) minus_scaled(c[i], a[k + i * ld], c + k, !form);
        }
        done = r;
    }
}
/* elimination in blocks of columns for ten and more rows */
static void factors(int m, int n, C *a, int ld, int *piv, int form)
{
    const int mn = m < n ? m : n, bl = (mn / 2 + 1) / 2 * 2;
    if (bl <= 4) { eliminate(m, n, a, ld, piv, form); return; }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl, q = n - j - jb, wide = q > 0 ? q / 6 * 6 + (q % 6 >= 4 ? 4 : 0) : 0;
        factors(m - j, jb, a + j + j * ld, ld, piv + j, form);
        for (int i = j; i < j + jb; i++) piv[i] += j;
        for (int k = j + jb; k < n; k++) {
            C *c = a + k * ld;
            for (int i = j; i < j + jb; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
            lower(jb, a + j + j * ld, ld, c + j, form);
            for (int r = j + jb; r < m;) { const int M = m - r >= 4 ? 4 : m - r >= 2 ? 2 : 1; minus_block(M, jb, a + r + j * ld, ld, c + j, c + r, form, k - j - jb < wide); r += M; }
        }
    }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl;
        for (int k = j; k < j + jb; k++) for (int i = j + jb; i < mn; i++) if (piv[i] != i) swap(a + k * ld + i, a + k * ld + piv[i]);
    }
}
/* inverses of cnt matrices of N rows, stored by rows */
int inverse(int cnt, int N, const double *A, double *out, int form)
{
    C a[1024], c[32], d[32];
    int piv[32];
    if (N > 32) return 1;
    for (int q = 0; q < cnt; q++) {
        const C *s = (const C *)A + (size_t)q * N * N;
        C *o = (C *)out + (size_t)q * N * N;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = s[i * N + j];
        factors(N, N, a, N, piv, form);
        for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
        for (int j = 0; j < N; j++) {
            for (int i = 0; i < N; i++) c[i] = (C){i == j, 0};
            for (int i = 0; i < N; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
            lower(N, a, N, c, form);
            upper(N, a, N, d, c, form);
            for (int i = 0; i < N; i++) o[i * N + j] = c[i];
        }
    }
    return 0;
}
/* A x = b with one right side: x in place of b */
void solve_one(int N, const C *A, C *b, int form)
{
    C a[1024], d[32];
    int piv[32];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    factors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
    for (int i = 0; i < N; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
    lower(N, a, N, b, form);
    upper(N, a, N, d, b, form);
}

/* ------------------------------------------------------------------ one real linear system, at most 32 rows */
static inline double ma(double a, double b, double c, int f) { return f ? fma(a, b, c) : c + a * b; }
static void rswap(double *a, double *b) { const double t = *a; *a = *b; *b = t; }
static void rminus_vector(int m, int n, const double *a, int ld, const double *x, double *y, int form)
{
    if (n < 1) return;
    for (int i = 0; i < m; i++) {
        const double *r = a + i;
        if (i < (m & -4)) {
            double v = y[i];
            int j = 0;
            for (; j + 4 <= n; j += 4)
                if (form) { const double t = fma(r[(j + 2) * ld], x[j + 2], r[j * ld] * x[j]), u = fma(r[(j + 3) * ld], x[j + 3], r[(j + 1) * ld] * x[j + 1]); v = v - (t + u); }
                else v = v - fma(r[(j + 3) * ld], x[j + 3], fma(r[(j + 2) * ld], x[j + 2], fma(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1])));
            if ((n - j) & 2) {
                v = v - (form ? r[j * ld] * x[j] + r[(j + 1) * ld] * x[j + 1] : fma(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1]));
                j += 2;
            }
            if ((n - j) & 1) v = v + r[j * ld] * -x[j];
            y[i] = v;
        } else {
            double t = 0;
            for (int j = 0; j < n; j++) t = ma(r[j * ld], x[j], t, !form);
            y[i] = y[i] - t;
        }
    }
}
static double rdot(int n, const double *x, int ld, const double *y, int f)
{
    double t = 0, u = 0;
    int i = 0;
    for (; i < (n & -4); i += 4) { t += pp(y[i], x[i * ld], y[i + 2], x[(i + 2) * ld], f); u += pp(y[i + 1], x[(i + 1) * ld], y[i + 3], x[(i + 3) * ld], f); }
    for (; i < n; i++) t = ma(y[i], x[i * ld], t, f);
    return t + u;
}
static void raxpy(int n, double a, const double *x, double *y, int f) { for (int i = 0; i < n; i++) y[i] = ma(a, x[i], y[i], f || i < (n & -16)); }
static void reliminate(int m, int n, double *a, int ld, int *piv, int form)
{
    for (int j = 0; j < n; j++) {
        double *b = a + j * ld;
        const int len = j < m ? j : m;
        for (int i = 0; i < len; i++) if (piv[i] != i) rswap(b + i, b + piv[i]);
        for (int i = 1; i < len; i++) b[i] -= rdot(i, a + i, ld, b, !form);
        if (j >= m) continue;
        rminus_vector(m - j, j, a + j, ld, b, b + j, form);
        int p = j;
        double best = -1;
        for (int i = j; i < m; i++) if (fabs(b[i]) > best) { best = fabs(b[i]); p = i; }
        piv[j] = p;
        if (b[p] == 0) continue;
        const double t = 1. / b[p];
        if (p != j) for (int k = 0; k <= j; k++) rswap(a + j + k * ld, a + p + k * ld);
        for (int i = j + 1; i < m; i++) b[i] *= t;
    }
}
static void rfactors(int m, int n, double *a, int ld, int *piv, int form)
{
    const int mn = m < n ? m : n, un = form ? 8 : 2, bl = (mn / 2 + un - 1) / un * un;
    if (bl <= un * 2) { reliminate(m, n, a, ld, piv, form); return; }
    for (int j = 0; j < mn; j += bl) {                                     /* only form 0 comes here for at most 32 rows */
        const int jb = mn - j < bl ? mn - j : bl, left = m - j - jb;
        const double *l = a + j + j * ld;
        rfactors(m - j, jb, a + j + j * ld, ld, piv + j, form);
        for (int i = j; i < j + jb; i++) piv[i] += j;
        for (int k = j + jb; k < n; k++) {
            double *c = a + k * ld, *d = c + j;
            const int wide = k - j - jb < (n - j - jb) / 12 * 12;
            for (int i = j; i < j + jb; i++) if (piv[i] != i) rswap(c + i, c + piv[i]);
            for (int r = 0, M; r < jb; r += M) {
                for (M = 16; M > jb - r;) M >>= 1;
                for (int i = r; r && i < r + M; i++) { double s = 0; for (int q = 0; q < r; q++) s = fma(l[i + q * ld], d[q], s); d[i] = d[i] - s; }
                for (int i = r; i < r + M; i++) for (int q = i + 1; q < r + M; q++) d[q] = fma(-d[i], l[q + i * ld], d[q]);
            }
            for (int i = j + jb; i < m; i++) {                             /* twelve columns together: a block of four rows has 2 sums side by side, a block of two rows 4 */
                int r = i - j - jb - (left & ~15), step = 1, q = 0;
                double s[4] = {0, 0, 0, 0}, v = 0;
                if (wide && r >= 0) { if (left & 8) r -= 8; if (r >= 0 && left & 4) { if (r < 4) step = 2; r -= 4; } if (step == 1 && r >= 0 && left & 2 && r < 2) step = 4; }
                if (step > 1) { for (; q + step <= jb; q += step) for (int z = 0; z < step; z++) s[z] = fma(a[i + (j + q + z) * ld], d[q + z], s[z]); v = step == 2 ? s[0] + s[1] : (s[0] + s[1]) + (s[2] + s[3]); }
                for (; q < jb; q++) v = fma(a[i + (j + q) * ld], d[q], v);
                c[i] = c[i] - v;
            }
        }
    }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl;
        for (int k = j; k < j + jb; k++) for (int i = j + jb; i < mn; i++) if (piv[i] != i) rswap(a + k * ld + i, a + k * ld + piv[i]);
    }
}
int solution(int N, const double *A, double *b, int form)
{
    double a[1024];
    int piv[32];
    if (N > 32) return 1;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    rfactors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) if (piv[i] != i) rswap(b + i, b + piv[i]);
    for (int i = 0; i < N - 1; i++) raxpy(N - i - 1, -b[i], a + i + 1 + i * N, b + i + 1, !form);
    for (int i = N - 1; i >= 0; i--) { b[i] /= a[i + i * N]; raxpy(i, -b[i], a + i * N, b, !form); }
    return 0;
}

/* ------------------------------------------------------------------ products of small complex matrices */
/* one complex product as the library's C code forms it (f: with fused steps) */
static inline C mul(C a, C b, int f)
{
    C z;
    if (f) { z.r = fma(a.r, b.r, -(a.i * b.i)); z.i = fma(a.r, b.i, a.i * b.r); }
    else { const double p = a.r * b.r, q = a.i * b.i, s = a.r * b.i, t = a.i * b.r; z.r = p - q; z.i = s + t; }
    return z;
}

/* sum of a[t] b[t], t = 0 .. k - 1.  kind 0: four separate sums; 1: alternating fused steps, real part of b first; 2: imaginary part first */
static C chain(int k, const C *a, int sa, const C *b, int sb, int kind)
{
    C z;
    if (kind == 0) {
        double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
        for (int t = 1; t < k; t++) {
            const C x = a[t * sa], y = b[t * sb];
            p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); s = fma(x.r, y.i, s);
        }
        z.r = p - q; z.i = r + s;
        return z;
    }
    double c = 0.0, d = 0.0;
    for (int t = 0; t < k; t++) {
        const C x = a[t * sa], y = b[t * sb];
        if (kind == 1) { c = fma(x.i, y.i, -fma(x.r, y.r, -c)); d = fma(x.r, y.i, fma(x.i, y.r, d)); }
        else { c = fma(x.r, y.r, -fma(x.i, y.i, -c)); d = fma(x.i, y.r, fma(x.r, y.i, d)); }
    }
    z.r = kind == 1 ? -c : c; z.i = d;
    return z;
}

/* row of a matrix times a column */
static C row_column(int k, const C *a, const C *x, int f)
{
    const int m = k & -4;
    double p[2][2] = {{0, 0}, {0, 0}}, q[2][2] = {{0, 0}, {0, 0}};
    for (int t = 0; t < m; t++) {
        const int l = t & 1;
        p[l][0] = fma(a[t].r, x[t].r, p[l][0]); p[l][1] = fma(a[t].i, x[t].r, p[l][1]);
        q[l][0] = fma(a[t].i, x[t].i, q[l][0]); q[l][1] = fma(a[t].r, x[t].i, q[l][1]);
    }
    C z = {(p[0][0] - q[0][0]) + (p[1][0] - q[1][0]), (p[0][1] + q[0][1]) + (p[1][1] + q[1][1])};
    if (m < k) {
        C u = mul(a[m], x[m], f);
        for (int t = m + 1; t < k; t++) { const C w = mul(a[t], x[t], f); u.r += w.r; u.i += w.i; }
        if (m) { z.r += u.r; z.i += u.i; } else z = u;
    }
    return z;
}

/* a row x times column j of a matrix with m columns */
static C row_matrix(int k, int m, const C *x, const C *b, int j, int f)
{
    C z = {0, 0};
    if (j < (m & -4)) {
        for (int s = 0; s < k; ) {
            const int g = k - s >= 4 ? 4 : k - s >= 2 ? 2 : 1;
            const C u = chain(g, b + s * m + j, m, x + s, 1, 0);
            z.r += u.r; z.i += u.i; s += g;
        }
    } else
        for (int s = 0; s < k; s++) { const C u = mul(b[s * m + j], x[s], f); z.r += u.r; z.i += u.i; }
    return z;
}

/* x @ y for two vectors: blocks of 8 entries in four registers of two entries, then the rest one after the other */
static C vectors(int k, const C *x, const C *y, int f)
{
    const int m = k & -8;
    double v[8][4] = {{0}}, s[4];
    for (int t = 0; t < m; t++) {
        double *r = v[t & 7];
        r[0] = fma(x[t].r, y[t].r, r[0]); r[1] = fma(x[t].i, y[t].i, r[1]); r[2] = fma(x[t].r, y[t].i, r[2]); r[3] = fma(x[t].i, y[t].r, r[3]);
    }
    for (int q = 0; q < 4; q++)
        s[q] = ((v[0][q] + v[2][q]) + (v[4][q] + v[6][q])) + ((v[1][q] + v[3][q]) + (v[5][q] + v[7][q]));
    for (int t = m; t < k; t++) {
        if (f) { s[0] = fma(x[t].r, y[t].r, s[0]); s[1] = fma(x[t].i, y[t].i, s[1]); s[2] = fma(x[t].r, y[t].i, s[2]); s[3] = fma(x[t].i, y[t].r, s[3]); }
        else { const double a = x[t].r * y[t].r, b = x[t].i * y[t].i, c = x[t].r * y[t].i, d = x[t].i * y[t].r; s[0] += a; s[1] += b; s[2] += c; s[3] += d; }
    }
    const C z = {s[0] - s[1], s[2] + s[3]};
    return z;
}

/* x @ y where one of the two does not lie densely in memory: one after the other */
int strided_dot(int k, const double *x, const double *y, double *out, int form)
{
    const C *a = (const C *)x, *b = (const C *)y;
    double s[4] = {0, 0, 0, 0};
    for (int t = 0; t < k; t++) {
        if (form == 0) { s[0] = fma(a[t].r, b[t].r, s[0]); s[1] = fma(a[t].i, b[t].i, s[1]); s[2] = fma(a[t].r, b[t].i, s[2]); s[3] = fma(a[t].i, b[t].r, s[3]); }
        else { const double p = a[t].r * b[t].r, q = a[t].i * b[t].i, u = a[t].r * b[t].i, w = a[t].i * b[t].r; s[0] += p; s[1] += q; s[2] += u; s[3] += w; }
    }
    out[0] = s[0] - s[1]; out[1] = s[2] + s[3];
    return 0;
}

int small_product(int n, int k, int m, const double *A, const double *B, double *out, int form)
{
    const C *a = (const C *)A, *b = (const C *)B;
    C *o = (C *)out;
    const int f = form == 0;
    if (n < 1 || k < 1 || m < 1) return 1;
    if (n == 1 && m == 1) { o[0] = vectors(k, a, b, f); return 0; }
    if (k == 1) {                                     /* numpy's own loop */
        for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) { const C z = mul(a[i], b[j], 0); o[i * m + j].r = 0.0 + z.r; o[i * m + j].i = 0.0 + z.i; }
        return 0;
    }
    if (n == 1) { for (int j = 0; j < m; j++) o[j] = row_matrix(k, m, a, b, j, f); return 0; }
    if (m == 1) { for (int i = 0; i < n; i++) o[i] = row_column(k, a + i * k, b, f); return 0; }
    for (int i = 0; i < n; ) {                        /* rows of A in groups of 6, then 2, then 1 */
        const int g = n - i >= 6 ? 6 : n - i >= 2 ? 2 : 1;
        for (int j = 0; j < m; j++) {
            const int four = j < (m & -4), kind = f ? (four ? 0 : 2) : (four && g >= 4 ? 1 : 0);
            for (int h = i; h < i + g; h++) o[h * m + j] = chain(k, b + j, m, a + h * k, 1, kind);
        }
        i += g;
    }
    return 0;
}

/* ------------------------------------------------------------------ o = a b for real matrices (n x k times k x m, by rows), as the kernel SkylakeX adds it up where one factor lies by columns, for small sizes
   (n k m up to 1,000,000): every number is one chain of fused steps */
void real_product(int n, int k, int m, const double *a, const double *b, double *o)
{
    for (int i = 0; i < n; i++)
        for (int j = 0; j < m; j++) {
            double s = 0;
            for (int l = 0; l < k; l++)
                s = fma(a[i * k + l], b[l * m + j], s);
            o[i * m + j] = s;
        }
}

/* ------------------------------------------------------------------ x ** k for positive x and k = 3 .. 12, rounded exactly (nearest, even): the whole number of 53 bits below x is multiplied out */
#include <stdint.h>
void exact_power(long n, const double *x, int k, double *o)
{
    for (long i = 0; i < n; i++) {
        uint64_t a[11] = {0};
        int e, len = 1, b, s;
        if (!(x[i] > 0) || !isfinite(x[i])) {
            o[i] = pow(x[i], k);
            continue;
        }
        uint64_t m = (uint64_t)ldexp(frexp(x[i], &e), 53), q;
        e = (e - 53) * k;                                                /* x ** k = m ** k  2 ** e */
        a[0] = m;
        for (int j = 1; j < k; j++) {
            unsigned __int128 c = 0;
            for (int l = 0; l < len || c; l++) {
                c += (unsigned __int128)a[l] * m;
                a[l] = (uint64_t)c;
                c >>= 64;
                if (l >= len)
                    len = l + 1;
            }
        }
        b = 64 * len - __builtin_clzll(a[len - 1]);                      /* number of its bits */
        s = b - 53;                                                      /* s of them go; k >= 3, so s > 0 */
        q = a[s / 64] >> (s % 64);
        if (s % 64 && s / 64 + 1 < len)
            q |= a[s / 64 + 1] << (64 - s % 64);
        q &= ((uint64_t)1 << 53) - 1;
        int half = (int)(a[(s - 1) / 64] >> ((s - 1) % 64) & 1), rest = 0;
        for (int l = 0; l < (s - 1) / 64; l++)
            rest |= a[l] != 0;
        rest |= (a[(s - 1) / 64] & (((uint64_t)1 << ((s - 1) % 64)) - 1)) != 0;
        q += half && (rest || (q & 1));
        o[i] = ldexp((double)q, e + s);
    }
}
