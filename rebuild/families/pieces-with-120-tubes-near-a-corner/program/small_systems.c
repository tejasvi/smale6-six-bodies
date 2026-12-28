/* Solution with one right side and inverse of small complex matrices (at most nine rows), many at a time, in a fixed order of operations: the last digits that
   numpy 2.5.3 with its library OpenBLAS 0.3 gives. form 0: as on processors with AVX-512, form 1: as on those with AVX2. Compile with -ffp-contract=off.
   Source: the order of the operations is that of OpenBLAS 0.3.34 (BSD-3-Clause), found by comparing results number by number; no line of its code stands here. */
#include <math.h>
#include <stdint.h>
/* a * b + c with one rounding: the processor's instruction, or, on a processor without it, the exact steps (product and sums with their errors, the last but one rounded to odd),
   because the C library's own version for such processors can round a tie to the wrong side */
#if defined(__FMA__) || defined(__aarch64__) || defined(__FP_FAST_FMA)
#define mad __builtin_fma
#else
static inline double sum2(double a, double b, double *e) { const double s = a + b, t = s - a; *e = (a - (s - t)) + (b - t); return s; }
static inline double mad(double a, double b, double c)
{
    const double p = a * b, ca = 134217729. * a, cb = 134217729. * b, ah = ca - (ca - a), bh = cb - (cb - b), al = a - ah, bl = b - bh;
    if (p == 0 || c == 0 || !(fabs(p) > 0x1p-900) || !(fabs(p) < 0x1p900) || !(fabs(c) > 0x1p-900) || !(fabs(c) < 0x1p900) || !(fabs(a) < 0x1p900) || !(fabs(b) < 0x1p900)) return fma(a, b, c);
    double q = ((ah * bh - p) + ah * bl + al * bh) + al * bl, u, v, w, r;
    const double th = sum2(c, q, &u), vh = sum2(p, th, &v);
    w = sum2(u, v, &r);
    if (r != 0) { union { double d; int64_t i; } k = {w}; if (!(k.i & 1)) k.i += (r > 0) == (w > 0) ? 1 : -1; w = k.d; }
    return vh + w;
}
#endif
typedef struct { double r, i; } C;
#define N 9

/* a b, the second product rounded and the first one added to it without rounding (f = 1), or both rounded (f = 0) */
static C mul(C a, C b, int f)
{
    if (f) return (C){mad(a.r, b.r, -(a.i * b.i)), mad(a.r, b.i, a.i * b.r)};
    return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r};
}
static C reciprocal(C z, int f)
{
    double q, d;
    if (fabs(z.r) >= fabs(z.i)) { q = z.i / z.r; d = 1. / (z.r * (f ? mad(q, q, 1.) : 1. + q * q)); return (C){d, -q * d}; }
    q = z.r / z.i; d = 1. / (z.i * (f ? mad(q, q, 1.) : 1. + q * q));
    return (C){q * d, -d};
}
static void swap(C *a, C *b) { const C t = *a; *a = *b; *b = t; }

/* the triangular factors, column by column, with row exchanges */
static int factors(int n, C A[N][N], int *piv, int form)
{
    const int f = form == 0;
    for (int j = 0; j < n; j++) {
        for (int i = 0; i < j; i++) if (piv[i] != i) swap(&A[i][j], &A[piv[i]][j]);
        for (int i = 0; i + 1 < j; i++) {
            const C z = {-A[i][j].r, -A[i][j].i};
            for (int r = i + 1; r < j; r++) { const C p = mul(z, A[r][i], f); A[r][j].r += p.r; A[r][j].i += p.i; }
        }
        const int rows = n - j;
        for (int i = j; j && i < n; i++) {
            double sr = 0, si = 0;
            if (i - j < rows - rows % 4)
                for (int k = 0; k < j;) {
                    const int g = j - k >= 4 ? 4 : j - k >= 2 ? 2 : 1;
                    double rr = A[i][k].r * A[k][j].r, ir = A[i][k].i * A[k][j].r, ri = A[i][k].r * A[k][j].i, ii = A[i][k].i * A[k][j].i;
                    for (int q = k + 1; q < k + g; q++) {
                        const C z = A[i][q], w = A[q][j];
                        rr = mad(z.r, w.r, rr); ir = mad(z.i, w.r, ir); ri = mad(z.r, w.i, ri); ii = mad(z.i, w.i, ii);
                    }
                    sr += rr - ii; si += ir + ri; k += g;
                }
            else for (int k = 0; k < j; k++) { const C p = mul(A[i][k], A[k][j], f); sr += p.r; si += p.i; }
            A[i][j].r -= sr; A[i][j].i -= si;
        }
        int p = j;
        double best = -1;
        for (int i = j; i < n; i++) { const double q = fabs(A[i][j].r) + fabs(A[i][j].i); if (q > best) { best = q; p = i; } }
        piv[j] = p;
        if (A[p][j].r == 0 && A[p][j].i == 0) return 1;
        const C t = reciprocal(A[p][j], 0);
        if (p != j) for (int k = 0; k <= j; k++) swap(&A[j][k], &A[p][k]);
        for (int i = j + 1; i < n; i++) A[i][j] = mul(t, A[i][j], 0);
    }
    return 0;
}
/* c[i] minus the sum of A[i][k] c[k], left <= k < right, for a block of m = 4, 2 or 1 rows from r on */
static void block(C A[N][N], int r, int m, int left, int right, C *c, int form)
{
    C out[4];
    for (int i = r; i < r + m; i++) {
        double x, y;
        if (form || m == 4) {
            double rr = 0, ri = 0, ir = 0, ii = 0;
            for (int k = left; k < right; k++) { const C z = A[i][k], w = c[k]; rr = mad(z.r, w.r, rr); ri = mad(z.r, w.i, ri); ir = mad(z.i, w.r, ir); ii = mad(z.i, w.i, ii); }
            x = rr - ii; y = ri + ir;
        } else {
            x = y = 0;
            for (int k = left; k < right; k++) { const C z = A[i][k], w = c[k]; const double t = mad(z.i, w.i, -x), s = mad(z.r, w.i, y); x = mad(z.r, w.r, -t); y = mad(z.i, w.r, s); }
        }
        out[i - r] = (C){c[i].r - x, c[i].i - y};
    }
    for (int i = 0; i < m; i++) c[r + i] = out[i];
}
static void less(C *c, C u, C z, int f) { const C p = mul(u, z, f); c->r -= p.r; c->i -= p.i; }

static void substitute(int n, C A[N][N], const int *piv, const C *d, C *c, int form)
{
    const int f = form == 0;
    for (int i = 0; i < n; i++) if (piv[i] != i) swap(&c[i], &c[piv[i]]);
    for (int r = 0; r < n;) {
        const int m = n - r >= 4 ? 4 : n - r >= 2 ? 2 : 1;
        if (r) block(A, r, m, 0, r, c, form);
        for (int i = r; i < r + m; i++) for (int k = i + 1; k < r + m; k++) less(&c[k], c[i], A[k][i], f);
        r += m;
    }
    int done = n;
    for (int s = 0; done > 0; s++) {
        if ((s == 0 && !(n & 1)) || (s == 1 && !(n & 2))) continue;
        const int m = s == 0 ? 1 : s == 1 ? 2 : 4, r = done - m;
        if (done < n) block(A, r, m, done, n, c, form);
        for (int i = done - 1; i >= r; i--) { c[i] = mul(d[i], c[i], f); for (int k = r; k < i; k++) less(&c[k], c[i], A[k][i], f); }
        done = r;
    }
}
static int prepare(int n, const C *M, C A[N][N], int *piv, C *d, int form)
{
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[i][j] = M[i * n + j];
    if (n > N || factors(n, A, piv, form)) return 1;
    for (int i = 0; i < n; i++) d[i] = reciprocal(A[i][i], form == 0);
    return 0;
}
/* the solutions of count systems, in the place of the right sides b; 1 if a matrix is singular */
int solve_all(int count, int n, const double *M, double *b, int form)
{
    C A[N][N], d[N];
    int piv[N];
    if (n > N) return 1;
    for (int q = 0; q < count; q++) {
        if (prepare(n, (const C *)M + (long)q * n * n, A, piv, d, form)) return 1;
        substitute(n, A, piv, d, (C *)b + (long)q * n, form);
    }
    return 0;
}
int invert_all(int count, int n, const double *M, double *out, int form)
{
    C A[N][N], d[N], c[N];
    int piv[N];
    if (n > N) return 1;
    for (int q = 0; q < count; q++) {
        if (prepare(n, (const C *)M + (long)q * n * n, A, piv, d, form)) return 1;
        for (int j = 0; j < n; j++) {
            for (int i = 0; i < n; i++) c[i] = (C){i == j, 0};
            substitute(n, A, piv, d, c, form);
            for (int i = 0; i < n; i++) ((C *)out)[(long)q * n * n + i * n + j] = c[i];
        }
    }
    return 0;
}
