/* fixed.c: THE DOUBLE-PRECISION ARITHMETIC OF THE RECORDS, every step in a fixed order, so that the digits depend neither on the processor nor on a library.
   The records were searched with numpy, whose matrix library has one form for processors with AVX-512 (form 0) and one for processors with AVX2 (form 1); both orders of the
   operations stand here.  mad() is the fused multiply-add: a * b + c with one rounding, the same on every machine.  Compile WITHOUT contraction of a * b + c:
   cc -O3 -ffp-contract=off -march=native -shared -fPIC -o fixed_c.so fixed.c -lm      (-march=native: speed, not digits)
   A system: N equations in N <= 7 complex unknowns z over K = 3 real parameters p, as a list of n steps (op, a, b, constant kr + i ki); rows: the steps that hold the equations.
   newton    a solution near z                      record    slopes, inverse of the derivative and its derivatives, and the branch to order three at a solution
   solution  one linear system in real numbers
   Sources: the order of the operations is that of OpenBLAS 0.3.34 and of numpy 2.5.3 (both BSD-3-Clause), after their public
   source and by comparing results number by number; the code is our own. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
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
enum { MAXN = 7, K = 3, MAXG = K + MAXN, M = 20, CST = 0, VAR = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5 };

/* ------------------------------------------------------------------ complex linear systems, at most 16 rows; matrices by columns with step ld
   f = 1: the products of a sum of two are fused (form 0), f = 0: every product is rounded */
static inline double pm(double a, double b, double c, double d, int f) { return f ? mad(a, b, -(c * d)) : a * b - c * d; }
static inline double pp(double a, double b, double c, double d, int f) { return f ? mad(a, b, c * d) : a * b + c * d; }
static void axpy(int n, C d, const C *x, C *y, int f)
{
    for (int i = 0; i < n; i++) { const double u = pm(d.r, x[i].r, d.i, x[i].i, f), v = pp(d.r, x[i].i, d.i, x[i].r, f); y[i].r += u; y[i].i += v; }
}
static C reciprocal(C z, int f)
{
    double q, d;
    if (fabs(z.r) >= fabs(z.i)) { q = z.i / z.r; d = 1. / (z.r * (f ? mad(q, q, 1.) : 1. + q * q)); return (C){d, -q * d}; }
    q = z.r / z.i; d = 1. / (z.i * (f ? mad(q, q, 1.) : 1. + q * q));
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
                for (int k = j + 1; k < j + g; k++) { const C w = a[i + k * ld]; rr = mad(w.r, x[k].r, rr); ir = mad(w.i, x[k].r, ir); ri = mad(w.r, x[k].i, ri); ii = mad(w.i, x[k].i, ii); }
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
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; pr = mad(-z.i, b[k].i, mad(z.r, b[k].r, pr)); pi = mad(z.r, b[k].i, mad(z.i, b[k].r, pi)); }
        else if (form || M == 4) {
            double rr = 0, ri = 0, ir = 0, ii = 0;
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; rr = mad(z.r, b[k].r, rr); ri = mad(z.r, b[k].i, ri); ir = mad(z.i, b[k].r, ir); ii = mad(z.i, b[k].i, ii); }
            pr = rr - ii; pi = ri + ir;
        } else
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; const double t = mad(z.i, b[k].i, -pr), s = mad(z.r, b[k].i, pi); pr = mad(z.r, b[k].r, -t); pi = mad(z.i, b[k].r, s); }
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
/* A x = b with one right side: x in place of b */
static void solve_one(int N, const C *A, C *b, int form)
{
    C a[256], d[16];
    int piv[16];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    factors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
    for (int i = 0; i < N; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
    lower(N, a, N, b, form);
    upper(N, a, N, d, b, form);
}
/* the inverse of an N x N matrix stored by rows */
static void inverse(int N, const C *A, C *out, int form)
{
    C a[MAXN * MAXN], c[MAXN], d[MAXN];
    int piv[MAXN];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    factors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
    for (int j = 0; j < N; j++) {
        for (int i = 0; i < N; i++) c[i] = (C){i == j, 0};
        for (int i = 0; i < N; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
        lower(N, a, N, c, form);
        upper(N, a, N, d, c, form);
        for (int i = 0; i < N; i++) out[i * N + j] = c[i];
    }
}
/* P = A B, A: N x N, B: N x n, by rows.  The library works on the columns of B in fours, then two, then one, and on the rows of A in sixes: this decides the order of the sums */
static void product(int N, const C *A, const C *B, int n, C *P, int form)
{
    if (N == 1) { for (int j = 0; j < n; j++) P[j] = (C){A->r * B[j].r - A->i * B[j].i, A->r * B[j].i + A->i * B[j].r}; return; }       /* a row: no matrix product, every product rounded */
    for (int i = 0; i < N; i++)
        for (int j = 0; j < n; j++) {
            const int four = j < n / 4 * 4;
            double pr = 0, pi = 0;
            if (form && four && i < N / 6 * 6)
                for (int k = 0; k < N; k++) { const C a = B[k * n + j], b = A[i * N + k]; pr = mad(-a.i, b.i, mad(a.r, b.r, pr)); pi = mad(a.r, b.i, mad(a.i, b.r, pi)); }
            else if (form || four) {
                double rr = 0, ri = 0, ir = 0, ii = 0;
                for (int k = 0; k < N; k++) { const C a = B[k * n + j], b = A[i * N + k]; rr = mad(a.r, b.r, rr); ri = mad(a.r, b.i, ri); ir = mad(a.i, b.r, ir); ii = mad(a.i, b.i, ii); }
                pr = rr - ii; pi = ri + ir;
            } else
                for (int k = 0; k < N; k++) { const C a = B[k * n + j], b = A[i * N + k]; const double t = mad(a.i, b.i, -pr), s = mad(a.r, b.i, pi); pr = mad(a.r, b.r, -t); pi = mad(a.i, b.r, s); }
            P[i * n + j] = (C){pr, pi};
        }
}

/* ------------------------------------------------------------------ the record
   the products of two single numbers are rounded one by one (plain), those of arrays are fused */
static C plain(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static C fused(C a, C b) { const double x = a.i * b.i, y = a.i * b.r; return (C){mad(a.r, b.r, -x), mad(a.r, b.i, y)}; }
typedef struct { int n; const int *op, *a, *b; const double *kr, *ki; const int *rows; int N; C *v, *g; char *has; } System;

/* equations F and their derivatives J (N x G, first the K parameters) at p, z */
static void equations(const System *s, const double *p, const C *z, C *F, C *J)
{
    const int N = s->N, G = K + N;
    for (int i = 0; i < s->n; i++) {
        const int a = s->a[i], b = s->b[i];
        C *v = s->v, *g = s->g + (size_t)i * G;
        const C *u = s->g + (size_t)a * G, *w = s->g + (size_t)b * G;
        switch (s->op[i]) {
        case CST: v[i] = (C){s->kr[i], s->ki[i]}; s->has[i] = 0; break;
        case VAR: v[i] = a < K ? (C){p[a], 0} : z[a - K]; s->has[i] = 1; memset(g, 0, sizeof(C) * G); g[a].r = 1; break;
        case NEG: v[i] = (C){-v[a].r, -v[a].i}; s->has[i] = s->has[a]; if (s->has[a]) for (int k = 0; k < G; k++) g[k] = (C){-u[k].r, -u[k].i}; break;
        case MUL: {
            const C x = v[a], y = v[b];
            const int ha = s->has[a], hb = s->has[b];
            for (int k = 0; k < G && (ha || hb); k++) {
                const C q = hb ? fused(x, w[k]) : (C){0, 0}, r = ha ? fused(y, u[k]) : (C){0, 0};
                g[k] = ha && hb ? (C){q.r + r.r, q.i + r.i} : ha ? r : q;
            }
            v[i] = plain(x, y); s->has[i] = ha || hb; break; }
        default: {
            const int ha = s->has[a], hb = s->has[b], m = s->op[i] == SUB;
            for (int k = 0; k < G && (ha || hb); k++)
                g[k] = !hb ? u[k] : !ha ? (m ? (C){-w[k].r, -w[k].i} : w[k]) : m ? (C){u[k].r - w[k].r, u[k].i - w[k].i} : (C){u[k].r + w[k].r, u[k].i + w[k].i};
            v[i] = m ? (C){v[a].r - v[b].r, v[a].i - v[b].i} : (C){v[a].r + v[b].r, v[a].i + v[b].i}; s->has[i] = ha || hb; }
        }
    }
    for (int i = 0; i < N; i++) {
        const int q = s->rows[i];
        F[i] = s->v[q];
        if (s->has[q]) memcpy(J + i * G, s->g + (size_t)q * G, sizeof(C) * G); else memset(J + i * G, 0, sizeof(C) * G);
    }
}
/* the absolute value as numpy forms it for arrays (not hypot, which differs in the last place for one number in three); it only decides when Newton's method stops */
static double size(C z)
{
    const double x = fabs(z.r), y = fabs(z.i), a = x > y ? x : y, q = a > 0 ? (x > y ? y : x) / a : 0;
    return sqrt(mad(q, q, 1.)) * a;
}
static void part(int N, const C *J, C *Jz) { const int G = K + N; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) Jz[i * N + j] = J[i * G + K + j]; }
static int follow(const System *s, const double *p, C *z, int its, int form)         /* 1: a solution, 0: none */
{
    const int N = s->N;
    C F[MAXN], J[MAXN * MAXG], A[MAXN * MAXN];
    double last = -1;
    for (int it = 0; it < its; it++) {
        double d = 0, m = 1;
        equations(s, p, z, F, J);
        part(N, J, A);
        for (int i = 0; i < N; i++) F[i] = (C){-F[i].r, -F[i].i};
        solve_one(N, A, F, form);
        for (int i = 0; i < N; i++) {
            z[i] = (C){z[i].r + F[i].r, z[i].i + F[i].i};
            if (!isfinite(z[i].r) || !isfinite(z[i].i)) return 0;
            d = fmax(d, size(F[i])); m = fmax(m, size(z[i]));
        }
        if (d <= 1e-16 * m || (last >= 0 && d > 0.5 * last && d < 1e-11 * m)) return 1;
        last = d;
    }
    return last >= 0 && last < 1e-9;
}
/* the branch of solutions to order three in p - pc: M coefficients an unknown, by Newton's method on truncated polynomials; I, J, Q: the np pairs of monomials and their product */
static void taylor(const System *s, const double *pc, const C *z0, const C *Yc, int np, const int *I, const int *J, const int *Q, const int *first, C *T, C *w, int form)
{
    const int N = s->N;
    C R[MAXN * M], D[MAXN * M];
    memset(T, 0, sizeof(C) * N * M);
    for (int j = 0; j < N; j++) T[j * M] = z0[j];
    for (int it = 0; it < 5; it++) {
        for (int i = 0; i < s->n; i++) {
            const C *u = w + (size_t)s->a[i] * M, *v = w + (size_t)s->b[i] * M;
            C *r = w + (size_t)i * M;
            switch (s->op[i]) {
            case CST: memset(r, 0, sizeof(C) * M); r[0] = (C){s->kr[i], s->ki[i]}; break;
            case VAR: if (s->a[i] < K) { memset(r, 0, sizeof(C) * M); r[0].r = pc[s->a[i]]; r[first[s->a[i]]] = (C){1, 0}; } else memcpy(r, T + (s->a[i] - K) * M, sizeof(C) * M); break;
            case MUL: memset(r, 0, sizeof(C) * M); for (int k = 0; k < np; k++) { const C x = fused(u[I[k]], v[J[k]]); r[Q[k]].r += x.r; r[Q[k]].i += x.i; } break;
            case NEG: for (int k = 0; k < M; k++) r[k] = (C){-u[k].r, -u[k].i}; break;
            case ADD: for (int k = 0; k < M; k++) r[k] = (C){u[k].r + v[k].r, u[k].i + v[k].i}; break;
            default: for (int k = 0; k < M; k++) r[k] = (C){u[k].r - v[k].r, u[k].i - v[k].i};
            }
        }
        for (int i = 0; i < N; i++) memcpy(R + i * M, w + (size_t)s->rows[i] * M, sizeof(C) * M);
        product(N, Yc, R, M, D, form);
        for (int i = 0; i < N * M; i++) T[i] = (C){T[i].r - D[i].r, T[i].i - D[i].i};
    }
}
static System *make(int n, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *rows, int N)
{
    System *s = malloc(sizeof *s);
    if (!s) return s;
    *s = (System){n, op, a, b, kr, ki, rows, N, malloc(sizeof(C) * n), malloc(sizeof(C) * n * (K + N)), malloc(n)};
    return s;
}
static void end(System *s) { free(s->v); free(s->g); free(s->has); free(s); }
int newton(int n, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *rows, int N, const double *p, double *z, int its, int form)
{
    System *s = make(n, op, a, b, kr, ki, rows, N);
    if (!s || !s->v || !s->g || !s->has) return -1;
    const int r = follow(s, p, (C *)z, its, form);
    end(s);
    return r;
}
/* V: slopes (N x K), Y: inverse of the derivative (N x N), Y1: its K derivatives by centred differences, T: the branch to order three (N x M), or 0 */
int record(int n, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *rows, int N, const double *pc, const double *h, const double *root,
           int np, const int *I, const int *J, const int *Q, const int *first, int form, double *V, double *Y, double *Y1, double *T)
{
    const int G = K + N;
    C F[MAXN], D[MAXN * MAXG], A[MAXN * MAXN], P[MAXN * K], z0[MAXN], *v = (C *)V, *y = (C *)Y, *y1 = (C *)Y1;
    System *s = make(n, op, a, b, kr, ki, rows, N);
    C *w = malloc(sizeof(C) * n * M);
    if (!s || !s->v || !s->g || !s->has || !w) return -1;
    memcpy(z0, root, sizeof(C) * N);
    equations(s, pc, z0, F, D);
    part(N, D, A);
    inverse(N, A, y, form);
    for (int i = 0; i < N * N; i++) A[i] = (C){-y[i].r, -y[i].i};
    for (int i = 0; i < N; i++) for (int j = 0; j < K; j++) P[i * K + j] = D[i * G + j];
    product(N, A, P, K, v, form);
    for (int t = 0; t < K; t++) {
        const double d = h[t] > 0 ? 1e-6 * h[t] : 1e-6, scale = 1. / (2 * d);
        C E[2][MAXN * MAXN];
        for (int e = 0; e < 2; e++) {
            double p[K] = {pc[0], pc[1], pc[2]};
            C z[MAXN];
            p[t] = e ? pc[t] - d : pc[t] + d;
            for (int i = 0; i < N; i++) { const C x = {v[i * K + t].r * d, v[i * K + t].i * d}; z[i] = e ? (C){z0[i].r - x.r, z0[i].i - x.i} : (C){z0[i].r + x.r, z0[i].i + x.i}; }
            follow(s, p, z, 40, form);
            equations(s, p, z, F, D);
            part(N, D, A);
            inverse(N, A, E[e], form);
        }
        for (int i = 0; i < N * N; i++) y1[t * N * N + i] = (C){(E[0][i].r - E[1][i].r) * scale, (E[0][i].i - E[1][i].i) * scale};
    }
    if (T) taylor(s, pc, z0, y, np, I, J, Q, first, (C *)T, w, form);
    end(s);
    free(w);
    return 0;
}

/* ------------------------------------------------------------------ one real linear system, at most 32 rows */
static inline double ma(double a, double b, double c, int f) { return f ? mad(a, b, c) : c + a * b; }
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
                if (form) { const double t = mad(r[(j + 2) * ld], x[j + 2], r[j * ld] * x[j]), u = mad(r[(j + 3) * ld], x[j + 3], r[(j + 1) * ld] * x[j + 1]); v = v - (t + u); }
                else v = v - mad(r[(j + 3) * ld], x[j + 3], mad(r[(j + 2) * ld], x[j + 2], mad(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1])));
            if ((n - j) & 2) {
                v = v - (form ? r[j * ld] * x[j] + r[(j + 1) * ld] * x[j + 1] : mad(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1]));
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
                for (int i = r; r && i < r + M; i++) { double s = 0; for (int q = 0; q < r; q++) s = mad(l[i + q * ld], d[q], s); d[i] = d[i] - s; }
                for (int i = r; i < r + M; i++) for (int q = i + 1; q < r + M; q++) d[q] = mad(-d[i], l[q + i * ld], d[q]);
            }
            for (int i = j + jb; i < m; i++) {                             /* twelve columns together: a block of four rows has 2 sums side by side, a block of two rows 4 */
                int r = i - j - jb - (left & ~15), step = 1, q = 0;
                double s[4] = {0, 0, 0, 0}, v = 0;
                if (wide && r >= 0) { if (left & 8) r -= 8; if (r >= 0 && left & 4) { if (r < 4) step = 2; r -= 4; } if (step == 1 && r >= 0 && left & 2 && r < 2) step = 4; }
                if (step > 1) { for (; q + step <= jb; q += step) for (int z = 0; z < step; z++) s[z] = mad(a[i + (j + q + z) * ld], d[q + z], s[z]); v = step == 2 ? s[0] + s[1] : (s[0] + s[1]) + (s[2] + s[3]); }
                for (; q < jb; q++) v = mad(a[i + (j + q) * ld], d[q], v);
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
