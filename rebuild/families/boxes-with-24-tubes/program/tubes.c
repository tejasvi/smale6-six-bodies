/* tubes.c: THE FLOATING-POINT PART OF A RECORD, every step in a fixed order, so that the digits depend neither on the processor nor on a library.
   A record is a polynomial model of a solution over a box in three parameters.  The solution is followed from the centre to the 12 x 12 x 12 points c + h w (w on the unit circle in
   each letter) by Newton's method, a Fourier transform gives the coefficients of the model, and the inverse of the derivative at the same points gives the second model.
   The records were searched with numpy, whose matrix library has one form for processors with AVX-512 (form 0) and one for processors with AVX2 (form 1); both orders of the
   operations stand here.  mad() is the fused multiply-add: a * b + c with one rounding, the same on every machine.  Compile WITHOUT contraction of a * b + c:
   cc -O3 -ffp-contract=off -march=native -shared -fPIC -o tubes_c.so tubes.c products.c -lm      (-march=native: speed, not digits)
   A program is a list of n steps (op, a, b, constant kr + i ki) over the unknowns z and the parameters p; `out` names the steps that hold its results.
   Sources: the order of the operations is that of OpenBLAS 0.3.34 and of numpy 2.5.3 (both BSD-3-Clause), after their public
   source and by comparing results number by number; the code is our own.  The Fourier transform of length 12 takes the steps of pocketfft, the one inside numpy (Copyright (C) 2010-2022 Max-Planck-Society, author Martin Reinecke,
   BSD-3-Clause).  `length`: the formula of C. F. Borges, "An improved algorithm for hypot(a, b)", arXiv 1904.09481. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef struct { double r, i; } C;
enum { MOST = 8, K = 3, L = 12, POINTS = L * L * L, W = 8, Z = 0, P = 1, CST = 2, ADD = 3, SUB = 4, NEG = 5, MUL = 6, SMUL = 7 };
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
    C a[MOST * MOST], c[MOST], d[MOST];
    int piv[MOST];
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
/* the absolute value as numpy forms it for arrays (not hypot, which differs in the last place for one number in three); it only decides when Newton's method stops */
static double size(C z)
{
    const double x = fabs(z.r), y = fabs(z.i), a = x > y ? x : y, q = a > 0 ? (x > y ? y : x) / a : 0;
    return sqrt(mad(q, q, 1.)) * a;
}

/* ------------------------------------------------------------------ programs
   values at W points side by side.  A product is rounded once in its last step (fused) as soon as a factor stands for a row of points, and in every step (plain) between two single
   numbers; `row` says which of the unknowns and parameters are rows: 2 both, 1 both for one step only (the results are single numbers), 0 only the parameters, for one step */
typedef struct { int n; const int *op, *a, *b; const double *kr, *ki; int m; const int *out; } Program;
typedef struct { double r[W], i[W]; } V;
static void rows(const Program *f, int row, char *w)
{
    for (int i = 0; i < f->n; i++) {
        const int o = f->op[i];
        w[i] = o == Z ? row > 0 : o == P ? 1 : o == CST ? 0 : row < 2 ? 0 : o == NEG || o == SMUL ? w[f->a[i]] : w[f->a[i]] | w[f->b[i]];
    }
}
static void evaluate(const Program *f, const char *w, const V *z, const V *p, V *v)
{
    for (int i = 0; i < f->n; i++) {
        V *o = v + i;
        const V *x = v + f->a[i], *y = v + f->b[i];
        const double kr = f->kr[i], ki = f->ki[i];
        switch (f->op[i]) {
        case Z: *o = z[f->a[i]]; break;
        case P: *o = p[f->a[i]]; break;
        case CST: for (int q = 0; q < W; q++) { o->r[q] = kr; o->i[q] = ki; } break;
        case ADD: for (int q = 0; q < W; q++) { o->r[q] = x->r[q] + y->r[q]; o->i[q] = x->i[q] + y->i[q]; } break;
        case SUB: for (int q = 0; q < W; q++) { o->r[q] = x->r[q] - y->r[q]; o->i[q] = x->i[q] - y->i[q]; } break;
        case NEG: for (int q = 0; q < W; q++) { o->r[q] = -x->r[q]; o->i[q] = -x->i[q]; } break;
        case SMUL: for (int q = 0; q < W; q++) { o->r[q] = kr * x->r[q]; o->i[q] = kr * x->i[q]; } break;
        default:
            if (w[f->a[i]] | w[f->b[i]]) for (int q = 0; q < W; q++) { const double s = x->i[q] * y->i[q], t = x->i[q] * y->r[q]; o->r[q] = mad(x->r[q], y->r[q], -s); o->i[q] = mad(x->r[q], y->i[q], t); }
            else for (int q = 0; q < W; q++) { o->r[q] = x->r[q] * y->r[q] - x->i[q] * y->i[q]; o->i[q] = x->r[q] * y->i[q] + x->i[q] * y->r[q]; }
        }
    }
}
/* one Newton step at W points: z -= (dF/dz)^-1 F; largest change.  F: m results, J: m x m results by rows; v: room for the steps of the longer of the two programs */
static double step(const Program *F, const Program *J, const char *wF, const char *wJ, V *z, const V *p, V *v, int used, int form)
{
    const int m = F->m;
    C f[W][MOST], A[W][MOST * MOST];
    double d = 0;
    evaluate(F, wF, z, p, v);
    for (int k = 0; k < m; k++) for (int q = 0; q < used; q++) f[q][k] = (C){v[F->out[k]].r[q], v[F->out[k]].i[q]};
    evaluate(J, wJ, z, p, v);
    for (int k = 0; k < m * m; k++) for (int q = 0; q < used; q++) A[q][k] = (C){v[J->out[k]].r[q], v[J->out[k]].i[q]};
    for (int q = 0; q < used; q++) {
        solve_one(m, A[q], f[q], form);
        for (int k = 0; k < m; k++) { const double s = size(f[q][k]); z[k].r[q] -= f[q][k].r; z[k].i[q] -= f[q][k].i; if (!(s <= d)) d = s; }
    }
    return d;
}
/* the points of the unit circle as the records have them, and their powers 0 to 8 */
static const double CIRCLE[9][L][2] = {{{0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000000p+0, 0x0.0p+0}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {0x1.bb67ae8584cabp-1, 0x1.fffffffffffffp-2}, {0x1.0000000000001p-1, 0x1.bb67ae8584caap-1}, {0x1.1a62633145c07p-54, 0x1.0000000000000p+0}, {-0x1.ffffffffffffcp-2, 0x1.bb67ae8584cabp-1}, {-0x1.bb67ae8584ca9p-1, 0x1.0000000000003p-1}, {-0x1.0000000000000p+0, 0x1.1a62633145c07p-53}, {-0x1.bb67ae8584cacp-1, -0x1.ffffffffffffbp-2}, {-0x1.0000000000004p-1, -0x1.bb67ae8584ca8p-1}, {-0x1.a79394c9e8a0ap-53, -0x1.0000000000000p+0}, {0x1.ffffffffffff4p-2, -0x1.bb67ae8584caep-1}, {0x1.bb67ae8584ca4p-1, -0x1.000000000000bp-1}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {0x1.0000000000001p-1, 0x1.bb67ae8584caap-1}, {-0x1.ffffffffffffcp-2, 0x1.bb67ae8584cacp-1}, {-0x1.0000000000000p+0, 0x1.1a62633145c07p-53}, {-0x1.0000000000003p-1, -0x1.bb67ae8584ca8p-1}, {0x1.ffffffffffff5p-2, -0x1.bb67ae8584caep-1}, {0x1.0000000000000p+0, -0x1.1a62633145c07p-52}, {0x1.0000000000005p-1, 0x1.bb67ae8584ca8p-1}, {-0x1.ffffffffffff0p-2, 0x1.bb67ae8584cafp-1}, {-0x1.0000000000000p+0, 0x1.a79394c9e8a0ap-52}, {-0x1.000000000000cp-1, -0x1.bb67ae8584ca4p-1}, {0x1.fffffffffffd4p-2, -0x1.bb67ae8584cb7p-1}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {0x1.4000000000000p-52, 0x1.0000000000000p+0}, {-0x1.0000000000000p+0, 0x1.c000000000000p-52}, {-0x1.a79394c9e8a0ap-53, -0x1.0000000000000p+0}, {0x1.ffffffffffffep-1, -0x1.6000000000000p-51}, {0x1.4000000000000p-50, 0x1.0000000000000p+0}, {-0x1.0000000000000p+0, 0x1.a79394c9e8a0ap-52}, {-0x1.2000000000000p-50, -0x1.0000000000000p+0}, {0x1.0000000000000p+0, -0x1.c000000000000p-50}, {0x1.3daeaf976e788p-51, 0x1.0000000000000p+0}, {-0x1.0000000000000p+0, 0x1.4800000000000p-49}, {-0x1.3000000000000p-48, -0x1.0000000000000p+0}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {-0x1.ffffffffffffap-2, 0x1.bb67ae8584cadp-1}, {-0x1.0000000000005p-1, -0x1.bb67ae8584ca9p-1}, {0x1.0000000000000p+0, -0x1.1a62633145c07p-52}, {-0x1.ffffffffffff2p-2, 0x1.bb67ae8584cadp-1}, {-0x1.000000000000cp-1, -0x1.bb67ae8584ca4p-1}, {0x1.0000000000000p+0, -0x1.1a62633145c07p-51}, {-0x1.fffffffffffecp-2, 0x1.bb67ae8584cb2p-1}, {-0x1.0000000000010p-1, -0x1.bb67ae8584ca1p-1}, {0x1.0000000000000p+0, -0x1.a79394c9e8a0ap-51}, {-0x1.fffffffffffd2p-2, 0x1.bb67ae8584cb9p-1}, {-0x1.000000000002cp-1, -0x1.bb67ae8584c91p-1}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {-0x1.bb67ae8584ca9p-1, 0x1.0000000000005p-1}, {0x1.ffffffffffff6p-2, -0x1.bb67ae8584cafp-1}, {0x1.60fafbfd97309p-52, 0x1.0000000000000p+0}, {-0x1.0000000000008p-1, -0x1.bb67ae8584ca4p-1}, {0x1.bb67ae8584cb4p-1, 0x1.fffffffffffe3p-2}, {-0x1.0000000000000p+0, 0x1.60fafbfd97309p-51}, {0x1.bb67ae8584ca4p-1, -0x1.000000000000ep-1}, {-0x1.fffffffffffd8p-2, 0x1.bb67ae8584cb6p-1}, {-0x1.08bc3cfe31646p-50, -0x1.0000000000000p+0}, {0x1.000000000001ep-1, 0x1.bb67ae8584c9ap-1}, {-0x1.bb67ae8584ccap-1, -0x1.fffffffffff91p-2}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {-0x1.0000000000001p+0, 0x1.6000000000000p-51}, {0x1.0000000000001p+0, -0x1.e000000000000p-51}, {-0x1.0000000000000p+0, 0x1.a79394c9e8a0ap-52}, {0x1.ffffffffffffep-1, -0x1.6000000000000p-50}, {-0x1.0000000000000p+0, 0x1.4800000000000p-49}, {0x1.0000000000000p+0, -0x1.a79394c9e8a0ap-51}, {-0x1.0000000000001p+0, 0x1.2800000000000p-49}, {0x1.0000000000000p+0, -0x1.c000000000000p-49}, {-0x1.0000000000000p+0, 0x1.3daeaf976e788p-50}, {0x1.0000000000001p+0, -0x1.4800000000000p-48}, {-0x1.0000000000000p+0, 0x1.3000000000000p-47}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {-0x1.bb67ae8584caep-1, -0x1.ffffffffffff6p-2}, {0x1.0000000000008p-1, 0x1.bb67ae8584ca7p-1}, {-0x1.ee2c2d963a10cp-52, -0x1.0000000000000p+0}, {-0x1.fffffffffffe6p-2, 0x1.bb67ae8584caep-1}, {0x1.bb67ae8584c9fp-1, -0x1.0000000000015p-1}, {-0x1.0000000000000p+0, 0x1.ee2c2d963a10cp-51}, {0x1.bb67ae8584cb6p-1, 0x1.fffffffffffdcp-2}, {-0x1.000000000001cp-1, -0x1.bb67ae8584c9ap-1}, {0x1.72a12230ab8c9p-50, 0x1.0000000000000p+0}, {0x1.fffffffffffaep-2, -0x1.bb67ae8584cc3p-1}, {-0x1.bb67ae8584c7ep-1, 0x1.000000000004dp-1}}, {{0x1.0000000000000p+0, 0x0.0p+0}, {-0x1.0000000000007p-1, -0x1.bb67ae8584ca8p-1}, {-0x1.ffffffffffff0p-2, 0x1.bb67ae8584cb2p-1}, {0x1.0000000000000p+0, -0x1.1a62633145c07p-51}, {-0x1.000000000000bp-1, -0x1.bb67ae8584ca1p-1}, {-0x1.fffffffffffd2p-2, 0x1.bb67ae8584cb9p-1}, {0x1.0000000000000p+0, -0x1.1a62633145c07p-50}, {-0x1.0000000000017p-1, -0x1.bb67ae8584ca1p-1}, {-0x1.fffffffffffc0p-2, 0x1.bb67ae8584cbdp-1}, {0x1.0000000000000p+0, -0x1.a79394c9e8a0ap-50}, {-0x1.0000000000030p-1, -0x1.bb67ae8584c91p-1}, {-0x1.fffffffffff50p-2, 0x1.bb67ae8584cddp-1}}};
static void parameters(int s, double sig, const double *c, const double *h, V *p)          /* c + sig h w at the points s .. s + W - 1 */
{
    for (int q = 0; q < W; q++) {
        const int t = s + q, e[K] = {t / (L * L), t / L % L, t % L};
        for (int k = 0; k < K; k++) { const double a = sig * h[k]; p[k].r[q] = c[k] + a * CIRCLE[1][e[k]][0]; p[k].i[q] = a * CIRCLE[1][e[k]][1]; }
    }
}
static Program program(int n, const int *op, const int *a, const int *b, const double *kr, const double *ki, int m, const int *out) { return (Program){n, op, a, b, kr, ki, m, out}; }
#define PROGRAM(X) int n##X, const int *op##X, const int *a##X, const int *b##X, const double *kr##X, const double *ki##X, const int *out##X
#define BOTH const Program f = program(nF, opF, aF, bF, krF, kiF, m, outF), g = program(nJ, opJ, aJ, bJ, krJ, kiJ, m, outJ); \
    char *wF = malloc(nF), *wJ = malloc(nJ); V *v = malloc(sizeof(V) * (nF > nJ ? nF : nJ)); if (!wF || !wJ || !v || m > MOST) return -1
/* Newton's method at the centre of the box: `its` steps from z */
int centre(PROGRAM(F), PROGRAM(J), int m, double *z, const double *c, int its, int form)
{
    BOTH;
    V x[MOST], p[K];
    for (int q = 0; q < W; q++) {
        for (int k = 0; k < m; k++) { x[k].r[q] = z[2 * k]; x[k].i[q] = z[2 * k + 1]; }
        for (int k = 0; k < K; k++) { p[k].r[q] = c[k]; p[k].i[q] = 0; }
    }
    for (int it = 0; it < its; it++) {
        rows(&f, it ? 0 : 1, wF); rows(&g, it ? 0 : 1, wJ);
        step(&f, &g, wF, wJ, x, p, v, 1, form);
    }
    for (int k = 0; k < m; k++) { z[2 * k] = x[k].r[0]; z[2 * k + 1] = x[k].i[0]; }
    free(wF); free(wJ); free(v);
    return 0;
}
/* from the solution z0 at the centre to the solutions at all points, over 40 smaller boxes with 4 steps each and 3 steps at the end; z: m x POINTS.  Returns 1 if every step stayed small */
int follow(PROGRAM(F), PROGRAM(J), int m, const double *z0, const double *c, const double *h, double *z, int form)
{
    BOTH;
    enum { SMALLER = 40 };
    double large[SMALLER + 1] = {0};
    rows(&f, 2, wF); rows(&g, 2, wJ);
    for (int s = 0; s < POINTS; s += W) {
        V x[MOST], p[K];
        for (int k = 0; k < m; k++) for (int q = 0; q < W; q++) { x[k].r[q] = z0[2 * k]; x[k].i[q] = z0[2 * k + 1]; }
        for (int i = 0; i <= SMALLER; i++) {
            double d = 0;
            parameters(s, i + 1 >= SMALLER ? 1. : (i + 1) * 0.025, c, h, p);
            for (int it = 0; it < (i < SMALLER ? 4 : 3); it++) d = step(&f, &g, wF, wJ, x, p, v, W, form);
            if (!(d <= large[i])) large[i] = d;
        }
        for (int k = 0; k < m; k++) for (int q = 0; q < W; q++) { z[2 * (k * POINTS + s + q)] = x[k].r[q]; z[2 * (k * POINTS + s + q) + 1] = x[k].i[q]; }
    }
    int ok = 1;
    for (int i = 0; i < SMALLER; i++) if (!(large[i] <= 1e-3)) ok = 0;
    if (!(large[SMALLER] < 1e-9)) ok = 0;
    free(wF); free(wJ); free(v);
    return ok;
}
/* ------------------------------------------------------------------ the Fourier transform of length 12: four times three, three times four; TWIDDLE[j]: exp(2 pi i j / 12) as the records have it */
static const double TWIDDLE[7][2] = {{0x1.0000000000000p+0, 0x0.0p+0}, {0x1.bb67ae8584caap-1, 0x1.0000000000000p-1}, {0x1.0000000000000p-1, 0x1.bb67ae8584caap-1}, {0x0.0p+0, 0x1.0000000000000p+0}, {-0x1.0000000000000p-1, 0x1.bb67ae8584caap-1}, {0x0.0p+0, 0x0.0p+0}, {-0x1.fffffffffffffp-1, -0x0.0p+0}};
static C sum(C a, C b) { return (C){a.r + b.r, a.i + b.i}; }
static C difference(C a, C b) { return (C){a.r - b.r, a.i - b.i}; }
static C turned(C a, int j) { const double *w = TWIDDLE[j]; return (C){a.r * w[0] + a.i * w[1], a.i * w[0] - a.r * w[1]}; }
static void transform12(const C *x, C *y)
{
    C h[L];
    for (int i = 0; i < 3; i++) {
        const C t2 = sum(x[i], x[i + 6]), t1 = difference(x[i], x[i + 6]), t3 = sum(x[i + 3], x[i + 9]), u = difference(x[i + 3], x[i + 9]), t4 = {u.i, -u.r};
        h[i] = sum(t2, t3);
        h[i + 3] = sum(t1, t4); h[i + 6] = difference(t2, t3); h[i + 9] = difference(t1, t4);
        if (i) { h[i + 3] = turned(h[i + 3], i); h[i + 6] = turned(h[i + 6], 2 * i); h[i + 9] = turned(h[i + 9], 3 * i); }
    }
    for (int k = 0; k < 4; k++) {
        const double s = -0.86602540378443864676;
        const C t0 = h[3 * k], t1 = sum(h[3 * k + 1], h[3 * k + 2]), t2 = difference(h[3 * k + 1], h[3 * k + 2]), ca = {t0.r + t1.r * -0.5, t0.i + t1.i * -0.5}, cb = {-(t2.i * s), t2.r * s};
        y[k] = sum(t0, t1); y[k + 4] = sum(ca, cb); y[k + 8] = difference(ca, cb);
    }
}
/* the coefficients of the model: transform of the values v at all points, over their number */
void coefficients(const C *v, C *out)
{
    C x[L], y[L];
    memcpy(out, v, sizeof(C) * POINTS);
    for (int e = 1; e < POINTS; e *= L)
        for (int s = 0; s < POINTS; s++) if (s / e % L == 0) {
            for (int k = 0; k < L; k++) x[k] = out[s + k * e];
            transform12(x, y);
            for (int k = 0; k < L; k++) out[s + k * e] = y[k];
        }
    for (int s = 0; s < POINTS; s++) { out[s].r *= 1. / POINTS; out[s].i *= 1. / POINTS; }
}
static C fused(C a, C b) { const double x = a.i * b.i, y = a.i * b.r; return (C){mad(a.r, b.r, -x), mad(a.r, b.i, y)}; }
/* a polynomial with n coefficients c and exponents e (three for each) at all points */
void polynomial(int n, const C *c, const int *e, C *out)
{
    for (int s = 0; s < POINTS; s++) {
        const int t[K] = {s / (L * L), s / L % L, s % L};
        C a = {0, 0};
        for (int j = 0; j < n; j++) {
            C x = c[j];
            for (int k = 0; k < K; k++) { const int q = e[3 * j + k]; if (q) x = fused(x, (C){CIRCLE[q][t[k]][0], CIRCLE[q][t[k]][1]}); }
            a = sum(a, x);
        }
        out[s] = a;
    }
}
/* at the solutions cv (m x POINTS) over the box: Y, the inverse of the derivative (m x m x POINTS), and the largest entries of Y F.  corner: the first two equations hold the first two unknowns
   only, so their rows of the inverse get zeros behind the second place */
int inverses(PROGRAM(F), PROGRAM(J), int m, const double *cv, const double *c, const double *h, int corner, double *Y, double *largest, int form)
{
    BOTH;
    C *A = malloc(sizeof(C) * POINTS * m * m), *B = malloc(sizeof(C) * POINTS * m), *y = (C *)Y;
    if (!A || !B) return -1;
    rows(&f, 2, wF); rows(&g, 2, wJ);
    for (int s = 0; s < POINTS; s += W) {
        V x[MOST], p[K];
        for (int k = 0; k < m; k++) for (int q = 0; q < W; q++) { x[k].r[q] = cv[2 * (k * POINTS + s + q)]; x[k].i[q] = cv[2 * (k * POINTS + s + q) + 1]; }
        parameters(s, 1., c, h, p);
        evaluate(&f, wF, x, p, v);
        for (int k = 0; k < m; k++) for (int q = 0; q < W; q++) B[(s + q) * m + k] = (C){v[outF[k]].r[q], v[outF[k]].i[q]};
        evaluate(&g, wJ, x, p, v);
        for (int k = 0; k < m * m; k++) for (int q = 0; q < W; q++) A[(s + q) * m * m + k] = (C){v[outJ[k]].r[q], v[outJ[k]].i[q]};
    }
    corner = corner && m > 2;
    for (int s = 0; s < POINTS && corner; s++) for (int i = 0; i < 2; i++) for (int j = 2; j < m; j++) { const C t = A[(s * m + i) * m + j]; if (t.r != 0 || t.i != 0) corner = 0; }
    for (int i = 0; i < m; i++) largest[i] = 0;
    for (int s = 0; s < POINTS; s++) {
        C I[MOST * MOST];
        inverse(m, A + s * m * m, I, form);
        if (corner) for (int i = 0; i < 2; i++) for (int j = 2; j < m; j++) I[i * m + j] = (C){0, 0};
        for (int i = 0; i < m; i++) {
            C t = {0, 0};
            for (int j = 0; j < m; j++) { const C a = I[i * m + j], b = B[s * m + j]; t.r += a.r * b.r - a.i * b.i; t.i += a.r * b.i + a.i * b.r; y[(i * m + j) * POINTS + s] = a; }
            const double d = size(t);
            if (!(d <= largest[i])) largest[i] = d;
        }
    }
    free(A); free(B); free(wF); free(wJ); free(v);
    return 0;
}
/* ------------------------------------------------------------------ the start values */
/* the largest absolute value among n numbers */
double largest(int n, const double *z) { double d = 0; for (int i = 0; i < n; i++) { const double s = size((C){z[2 * i], z[2 * i + 1]}); if (!(s <= d)) d = s; } return d; }
/* y = A x for a matrix with n rows of three */
void three(int n, const double *A, const double *x, double *y, int form)
{
    const C *a = (const C *)A, *b = (const C *)x;
    for (int i = 0; i < n; i++) {
        C t = {0, 0};
        for (int k = 0; k < 3; k++) { const C p = a[3 * i + k], q = b[k]; t = sum(t, form ? (C){p.r * q.r - p.i * q.i, p.r * q.i + p.i * q.r} : fused(p, q)); }
        y[2 * i] = t.r; y[2 * i + 1] = t.i;
    }
}
/* the length of one complex number: a^2 + b^2 = 2 b a + (a - b)^2 below the root, with one fused step (Borges); `size` is the one for rows of numbers */
static double length(C z)
{
    double a = fabs(z.r), b = fabs(z.i);
    if (a < b) { const double t = a; a = b; b = t; }
    if (b <= a * 0x1p-54) return a + b;
    const double t = b + b, u = a - b;
    return t >= a ? sqrt(mad(t, a, u * u)) : sqrt(mad(a, a, b * b));
}
/* Newton's method for seven equations at the parameters c, the derivative by differences to both sides, all products plain.  1: a solution in q, 0: none */
int start(PROGRAM(F), double *q, const double *c, int its, int form)
{
    enum { m = 7 };
    const Program f = program(nF, opF, aF, bF, krF, kiF, m, outF);
    char *w = calloc(nF, 1);
    V *v = malloc(sizeof(V) * nF), x[m], p[K];
    C *z = (C *)q, y[2 * m + 1][m], A[m * m], b[m];
    int r = -1;
    if (!w || !v) return -2;
    for (int k = 0; k < K; k++) for (int j = 0; j < W; j++) { p[k].r[j] = c[k]; p[k].i[j] = 0; }
    for (int it = 0; it <= its && r < 0; it++) {
        double h[m];
        for (int j = 0; j < m; j++) h[j] = 1e-7 * fmax(1., length(z[j]));
        const int last = it == its, n = last ? 1 : 2 * m + 1;                              /* place 0: q itself; 2 j + 1, 2 j + 2: q with its j-th number moved by h up and down */
        for (int s = 0; s < n; s += W) {
            for (int k = 0; k < m; k++) for (int j = 0; j < W; j++) {
                const int e = s + j;
                x[k].r[j] = z[k].r; x[k].i[j] = z[k].i;
                if (e > 0 && (e - 1) / 2 == k) x[k].r[j] = e & 1 ? z[k].r + h[k] : z[k].r - h[k];
            }
            evaluate(&f, w, x, p, v);
            for (int k = 0; k < m; k++) for (int j = 0; j < W && s + j < n; j++) y[s + j][k] = (C){v[outF[k]].r[j], v[outF[k]].i[j]};
        }
        if (last) { r = largest(m, (double *)y[0]) < 1e-9; break; }
        for (int j = 0; j < m; j++) { const double u = 1. / (2 * h[j]); for (int k = 0; k < m; k++) A[k * m + j] = (C){(y[2 * j + 1][k].r - y[2 * j + 2][k].r) * u, (y[2 * j + 1][k].i - y[2 * j + 2][k].i) * u}; }
        for (int k = 0; k < m; k++) b[k] = (C){-y[0][k].r, -y[0][k].i};
        solve_one(m, A, b, form);
        int small = 1;
        for (int k = 0; k < m; k++) {
            z[k] = sum(z[k], b[k]);
            if (!isfinite(z[k].r) || !isfinite(z[k].i)) { r = 0; break; }
            if (!(size(b[k]) <= 1e-12 * fmax(size(z[k]), 1e-6))) small = 0;
        }
        if (r < 0 && small) r = 1;
    }
    free(w); free(v);
    return r;
}
/* the equations themselves at one point */
int residual(PROGRAM(F), const double *q, const double *c, double *y)
{
    const Program f = program(nF, opF, aF, bF, krF, kiF, 7, outF);
    char *w = calloc(nF, 1);
    V *v = malloc(sizeof(V) * nF), x[7], p[K];
    if (!w || !v) return -1;
    for (int j = 0; j < W; j++) { for (int k = 0; k < 7; k++) { x[k].r[j] = q[2 * k]; x[k].i[j] = q[2 * k + 1]; } for (int k = 0; k < K; k++) { p[k].r[j] = c[k]; p[k].i[j] = 0; } }
    evaluate(&f, w, x, p, v);
    for (int k = 0; k < 7; k++) { y[2 * k] = v[outF[k]].r[0]; y[2 * k + 1] = v[outF[k]].i[0]; }
    free(w); free(v);
    return 0;
}
/* one linear system in complex numbers; x in place of b */
int solution(int N, const double *A, double *b, int form) { if (N > MOST) return 1; solve_one(N, (const C *)A, (C *)b, form); return 0; }
