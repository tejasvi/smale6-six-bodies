/* base.c: the numbers of a certificate as exact arithmetic would give them, and a coder for the small differences to the numbers of a text.

   A box of three real parameters p = p0 + H u, |u_i| <= 1, and one solution x(p) of N complex equations F(x, p) = 0.  At the 11 x 11 x 11 Chebyshev nodes of the
   box the solution X_i and the inverse Y_i of the derivative are computed to about thirty digits (pairs of doubles); then
        centre  C_k = sum_i PC[k][i] X_i,      inverse  D_k = sum_i PY[k][i] Y_i
   with the matrices PC, PY of the least squares fit, given as doubles.  The texts hold the same sums as ordinary double precision gave them; the difference is
   rounding error of a few units, and only this is stored.
   Every step is written out, so the digits are the same on every machine:  cc -O3 -ffp-contract=off -march=native -shared -fPIC -o base.so base.c -lm */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if defined(__FMA__) || defined(__aarch64__) || defined(__FP_FAST_FMA)
#define mad __builtin_fma
#else
static inline double sum2(double a, double b, double *e) { const double s = a + b, t = s - a; *e = (a - (s - t)) + (b - t); return s; }
static inline double mad(double a, double b, double c)          /* a b + c with one rounding, for processors without the instruction */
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
enum { W = 8, NN = 1331, MAXN = 32, VAR = 0, CST = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5, KMUL = 6 };
typedef struct { double r, i; } C;
typedef struct { int np, N; const int *op, *a, *b, *out; const double *kr, *ki; uint32_t *dep; size_t *at, ng; } Prog;

/* ---- the equations as a straight-line program, in double precision at W points */
typedef struct { double r[W], i[W]; } Z;
static inline void cmul(Z *restrict o, const Z *restrict a, const Z *restrict b)
{
    for (int q = 0; q < W; q++) { const double x = a->i[q] * b->i[q], y = a->i[q] * b->r[q]; o->r[q] = mad(a->r[q], b->r[q], -x); o->i[q] = mad(a->r[q], b->i[q], y); }
}
static inline void cadd(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { o->r[q] = a->r[q] + b->r[q]; o->i[q] = a->i[q] + b->i[q]; } }
static inline void csub(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { o->r[q] = a->r[q] - b->r[q]; o->i[q] = a->i[q] - b->i[q]; } }
static inline void cneg(Z *o, const Z *a) { for (int q = 0; q < W; q++) { o->r[q] = -a->r[q]; o->i[q] = -a->i[q]; } }
#define G(i, k) (g + P->at[i] + __builtin_popcount(P->dep[i] & ((1u << (k)) - 1)))
static int prepare(Prog *P)
{
    P->dep = malloc(sizeof(uint32_t) * P->np); P->at = malloc(sizeof(size_t) * P->np); P->ng = 0;
    if (!P->dep || !P->at) return 1;
    for (int i = 0; i < P->np; i++) {
        uint32_t d = 0;
        const int o = P->op[i];
        if (o == VAR) d = P->a[i] < P->N ? 1u << P->a[i] : 0;
        else if (o == ADD || o == SUB || o == MUL) d = P->dep[P->a[i]] | P->dep[P->b[i]];
        else if (o == NEG || o == KMUL) d = P->dep[P->a[i]];
        P->dep[i] = d; P->at[i] = P->ng; P->ng += __builtin_popcount(d);
    }
    return 0;
}
/* X: W x N numbers (complex), p: W x 3 parameters, F: N, J: N x N, each for W points */
static void values(const Prog *P, const C *X, const double *p, Z *F, Z *J, Z *v, Z *g)
{
    const int N = P->N;
    for (int i = 0; i < P->np; i++) {
        Z *o = v + i, c;
        const Z *x = v + P->a[i], *y = v + P->b[i];
        for (int q = 0; q < W; q++) { c.r[q] = P->kr[i]; c.i[q] = P->ki[i]; }
        switch (P->op[i]) {
        case VAR:
            if (P->a[i] < N) { for (int q = 0; q < W; q++) { o->r[q] = X[q * N + P->a[i]].r; o->i[q] = X[q * N + P->a[i]].i; g[P->at[i]].r[q] = 1; g[P->at[i]].i[q] = 0; } }
            else for (int q = 0; q < W; q++) { o->r[q] = p[3 * q + P->a[i] - N]; o->i[q] = 0; }
            break;
        case CST: *o = c; break;
        case ADD: cadd(o, x, y); break;
        case SUB: csub(o, x, y); break;
        case MUL: cmul(o, x, y); break;
        case NEG: cneg(o, x); break;
        case KMUL: cmul(o, &c, x); break;
        }
        if (P->op[i] < ADD || !J) continue;
        for (uint32_t e = P->dep[i]; e; e &= e - 1) {
            const int k = __builtin_ctz(e), da = P->dep[P->a[i]] >> k & 1, db = P->op[i] <= MUL ? P->dep[P->b[i]] >> k & 1 : 0;
            Z *z = G(i, k), s, t;
            switch (P->op[i]) {
            case ADD: if (da && db) cadd(z, G(P->a[i], k), G(P->b[i], k)); else *z = da ? *G(P->a[i], k) : *G(P->b[i], k); break;
            case SUB: if (da && db) csub(z, G(P->a[i], k), G(P->b[i], k)); else if (da) *z = *G(P->a[i], k); else cneg(z, G(P->b[i], k)); break;
            case MUL:
                if (da) cmul(&s, G(P->a[i], k), y);
                if (db) cmul(&t, x, G(P->b[i], k));
                if (da && db) cadd(z, &s, &t); else *z = da ? s : t;
                break;
            case NEG: cneg(z, G(P->a[i], k)); break;
            case KMUL: cmul(z, &c, G(P->a[i], k)); break;
            }
        }
    }
    for (int r = 0; r < N; r++) {
        const int o = P->out[r];
        F[r] = v[o];
        if (J) for (int k = 0; k < N; k++) if (P->dep[o] >> k & 1) J[r * N + k] = *G(o, k); else memset(J + r * N + k, 0, sizeof(Z));
    }
}

/* ---- the same with pairs of doubles (about 32 digits) */
typedef struct { double h[W], l[W]; } D;
typedef struct { D r, i; } Q;
static inline void dadd(D *restrict o, const D *restrict a, const D *restrict b)
{
    for (int q = 0; q < W; q++) { const double s = a->h[q] + b->h[q], t = s - a->h[q], e = ((a->h[q] - (s - t)) + (b->h[q] - t)) + (a->l[q] + b->l[q]), h = s + e; o->h[q] = h; o->l[q] = e - (h - s); }
}
static inline void dsub(D *restrict o, const D *restrict a, const D *restrict b)
{
    for (int q = 0; q < W; q++) { const double y = -b->h[q], s = a->h[q] + y, t = s - a->h[q], e = ((a->h[q] - (s - t)) + (y - t)) + (a->l[q] - b->l[q]), h = s + e; o->h[q] = h; o->l[q] = e - (h - s); }
}
static inline void dmul(D *restrict o, const D *restrict a, const D *restrict b)
{
    for (int q = 0; q < W; q++) { const double p = a->h[q] * b->h[q], e = mad(a->h[q], b->h[q], -p) + (a->h[q] * b->l[q] + a->l[q] * b->h[q]), h = p + e; o->h[q] = h; o->l[q] = e - (h - p); }
}
static inline void qadd(Q *restrict o, const Q *restrict a, const Q *restrict b) { dadd(&o->r, &a->r, &b->r); dadd(&o->i, &a->i, &b->i); }
static inline void qsub(Q *restrict o, const Q *restrict a, const Q *restrict b) { dsub(&o->r, &a->r, &b->r); dsub(&o->i, &a->i, &b->i); }
static inline void qneg(Q *o, const Q *a) { for (int q = 0; q < W; q++) { o->r.h[q] = -a->r.h[q]; o->r.l[q] = -a->r.l[q]; o->i.h[q] = -a->i.h[q]; o->i.l[q] = -a->i.l[q]; } }
static inline void qmul(Q *restrict o, const Q *restrict a, const Q *restrict b)
{
    D x, y;
    dmul(&x, &a->r, &b->r); dmul(&y, &a->i, &b->i); dsub(&o->r, &x, &y);
    dmul(&x, &a->r, &b->i); dmul(&y, &a->i, &b->r); dadd(&o->i, &x, &y);
}
/* X: W x N numbers as four doubles (real h l, imaginary h l) */
static void values2(const Prog *P, const double *X, const double *p, Q *F, Q *J, Q *v, Q *g)
{
    const int N = P->N;
    for (int i = 0; i < P->np; i++) {
        Q *o = v + i, c;
        const Q *x = v + P->a[i], *y = v + P->b[i];
        memset(&c, 0, sizeof c);
        for (int q = 0; q < W; q++) { c.r.h[q] = P->kr[i]; c.i.h[q] = P->ki[i]; }
        switch (P->op[i]) {
        case VAR:
            memset(o, 0, sizeof *o);
            if (P->a[i] < N) {
                for (int q = 0; q < W; q++) { const double *z = X + 4 * (q * N + P->a[i]); o->r.h[q] = z[0]; o->r.l[q] = z[1]; o->i.h[q] = z[2]; o->i.l[q] = z[3]; }
                if (J) { memset(g + P->at[i], 0, sizeof(Q)); for (int q = 0; q < W; q++) g[P->at[i]].r.h[q] = 1; }
            } else for (int q = 0; q < W; q++) o->r.h[q] = p[3 * q + P->a[i] - N];
            break;
        case CST: *o = c; break;
        case ADD: qadd(o, x, y); break;
        case SUB: qsub(o, x, y); break;
        case MUL: qmul(o, x, y); break;
        case NEG: qneg(o, x); break;
        case KMUL: qmul(o, &c, x); break;
        }
        if (P->op[i] < ADD || !J) continue;
        for (uint32_t e = P->dep[i]; e; e &= e - 1) {
            const int k = __builtin_ctz(e), da = P->dep[P->a[i]] >> k & 1, db = P->op[i] <= MUL ? P->dep[P->b[i]] >> k & 1 : 0;
            Q *z = G(i, k), s, t;
            switch (P->op[i]) {
            case ADD: if (da && db) qadd(z, G(P->a[i], k), G(P->b[i], k)); else *z = da ? *G(P->a[i], k) : *G(P->b[i], k); break;
            case SUB: if (da && db) qsub(z, G(P->a[i], k), G(P->b[i], k)); else if (da) *z = *G(P->a[i], k); else qneg(z, G(P->b[i], k)); break;
            case MUL:
                if (da) qmul(&s, G(P->a[i], k), y);
                if (db) qmul(&t, x, G(P->b[i], k));
                if (da && db) qadd(z, &s, &t); else *z = da ? s : t;
                break;
            case NEG: qneg(z, G(P->a[i], k)); break;
            case KMUL: qmul(z, &c, G(P->a[i], k)); break;
            }
        }
    }
    for (int r = 0; r < N; r++) {
        const int o = P->out[r];
        F[r] = v[o];
        if (J) for (int k = 0; k < N; k++) if (P->dep[o] >> k & 1) J[r * N + k] = *G(o, k); else memset(J + r * N + k, 0, sizeof(Q));
    }
}

/* ---- linear systems, rows exchanged by the largest |re| + |im| */
static inline C mul(C a, C b) { return (C){mad(a.r, b.r, -(a.i * b.i)), mad(a.r, b.i, a.i * b.r)}; }
static inline C inv1(C a) { const double d = mad(a.r, a.r, a.i * a.i); return (C){a.r / d, -a.i / d}; }
static int factor(int N, C *a, int *piv)
{
    for (int j = 0; j < N; j++) {
        int p = j; double b = -1;
        for (int i = j; i < N; i++) { const double q = fabs(a[i * N + j].r) + fabs(a[i * N + j].i); if (q > b) { b = q; p = i; } }
        piv[j] = p;
        if (!(b > 0)) return 1;
        if (p != j) for (int k = 0; k < N; k++) { const C t = a[j * N + k]; a[j * N + k] = a[p * N + k]; a[p * N + k] = t; }
        const C d = inv1(a[j * N + j]); a[j * N + j] = d;
        for (int i = j + 1; i < N; i++) {
            const C f = mul(a[i * N + j], d); a[i * N + j] = f;
            if (f.r != 0 || f.i != 0) for (int k = j + 1; k < N; k++) { const C x = a[j * N + k]; a[i * N + k].r -= mad(f.r, x.r, -(f.i * x.i)); a[i * N + k].i -= mad(f.r, x.i, f.i * x.r); }
        }
    }
    return 0;
}
/* m right sides, stored by rows (N x m) */
static void back(int N, const C *a, const int *piv, C *b, int m)
{
    for (int j = 0; j < N; j++) if (piv[j] != j) for (int k = 0; k < m; k++) { const C t = b[j * m + k]; b[j * m + k] = b[piv[j] * m + k]; b[piv[j] * m + k] = t; }
    for (int i = 0; i < N; i++) for (int j = 0; j < i; j++) { const C f = a[i * N + j]; for (int k = 0; k < m; k++) { const C x = b[j * m + k]; b[i * m + k].r -= mad(f.r, x.r, -(f.i * x.i)); b[i * m + k].i -= mad(f.r, x.i, f.i * x.r); } }
    for (int i = N - 1; i >= 0; i--) {
        for (int j = i + 1; j < N; j++) { const C f = a[i * N + j]; for (int k = 0; k < m; k++) { const C x = b[j * m + k]; b[i * m + k].r -= mad(f.r, x.r, -(f.i * x.i)); b[i * m + k].i -= mad(f.r, x.i, f.i * x.r); } }
        const C d = a[i * N + i];
        for (int k = 0; k < m; k++) b[i * m + k] = mul(d, b[i * m + k]);
    }
}
/* Newton's method at W points, each on its own until the step is below tol; returns the largest last step */
static double newton(const Prog *P, C *X, const double *p, int its, double tol, Z *F, Z *J, Z *v, Z *g)
{
    const int N = P->N;
    C a[MAXN * MAXN], b[MAXN];
    int piv[MAXN], done = 0;
    double last[W];
    for (int q = 0; q < W; q++) last[q] = INFINITY;
    for (int it = 0; it < its && done != (1 << W) - 1; it++) {
        values(P, X, p, F, J, v, g);
        for (int q = 0; q < W; q++) {
            if (done >> q & 1) continue;
            for (int i = 0; i < N * N; i++) a[i] = (C){J[i].r[q], J[i].i[q]};
            for (int i = 0; i < N; i++) b[i] = (C){F[i].r[q], F[i].i[q]};
            if (factor(N, a, piv)) return INFINITY;
            back(N, a, piv, b, 1);
            double d = 0, s = 1;
            for (int i = 0; i < N; i++) { C *x = X + q * N + i; x->r -= b[i].r; x->i -= b[i].i; d = fmax(d, fabs(b[i].r) + fabs(b[i].i)); s = fmax(s, fabs(x->r) + fabs(x->i)); }
            last[q] = d / s;
            if (!isfinite(d)) return INFINITY;
            if (d <= tol * s) done |= 1 << q;
        }
    }
    double m = 0;
    for (int q = 0; q < W; q++) m = fmax(m, last[q]);
    return m;
}

/* the inverses of W matrices: elimination in double precision, then one correction Y (1 - J Y) with the bracket in pairs of doubles; o: W x N x N numbers as four doubles.  A, Y: room */
static int inverses(int N, const Q *J2, C *A, C *Y, double *o)
{
    int piv[MAXN];
    static _Thread_local D rr[MAXN * MAXN], ri[MAXN * MAXN];
    for (int q = 0; q < W; q++) {
        C *y = Y + q * N * N;
        for (int i = 0; i < N * N; i++) { A[i] = (C){J2[i].r.h[q], J2[i].i.h[q]}; y[i] = (C){i % (N + 1) == 0, 0}; }
        if (factor(N, A, piv)) return 1;
        back(N, A, piv, y, N);
    }
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
        D sr, si;
        for (int q = 0; q < W; q++) { sr.h[q] = i == j; sr.l[q] = si.h[q] = si.l[q] = 0; }
        for (int k = 0; k < N; k++) {
            const Q *m = J2 + i * N + k;
            double yr[W], yi[W];
            for (int q = 0; q < W; q++) { yr[q] = Y[q * N * N + k * N + j].r; yi[q] = Y[q * N * N + k * N + j].i; }
#define ACC(S, SG, MH, ML, YV) for (int q = 0; q < W; q++) { const double f = SG YV[q], p = (MH)[q] * f, e = mad((MH)[q], f, -p) + (ML)[q] * f, s = (S).h[q] + p, t = s - (S).h[q]; (S).l[q] += (((S).h[q] - (s - t)) + (p - t)) + e; (S).h[q] = s; }
            ACC(sr, -, m->r.h, m->r.l, yr) ACC(sr, +, m->i.h, m->i.l, yi) ACC(si, -, m->r.h, m->r.l, yi) ACC(si, -, m->i.h, m->i.l, yr)
        }
        rr[i * N + j] = sr; ri[i * N + j] = si;
    }
    for (int q = 0; q < W; q++) {
        const C *y = Y + q * N * N;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
            double cr = 0, ci = 0;
            for (int k = 0; k < N; k++) { const D *R = rr + k * N + j, *I = ri + k * N + j; const double er = R->h[q] + R->l[q], ei = I->h[q] + I->l[q]; const C f = y[i * N + k]; cr += mad(f.r, er, -(f.i * ei)); ci += mad(f.r, ei, f.i * er); }
            double *z = o + 4 * ((size_t)q * N * N + i * N + j); const C f = y[i * N + j];
            z[0] = f.r + cr; z[1] = cr - (z[0] - f.r); z[2] = f.i + ci; z[3] = ci - (z[2] - f.i);
        }
    }
    return 0;
}

/* the whole box.  start: N complex numbers near the solution at the middle; Q2: NN x 10, P27: 10 x 27; U: NN x 3 nodes
   XX: NN x N numbers, YY: NN x N N numbers, each as four doubles (real h l, imaginary h l); round: the solutions rounded to doubles, as every run in double precision had them;
   mid: 2N pairs (the solution at the middle) in units 2^-64.  0 = fine */
int nodes(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *out, int N, const double *p0, const double *H, const double *start,
          const double *Q2, const double *P27, const double *U, int round, double *XX, double *YY, double *mid)
{
    Prog S = {np, N, op, a, b, out, kr, ki, 0, 0, 0}, *P = &S;
    if (N > MAXN || prepare(P)) return 2;
    const int BL = (NN + W - 1) / W;
    int rc = 0;
    Z *v = malloc(sizeof(Z) * np), *g = malloc(sizeof(Z) * (P->ng + 1)), *F = malloc(sizeof(Z) * N), *J = malloc(sizeof(Z) * N * N);
    Q *v2 = malloc(sizeof(Q) * np), *g2 = malloc(sizeof(Q) * (P->ng + 1)), *F2 = malloc(sizeof(Q) * N), *J2 = malloc(sizeof(Q) * N * N);
    double *X2 = malloc(sizeof(double) * 4 * W * N), pt[3 * W];
    C *X = malloc(sizeof(C) * W * N), *z27 = malloc(sizeof(C) * 32 * N), *co = malloc(sizeof(C) * 10 * N), *A = malloc(sizeof(C) * N * N), *Y = malloc(sizeof(C) * N * N * W), *b1 = malloc(sizeof(C) * N);
    double *YB = malloc(sizeof(double) * 4 * W * N * N);
    int piv[MAXN];
    if (!v || !g || !F || !J || !v2 || !g2 || !F2 || !J2 || !X2 || !X || !z27 || !co || !A || !Y || !b1 || !YB) { rc = 2; goto end; }
    /* the middle */
    for (int q = 0; q < W; q++) { for (int i = 0; i < N; i++) X[q * N + i] = (C){start[2 * i], start[2 * i + 1]}; for (int j = 0; j < 3; j++) pt[3 * q + j] = p0[j]; }
    if (!(newton(P, X, pt, 40, 1e-13, F, J, v, g) < 1e-9)) { rc = 3; goto end; }
    C *x0 = malloc(sizeof(C) * N);
    if (!x0) { rc = 2; goto end; }
    memcpy(x0, X, sizeof(C) * N);
    int steps = 2;                                                         /* outwards in two steps; where that fails, in eight */
again:
    /* 27 points, step by step from the middle outwards */
    for (int s = 0; s < 32; s++) for (int i = 0; i < N; i++) z27[s * N + i] = x0[i];
    for (int t = 1; t <= steps; t++)
        for (int s = 0; s < 32; s += W) {
            for (int q = 0; q < W; q++) { const int c = s + q < 27 ? s + q : 26, u[3] = {c / 9, c / 3 % 3, c % 3}; for (int j = 0; j < 3; j++) pt[3 * q + j] = p0[j] + H[j] * ((double)t / steps) * ((u[j] - 1) * .9); }
            if (!(newton(P, z27 + s * N, pt, 14, 1e-12, F, J, v, g) < 1e-7)) { if (steps == 2) { steps = 8; goto again; } rc = 4; free(x0); goto end; }
        }
    /* a quadratic polynomial through them starts the nodes */
    for (int k = 0; k < 10; k++) for (int i = 0; i < N; i++) { C w = {0, 0}; for (int s = 0; s < 27; s++) { w.r = mad(P27[k * 27 + s], z27[s * N + i].r, w.r); w.i = mad(P27[k * 27 + s], z27[s * N + i].i, w.i); } co[k * N + i] = w; }
    for (int B = -1; B < BL; B++) {                                       /* B = -1: the middle once more */
        for (int q = 0; q < W; q++) {
            const int n = B < 0 ? 0 : B * W + q < NN ? B * W + q : NN - 1;
            for (int j = 0; j < 3; j++) pt[3 * q + j] = B < 0 ? p0[j] : p0[j] + H[j] * U[3 * n + j];
            if (B >= 0) for (int i = 0; i < N; i++) { C w = {0, 0}; for (int k = 0; k < 10; k++) { w.r = mad(Q2[n * 10 + k], co[k * N + i].r, w.r); w.i = mad(Q2[n * 10 + k], co[k * N + i].i, w.i); } X[q * N + i] = w; }
        }
        if (B < 0) for (int q = 0; q < W; q++) memcpy(X + q * N, x0, sizeof(C) * N);
        if (!(newton(P, X, pt, 12, 1e-12, F, J, v, g) < 1e-9)) { if (steps == 2) { steps = 8; goto again; } rc = 5; free(x0); goto end; }
        for (int q = 0; q < W * N; q++) { X2[4 * q] = X[q].r; X2[4 * q + 1] = 0; X2[4 * q + 2] = X[q].i; X2[4 * q + 3] = 0; }
        for (int step = 0; step < 2; step++) {                            /* two steps with the equations in pairs of doubles */
            values2(P, X2, pt, F2, 0, v2, g2);
            if (!step) values(P, X, pt, F, J, v, g);
            for (int q = 0; q < W; q++) {
                for (int i = 0; i < N * N; i++) A[i] = (C){J[i].r[q], J[i].i[q]};
                for (int i = 0; i < N; i++) b1[i] = (C){F2[i].r.h[q], F2[i].i.h[q]};
                if (factor(N, A, piv)) { rc = 6; goto end; }
                back(N, A, piv, b1, 1);
                for (int i = 0; i < N; i++) for (int c = 0; c < 2; c++) {
                    double *x = X2 + 4 * (q * N + i) + 2 * c; const double y = c ? -b1[i].i : -b1[i].r, s = x[0] + y, t = s - x[0], e = ((x[0] - (s - t)) + (y - t)) + x[1]; x[0] = s + e; x[1] = e - (x[0] - s);
                }
            }
        }
        if (B < 0) { for (int i = 0; i < N; i++) for (int c = 0; c < 4; c++) mid[4 * i + c] = X2[4 * i + c] * 0x1p64; continue; }
        if (round) for (int q = 0; q < 2 * W * N; q++) X2[2 * q + 1] = 0;
        values2(P, X2, pt, F2, J2, v2, g2);
        if (inverses(N, J2, A, Y, YB)) { rc = 7; goto end; }
        for (int q = 0; q < W && B * W + q < NN; q++) {
            const size_t n = B * W + q;
            for (int i = 0; i < N; i++) memcpy(XX + 4 * (n * N + i), X2 + 4 * (q * N + i), 4 * sizeof(double));
            memcpy(YY + 4 * n * N * N, YB + 4 * (size_t)q * N * N, 4 * sizeof(double) * N * N);
        }
    }
    free(x0);
end:
    free(v); free(g); free(F); free(J); free(v2); free(g2); free(F2); free(J2); free(X2); free(X); free(z27); free(co); free(A); free(Y); free(b1); free(YB); free(P->dep); free(P->at);
    return rc;
}

/* o = M V for a real matrix M (K x n, by rows) and m real columns V (n x m pairs (h, l)); o: m x K pairs, times the number unit */
int sums(int K, int n, int m, const double *M, const double *V, double unit, double *o)
{
    double *sh = malloc(sizeof(double) * m), *sl = malloc(sizeof(double) * m), *vh = malloc(sizeof(double) * m * (size_t)n), *vl = malloc(sizeof(double) * m * (size_t)n);
    if (!sh || !sl || !vh || !vl) return 2;
    for (size_t i = 0; i < (size_t)n * m; i++) { vh[i] = V[2 * i]; vl[i] = V[2 * i + 1]; }
    for (int k = 0; k < K; k++) {
        memset(sh, 0, sizeof(double) * m); memset(sl, 0, sizeof(double) * m);
        for (int i = 0; i < n; i++) {
            const double f = M[(size_t)k * n + i], *x = vh + (size_t)i * m, *y = vl + (size_t)i * m;
            for (int c = 0; c < m; c++) { const double p = f * x[c], e = mad(f, x[c], -p) + f * y[c], s = sh[c] + p, t = s - sh[c]; sl[c] += ((sh[c] - (s - t)) + (p - t)) + e; sh[c] = s; }
        }
        for (int c = 0; c < m; c++) { const double h = sh[c] + sl[c]; o[2 * ((size_t)c * K + k)] = h * unit; o[2 * ((size_t)c * K + k) + 1] = (sl[c] - (h - sh[c])) * unit; }
    }
    free(sh); free(sl); free(vh); free(vl);
    return 0;
}

/* the inverse of the derivative at n points p0 + H U with given unknowns X (n x N numbers, four doubles each); YY: n x N x N numbers */
int inverse_at(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *out, int N, const double *p0, const double *H, int n, const double *U, const double *X, double *YY)
{
    Prog S = {np, N, op, a, b, out, kr, ki, 0, 0, 0}, *P = &S;
    if (N > MAXN || prepare(P)) return 2;
    int rc = 0;
    Q *v2 = malloc(sizeof(Q) * np), *g2 = malloc(sizeof(Q) * (P->ng + 1)), *F2 = malloc(sizeof(Q) * N), *J2 = malloc(sizeof(Q) * N * N);
    double *X2 = malloc(sizeof(double) * 4 * W * N), *YB = malloc(sizeof(double) * 4 * W * N * N), pt[3 * W];
    C *A = malloc(sizeof(C) * N * N), *Y = malloc(sizeof(C) * N * N * W);
    if (!v2 || !g2 || !F2 || !J2 || !X2 || !YB || !A || !Y) rc = 2;
    for (int s = 0; s < n && !rc; s += W) {
        for (int q = 0; q < W; q++) {
            const int i = s + q < n ? s + q : n - 1;
            memcpy(X2 + 4 * q * N, X + 4 * (size_t)i * N, 4 * sizeof(double) * N);
            for (int j = 0; j < 3; j++) pt[3 * q + j] = p0[j] + H[j] * U[3 * i + j];
        }
        values2(P, X2, pt, F2, J2, v2, g2);
        if (inverses(N, J2, A, Y, YB)) { rc = 7; break; }
        for (int q = 0; q < W && s + q < n; q++) memcpy(YY + 4 * (size_t)(s + q) * N * N, YB + 4 * (size_t)q * N * N, 4 * sizeof(double) * N * N);
    }
    free(v2); free(g2); free(F2); free(J2); free(X2); free(YB); free(A); free(Y); free(P->dep); free(P->at);
    return rc;
}

/* the solution at the middle of the box alone: 2N pairs (h, l), the numbers themselves */
int middle(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *out, int N, const double *p0, const double *start, double *mid)
{
    Prog S = {np, N, op, a, b, out, kr, ki, 0, 0, 0}, *P = &S;
    if (N > MAXN || prepare(P)) return 2;
    int rc = 0, piv[MAXN];
    Z *v = malloc(sizeof(Z) * np), *g = malloc(sizeof(Z) * (P->ng + 1)), *F = malloc(sizeof(Z) * N), *J = malloc(sizeof(Z) * N * N);
    Q *v2 = malloc(sizeof(Q) * np), *g2 = malloc(sizeof(Q) * (P->ng + 1)), *F2 = malloc(sizeof(Q) * N);
    double *X2 = malloc(sizeof(double) * 4 * W * N), pt[3 * W];
    C *X = malloc(sizeof(C) * W * N), *A = malloc(sizeof(C) * N * N), b1[MAXN];
    if (!v || !g || !F || !J || !v2 || !g2 || !F2 || !X2 || !X || !A) { rc = 2; goto end; }
    for (int q = 0; q < W; q++) { for (int i = 0; i < N; i++) X[q * N + i] = (C){start[2 * i], start[2 * i + 1]}; for (int j = 0; j < 3; j++) pt[3 * q + j] = p0[j]; }
    if (!(newton(P, X, pt, 40, 1e-13, F, J, v, g) < 1e-9)) { rc = 3; goto end; }
    if (!(newton(P, X, pt, 12, 1e-12, F, J, v, g) < 1e-9)) { rc = 5; goto end; }
    for (int q = 0; q < W * N; q++) { X2[4 * q] = X[q].r; X2[4 * q + 1] = 0; X2[4 * q + 2] = X[q].i; X2[4 * q + 3] = 0; }
    for (int step = 0; step < 2; step++) {
        values2(P, X2, pt, F2, 0, v2, g2);
        if (!step) values(P, X, pt, F, J, v, g);
        for (int i = 0; i < N * N; i++) A[i] = (C){J[i].r[0], J[i].i[0]};
        for (int i = 0; i < N; i++) b1[i] = (C){F2[i].r.h[0], F2[i].i.h[0]};
        if (factor(N, A, piv)) { rc = 6; goto end; }
        back(N, A, piv, b1, 1);
        for (int q = 0; q < W; q++) for (int i = 0; i < N; i++) for (int c = 0; c < 2; c++) {
            double *x = X2 + 4 * (q * N + i) + 2 * c; const double y = c ? -b1[i].i : -b1[i].r, s = x[0] + y, z = s - x[0], e = ((x[0] - (s - z)) + (y - z)) + x[1]; x[0] = s + e; x[1] = e - (x[0] - s);
        }
    }
    for (int i = 0; i < 4 * N; i++) mid[i] = X2[i];
end:
    free(v); free(g); free(F); free(J); free(v2); free(g2); free(F2); free(X2); free(X); free(A); free(P->dep); free(P->at);
    return rc;
}

/* the inverse as the later programs took it: at the 6 x 6 x 6 points U6 of the box, with the unknowns out of the centre polynomials themselves.
   cen: 2N x 165 whole numbers (units 2^-64), M6: 216 x 165 monomials at the points, PY6: 20 x 216; o: 2 N N x 20 pairs in units 2^-64 */
int grid_inverse(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, const int *out, int N, const double *p0, const double *H, const double *cen,
                 const double *M6, const double *PY6, const double *U6, double *o)
{
    enum { NP = 216 };
    double *V = calloc((size_t)165 * 2 * N * 2, sizeof(double)), *X = malloc(sizeof(double) * 2 * N * NP * 2), *Z = malloc(sizeof(double) * NP * N * 4), *Y = malloc(sizeof(double) * NP * (size_t)N * N * 4);
    int rc = 2;
    if (V && X && Z && Y) {
        for (int c = 0; c < 2 * N; c++) for (int k = 0; k < 165; k++) V[2 * ((size_t)k * 2 * N + c)] = cen[(size_t)c * 165 + k] * 0x1p-64;
        rc = sums(NP, 165, 2 * N, M6, V, 1., X);
        for (int i = 0; i < NP; i++) for (int c = 0; c < 2 * N; c++) for (int h = 0; h < 2; h++) Z[2 * ((size_t)i * 2 * N + c) + h] = X[2 * ((size_t)c * NP + i) + h];
        if (!rc) rc = inverse_at(np, op, a, b, kr, ki, out, N, p0, H, NP, U6, Z, Y);
        if (!rc) rc = sums(20, NP, 2 * N * N, PY6, Y, 0x1p64, o);
    }
    free(V); free(X); free(Z); free(Y);
    return rc;
}

/* rows of K whole numbers (doubles, below 2^94) as fields of 12 bytes: twice the size, plus 1 for a negative number, lowest byte first */
void fields(int m, int K, const double *v, unsigned char *o)
{
    for (size_t i = 0; i < (size_t)m * K; i++) {
        const double a = fabs(v[i]), h = floor(a * 0x1p-63);
        uint64_t lo = (uint64_t)(a - h * 0x1p63) << 1 | (v[i] < 0), hi = (uint64_t)h;
        for (int b = 0; b < 8; b++) o[12 * i + b] = lo >> 8 * b & 255;
        for (int b = 0; b < 4; b++) o[12 * i + 8 + b] = hi >> 8 * b & 255;
    }
}
