/* engine.c: the two inner loops of the program, called from engine.py.
 *
 * track():  Newton's method in double precision along a path of parameter points, many points at once.
 * tube():   the exact check of a tube in whole numbers (scale 2^60), the same operations that the kernel of Lean repeats.
 * values(): a program evaluated in the same exact arithmetic.
 * product(): one product.
 *
 * A "program" is a list of nodes; node i reads the places a[i], b[i] of earlier nodes and writes to place to[i] (a place is used
 * again when nobody reads it any more).
 * The order of the floating-point operations is part of the result (the texts hold the last digits), so this file must be
 * compiled without contraction to fused operations:  gcc -O3 -ffp-contract=off  (no -ffast-math). */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { FV, PV, CST, ADD, SUB, NEG, MUL, SMUL };

typedef __int128 i128;
typedef unsigned __int128 u128;
typedef int64_t i64;
typedef uint64_t u64;

typedef struct {
    int nodes, places;
    const int *op, *a, *b, *to, *out;           /* to: the place of the result; out: the places of the outputs */
    const double *cr, *ci;                      /* constants, and factors of SMUL (cr) */
    const i128 *cst;                            /* the same in units of 2^-60, factors as they are */
} program;

/* ------------------------------------------------------------------------------------------------ Newton's method */
#ifndef B
#define B 64            /* points in one block */
#endif
#define NMAX 8

typedef struct { double re[B], im[B]; } vec;

/* quotient by Smith's method */
static inline void divide(double *zr, double *zi, double ar, double ai, double br, double bi)
{
    double abr = br < 0 ? -br : br, abi = bi < 0 ? -bi : bi;
    int s = abr < abi;
    double p = s ? bi : br, q = s ? br : bi, u = s ? ai : ar, v = s ? ar : ai;
    double r = q / p, den = p + q * r, x = u + v * r, y = v - u * r;
    *zr = x / den;
    *zi = (s ? -y : y) / den;
}

static void nodes_at(const program *g, const double *z, const double *pv, const double *pc, int nv, int P, int p0, int nb, vec *w)
{
    for (int i = 0; i < g->nodes; i++) {
        int a = g->a[i], b = g->b[i];
        vec *v = w + g->to[i];
        const vec *x = w + a, *y = w + b;
        const double *s;
        double cr = g->cr[i], ci = g->ci[i];
        switch (g->op[i]) {
        case FV:
            s = z + 2 * ((size_t)a * P + p0);
            for (int q = 0; q < nb; q++) { v->re[q] = s[2 * q]; v->im[q] = s[2 * q + 1]; }
            break;
        case PV:
            if (a < nv) {                                      /* a parameter that moves with the point */
                s = pv + 2 * ((size_t)a * P + p0);
                for (int q = 0; q < nb; q++) { v->re[q] = s[2 * q]; v->im[q] = s[2 * q + 1]; }
            } else {
                s = pc + 2 * (a - nv);
                for (int q = 0; q < nb; q++) { v->re[q] = s[0]; v->im[q] = s[1]; }
            }
            break;
        case CST:
            for (int q = 0; q < nb; q++) { v->re[q] = cr; v->im[q] = ci; }
            break;
        case ADD:
            for (int q = 0; q < nb; q++) { v->re[q] = x->re[q] + y->re[q]; v->im[q] = x->im[q] + y->im[q]; }
            break;
        case SUB:
            for (int q = 0; q < nb; q++) { v->re[q] = x->re[q] - y->re[q]; v->im[q] = x->im[q] - y->im[q]; }
            break;
        case NEG:
            for (int q = 0; q < nb; q++) { v->re[q] = -x->re[q]; v->im[q] = -x->im[q]; }
            break;
        case MUL:
            for (int q = 0; q < nb; q++) {
                double ar = x->re[q], ai = x->im[q], br = y->re[q], bi = y->im[q];
                v->re[q] = ar * br - ai * bi;
                v->im[q] = ar * bi + ai * br;
            }
            break;
        case SMUL:
            for (int q = 0; q < nb; q++) { v->re[q] = cr * x->re[q]; v->im[q] = cr * x->im[q]; }
            break;
        }
    }
}

/* one step z -= J^-1 F at nb points: elimination with the largest |re| + |im| of the column as pivot */
static int step(int n, const int *out, const vec *w, double *z, int P, int p0, int nb)
{
    vec A[NMAX][NMAX], f[NMAX], d[NMAX], h;
    for (int r = 0; r < n; r++) {
        memcpy(&f[r], w + out[r], sizeof(vec));
        for (int c = 0; c < n; c++) memcpy(&A[r][c], w + out[n + r * n + c], sizeof(vec));
    }
    for (int k = 0; k < n; k++) {
        double best[B];
        int piv[B], other = 0;
        for (int q = 0; q < nb; q++) {
            double x = A[k][k].re[q], y = A[k][k].im[q];
            best[q] = (x < 0 ? -x : x) + (y < 0 ? -y : y);
            piv[q] = k;
        }
        for (int r = k + 1; r < n; r++)
            for (int q = 0; q < nb; q++) {
                double x = A[r][k].re[q], y = A[r][k].im[q], t = (x < 0 ? -x : x) + (y < 0 ? -y : y);
                int g = t > best[q];
                best[q] = g ? t : best[q];
                piv[q] = g ? r : piv[q];
            }
        for (int q = 0; q < nb; q++) {
            if (best[q] == 0.0) return 1;
            other |= piv[q] != k;
        }
        if (other)
            for (int q = 0; q < nb; q++)
                if (piv[q] != k) {
                    int r = piv[q];
                    double t;
                    for (int c = k; c < n; c++) {
                        t = A[k][c].re[q]; A[k][c].re[q] = A[r][c].re[q]; A[r][c].re[q] = t;
                        t = A[k][c].im[q]; A[k][c].im[q] = A[r][c].im[q]; A[r][c].im[q] = t;
                    }
                    t = f[k].re[q]; f[k].re[q] = f[r].re[q]; f[r].re[q] = t;
                    t = f[k].im[q]; f[k].im[q] = f[r].im[q]; f[r].im[q] = t;
                }
        for (int r = k + 1; r < n; r++) {
            for (int q = 0; q < nb; q++)
                divide(&h.re[q], &h.im[q], A[r][k].re[q], A[r][k].im[q], A[k][k].re[q], A[k][k].im[q]);
            for (int c = k + 1; c < n; c++)
                for (int q = 0; q < nb; q++) {
                    double ar = h.re[q], ai = h.im[q], br = A[k][c].re[q], bi = A[k][c].im[q];
                    A[r][c].re[q] -= ar * br - ai * bi;
                    A[r][c].im[q] -= ar * bi + ai * br;
                }
            for (int q = 0; q < nb; q++) {
                double ar = h.re[q], ai = h.im[q], br = f[k].re[q], bi = f[k].im[q];
                f[r].re[q] -= ar * br - ai * bi;
                f[r].im[q] -= ar * bi + ai * br;
            }
        }
    }
    for (int k = n - 1; k >= 0; k--) {
        h = f[k];
        for (int c = k + 1; c < n; c++)
            for (int q = 0; q < nb; q++) {
                double ar = A[k][c].re[q], ai = A[k][c].im[q], br = d[c].re[q], bi = d[c].im[q];
                h.re[q] -= ar * br - ai * bi;
                h.im[q] -= ar * bi + ai * br;
            }
        for (int q = 0; q < nb; q++)
            divide(&d[k].re[q], &d[k].im[q], h.re[q], h.im[q], A[k][k].re[q], A[k][k].im[q]);
    }
    for (int k = 0; k < n; k++) {
        double *s = z + 2 * ((size_t)k * P + p0);
        for (int q = 0; q < nb; q++) { s[2 * q] -= d[k].re[q]; s[2 * q + 1] -= d[k].im[q]; }
    }
    return 0;
}

/* outputs of g: n rows, then their n x n derivatives.  z: n x P numbers, changed in place; pv: steps x nv x P moving parameters,
 * pc: the fixed ones; `iters` steps of Newton at each of the `steps` places of the path; path (or 0): z after every place.
 * 0, or 1 at a matrix with a zero pivot */
int track(const program *g, int n, int P, int nv, int steps, const double *pv, const double *pc, double *z, int iters, double *path)
{
    vec *w;
    int bad = 0;
    if (n > NMAX || posix_memalign((void **)&w, 64, sizeof(vec) * (size_t)g->places)) return -1;
    for (int s = 0; s < steps && !bad; s++) {
        const double *ps = pv + 2 * (size_t)s * nv * P;
        for (int p0 = 0; p0 < P && !bad; p0 += B) {
            int nb = P - p0 < B ? P - p0 : B;
            for (int it = 0; it < iters && !bad; it++) {
                nodes_at(g, z, ps, pc, nv, P, p0, nb, w);
                bad = step(n, g->out, w, z, P, p0, nb);
            }
        }
        if (path) memcpy(path + 2 * (size_t)s * n * P, z, sizeof(double) * 2 * (size_t)n * P);
    }
    free(w);
    return bad;
}

/* ------------------------------------------------------------------------------------------------ exact arithmetic */
#define NK 84           /* monomials in three variables up to degree 6 */
#define NT 455          /* up to degree 12 */
#define SC 60           /* the unit is 2^-60 */
#define BIG ((u128)1 << 124)

/* the polynomial sum (re + i im) z^k 2^-60 on |z_1|, |z_2|, |z_3| <= 1; L >= sum of all |re| + |im|; e: bound of the rest */
typedef struct { i128 re[NK], im[NK]; u128 L, e; } model;

static int16_t slot[NK][NK];                    /* number of the product of two monomials; below NK: degree <= 6 */

void monomials(const int16_t *t) { memcpy(slot, t, sizeof slot); }

typedef struct { u64 w[4]; } u256;

static inline void add64(u256 *x, u128 v, int at)
{
    u128 c = (u128)x->w[at] + (u64)v;
    x->w[at] = (u64)c;
    c = (c >> 64) + (v >> 64);
    for (int k = at + 1; k < 4 && c; k++) { c += x->w[k]; x->w[k] = (u64)c; c >>= 64; }
}

static inline void addmul(u256 *x, u128 a, u128 b)
{
    u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
    add64(x, (u128)a0 * b0, 0);
    add64(x, (u128)a0 * b1, 1);
    add64(x, (u128)a1 * b0, 1);
    add64(x, (u128)a1 * b1, 2);
}

/* ceil(x / 2^60); -1 bits in *over if it does not fit */
static inline u128 up60(const u256 *x, int *over)
{
    u256 y = *x;
    add64(&y, ((u128)1 << SC) - 1, 0);
    u64 r0 = (y.w[0] >> SC) | (y.w[1] << (64 - SC)), r1 = (y.w[1] >> SC) | (y.w[2] << (64 - SC)), r2 = (y.w[2] >> SC) | (y.w[3] << (64 - SC));
    if (r2 || y.w[3] >> SC) *over = 1;
    return (u128)r1 << 64 | r0;
}

/* the bound of the rest of a product: `dropped` = the sum of the coefficients of degree > 6 */
static inline u128 rest(u256 dropped, u128 La, u128 ea, u128 Lb, u128 eb, int *over)
{
    addmul(&dropped, ea, Lb + eb);
    addmul(&dropped, eb, La);
    return up60(&dropped, over) + 2 * NK;
}

typedef struct { u128 a0; i128 a1, a2; } acc;   /* a0 + 2^64 a1 + 2^128 a2 */

static inline void put(acc *t, i128 p) { t->a0 += (u64)p; t->a1 += p >> 64; }

static inline void putbig(acc *t, i128 c, i128 d, int neg)
{
    u64 c0 = (u64)c, d0 = (u64)d;
    i64 c1 = (i64)(c >> 64), d1 = (i64)(d >> 64);
    u128 p00 = (u128)c0 * d0;
    i128 p01 = (i128)c0 * d1, p10 = (i128)d0 * c1, p11 = (i128)c1 * d1;
    if (neg) {
        t->a0 -= (u64)p00; t->a1 -= (i128)(u64)(p00 >> 64);
        t->a1 -= (i128)(u64)p01; t->a2 -= p01 >> 64;
        t->a1 -= (i128)(u64)p10; t->a2 -= p10 >> 64;
        t->a2 -= p11;
    } else {
        t->a0 += (u64)p00; t->a1 += (i128)(u64)(p00 >> 64);
        t->a1 += (i128)(u64)p01; t->a2 += p01 >> 64;
        t->a1 += (i128)(u64)p10; t->a2 += p10 >> 64;
        t->a2 += p11;
    }
}

/* 0: right and the guard (La + 1)(Lb + 1) < 2^183 holds; 1: right, but the guard fails; 2: too large for this file */
static int mul(model *r, const model *x, const model *y, u256 *dropped)
{
    int ix[NK], iy[NK], nx = 0, ny = 0, small = 1, over = 0;
    i64 xr[NK], xi[NK], yr[NK], yi[NK];
    static __thread acc R[NT], I[NT];
    u256 g = {{0}}, ks = {{0}}, dr = {{0}};
    if (x->L >= BIG || y->L >= BIG || x->e >= BIG || y->e >= BIG) return 2;
    addmul(&g, x->L + 1, y->L + 1);
    int fails = g.w[3] || g.w[2] >> 55;
    for (int k = 0; k < NK; k++) {
        if (x->re[k] || x->im[k]) {
            xr[nx] = (i64)x->re[k]; xi[nx] = (i64)x->im[k];
            small &= xr[nx] == x->re[k] && xi[nx] == x->im[k];
            ix[nx++] = k;
        }
        if (y->re[k] || y->im[k]) {
            yr[ny] = (i64)y->re[k]; yi[ny] = (i64)y->im[k];
            small &= yr[ny] == y->re[k] && yi[ny] == y->im[k];
            iy[ny++] = k;
        }
    }
    memset(R, 0, sizeof R);
    memset(I, 0, sizeof I);
    if (small) {
        for (int i = 0; i < nx; i++) {
            const int16_t *s = slot[ix[i]];
            i64 ar = xr[i], ai = xi[i];
            for (int j = 0; j < ny; j++) {
                int t = s[iy[j]];
                put(R + t, (i128)ar * yr[j] - (i128)ai * yi[j]);
                put(I + t, (i128)ar * yi[j] + (i128)ai * yr[j]);
            }
        }
    } else {
        for (int i = 0; i < nx; i++)
            for (int j = 0; j < ny; j++) {
                int t = slot[ix[i]][iy[j]];
                i128 ar = x->re[ix[i]], ai = x->im[ix[i]], br = y->re[iy[j]], bi = y->im[iy[j]];
                putbig(R + t, ar, br, 0); putbig(R + t, ai, bi, 1);
                putbig(I + t, ar, bi, 0); putbig(I + t, ai, br, 0);
            }
    }
    for (int part = 0; part < 2; part++) {
        acc *A = part ? I : R;
        i128 *o = part ? r->im : r->re;
        for (int t = 0; t < NT; t++) {
            u128 a0 = A[t].a0;                          /* a0 may have gone below zero by whole products: read it signed */
            i128 a1 = A[t].a1 + ((i128)a0 >> 64);
            i128 a2 = A[t].a2 + (a1 >> 64);
            u64 w0 = (u64)a0, w1 = (u64)a1, w2 = (u64)a2;
            i64 w3 = (i64)(a2 >> 64);
            if ((i64)w2 >> 63 != w3) return 2;
            if (t < NK) {                               /* rounded down to the unit */
                u64 f0 = (w0 >> SC) | (w1 << (64 - SC)), f1 = (w1 >> SC) | (w2 << (64 - SC));
                i64 f2 = (i64)w2 >> SC;
                if ((i64)f1 >> 63 != f2) return 2;
                o[t] = (i128)((u128)f1 << 64 | f0);
            }
            if (w3 < 0) {
                u128 c = (u128)(~w0) + 1;
                w0 = (u64)c; c = (c >> 64) + (u64)~w1;
                w1 = (u64)c; w2 = ~w2 + (u64)(c >> 64);
            }
            if (w2 >> 55) return 2;
            u256 *q = t < NK ? &ks : &dr;
            add64(q, (u128)w1 << 64 | w0, 0);
            add64(q, w2, 2);
        }
    }
    if (ks.w[3] || ks.w[2] >> 55 || dr.w[3] || dr.w[2] >> 55) return 2;
    if (dropped) *dropped = dr;
    r->e = rest(dr, x->L, x->e, y->L, y->e, &over);
    r->L = up60(&ks, &over) + 2 * NK;
    return over ? 2 : fails;
}

static inline u128 mag(i128 v) { return v < 0 ? (u128)-v : (u128)v; }

static u128 norm1(const model *x)
{
    u128 s = 0;
    for (int k = 0; k < NK; k++) s += mag(x->re[k]) + mag(x->im[k]);
    return s;
}

/* what the bound of the rest of a product hangs on */
typedef struct { u256 dropped; u128 La, Lb; } term;

static int run(const program *g, const model *fv, const model *pv, model *v, term *t)
{
    int bad = 0;
    for (int i = 0; i < g->nodes && bad < 2; i++) {
        const i128 *c = g->cst + 2 * i;
        model *r = v + g->to[i];
        const model *x = v + g->a[i], *y = v + g->b[i];
        switch (g->op[i]) {
        case FV: *r = fv[g->a[i]]; break;
        case PV: *r = pv[g->a[i]]; break;
        case CST:
            memset(r, 0, sizeof *r);
            r->re[0] = c[0]; r->im[0] = c[1];
            r->L = mag(c[0]) + mag(c[1]);
            break;
        case ADD:
            for (int k = 0; k < NK; k++) { r->re[k] = x->re[k] + y->re[k]; r->im[k] = x->im[k] + y->im[k]; }
            r->L = x->L + y->L; r->e = x->e + y->e;
            break;
        case SUB:
            for (int k = 0; k < NK; k++) { r->re[k] = x->re[k] - y->re[k]; r->im[k] = x->im[k] - y->im[k]; }
            r->L = x->L + y->L; r->e = x->e + y->e;
            break;
        case NEG:
            for (int k = 0; k < NK; k++) { r->re[k] = -x->re[k]; r->im[k] = -x->im[k]; }
            r->L = x->L; r->e = x->e;
            break;
        case MUL: {
            if (t) { t[i].La = x->L; t[i].Lb = y->L; }
            int k = mul(r, x, y, t ? &t[i].dropped : 0);
            bad = k > bad ? k : bad;
            break;
        }
        case SMUL: {
            u128 m = mag(c[0]);
            if (m >> 20 || x->L >> 104 || x->e >> 104) return 2;
            for (int k = 0; k < NK; k++) { r->re[k] = c[0] * x->re[k]; r->im[k] = c[0] * x->im[k]; }
            r->L = m * x->L; r->e = m * x->e;
            break;
        }
        default: return 2;
        }
        if (r->L >= BIG || r->e >= BIG) return 2;
    }
    return bad;
}

/* the bounds of the rests once more for other bounds of the unknowns: nothing else changes */
static int run_rests(const program *g, const u128 *fe, const model *pv, const term *t, u128 *e)
{
    int over = 0;
    for (int i = 0; i < g->nodes; i++) {
        u128 x = 0, y = 0, z;
        int o = g->op[i];
        if (o >= ADD) x = e[g->a[i]];
        if (o == ADD || o == SUB || o == MUL) y = e[g->b[i]];
        z = o == FV ? fe[g->a[i]] : o == PV ? pv[g->a[i]].e : o == CST ? 0 : o == NEG ? x : o == SMUL ? mag(g->cst[2 * i]) * x
          : o == MUL ? rest(t[i].dropped, t[i].La, x, t[i].Lb, y, &over) : x + y;
        if (z >= BIG || over) return 2;
        e[g->to[i]] = z;
    }
    return 0;
}

int product(model *r, const model *x, const model *y) { return mul(r, x, y, 0); }

int values(const program *g, const model *fv, const model *pv, int no, model *res)
{
    model *v = malloc(sizeof(model) * (size_t)g->places);
    if (!v) return 3;
    int c = run(g, fv, pv, v, 0);
    if (c < 2) for (int k = 0; k < no; k++) res[k] = v[g->out[k]];
    free(v);
    return c;
}

/* the sum over j of Y[j] times v[at[j]] (at[j] = out[j * stride]) */
static int combine(int n, const model *Y, const model *v, const int *out, int stride, model *s, term *t)
{
    int bad = 0;
    model p;
    memset(s, 0, sizeof *s);
    for (int j = 0; j < n; j++) {
        const model *y = v + out[j * stride];
        if (t) { t[j].La = Y[j].L; t[j].Lb = y->L; }
        int c = mul(&p, Y + j, y, t ? &t[j].dropped : 0);
        if (c == 2) return 2;
        bad |= c;
        for (int k = 0; k < NK; k++) { s->re[k] += p.re[k]; s->im[k] += p.im[k]; }
        s->L += p.L; s->e += p.e;
        if (s->L >= BIG || s->e >= BIG) return 2;
    }
    return bad;
}

/* Radii of a tube.  c: the centre (n models), Y: n x n models, F: the n equations, J: their n x n derivatives.
 *   rho_i >= |(Y F(c))_i|,   b_ij >= |(1 - Y J)_ij| on the tube with the radii rad,   wanted: rho_i + sum_j b_ij rad_j < rad_i.
 * Starts with radii of 2^20 units and takes 27/20 of the left side as the next radii; with tries = 0 the radii in rad are asked once.
 * 0: found, in rad; 1: not within `tries` steps; 2: numbers too large for this file; 3: no memory */
int tube(int n, const program *F, const program *J, const model *c, const model *Y, const model *pv, int tries, u128 *rad)
{
    model in[NMAX], s, *v;
    term *t, sums[NMAX * NMAX][NMAX];
    u128 *e, rho[NMAX], size[NMAX * NMAX], bound[NMAX * NMAX];
    int code = 1;
    if (n < 1 || n > NMAX) return 3;
    v = malloc(sizeof(model) * (size_t)(F->places > J->places ? F->places : J->places));
    t = malloc(sizeof(term) * (size_t)J->nodes);
    e = malloc(sizeof(u128) * (size_t)J->places);
    if (!v || !t || !e) { code = 3; goto end; }
    int bad = run(F, c, pv, v, 0);
    for (int i = 0; i < n && bad < 2; i++) {
        int g = combine(n, Y + i * n, v, F->out, 1, &s, 0);
        bad = g > bad ? g : bad;
        rho[i] = norm1(&s) + s.e;
    }
    int given = tries == 0;                     /* the radii in rad are asked once */
    for (int i = 0; i < n && !given; i++) rad[i] = (u128)1 << 20;
    for (int k = 0; k < tries + given && !bad; k++) {
        if (k == 0) {
            memcpy(in, c, sizeof(model) * (size_t)n);
            for (int i = 0; i < n; i++) in[i].e += rad[i];
            bad = run(J, in, pv, v, t);
            for (int i = 0; i < n && !bad; i++)
                for (int j = 0; j < n && !bad; j++) {
                    bad = combine(n, Y + i * n, v, J->out + j, n, &s, sums[i * n + j]);
                    for (int q = 0; q < NK; q++) { s.re[q] = -s.re[q]; s.im[q] = -s.im[q]; }
                    if (i == j) s.re[0] += (i128)1 << SC;
                    size[i * n + j] = norm1(&s);
                    bound[i * n + j] = size[i * n + j] + s.e;
                }
        } else {
            u128 fe[NMAX];
            int over = 0;
            for (int i = 0; i < n; i++) fe[i] = c[i].e + rad[i];
            bad = run_rests(J, fe, pv, t, e);
            for (int i = 0; i < n * n && !bad; i++) {
                bound[i] = size[i];
                for (int q = 0; q < n; q++) {
                    const term *m = &sums[i][q];
                    bound[i] += rest(m->dropped, m->La, Y[i / n * n + q].e, m->Lb, e[J->out[q * n + i % n]], &over);
                }
                if (over || bound[i] >= BIG) bad = 2;
            }
        }
        if (bad) break;
        int good = 1, stop = 0;
        u128 next[NMAX];
        for (int i = 0; i < n; i++) {
            u256 q = {{0}};
            for (int j = 0; j < n; j++) addmul(&q, bound[i * n + j], rad[j]);
            if (q.w[3] || q.w[2] >> 40 || rho[i] >> 100) { good = 0; stop = 1; break; }
            u128 whole = ((u128)q.w[2] << 68) | ((u128)q.w[1] << 4) | (q.w[0] >> SC);
            /* rho 2^60 + q < rad 2^60 */
            good &= rho[i] < rad[i] && whole < rad[i] - rho[i];
            next[i] = (rho[i] + whole) * 27 / 20 + 1;
            stop |= next[i] > (u128)64 << SC;
        }
        if (good) { code = 0; break; }
        if (stop) break;
        memcpy(rad, next, sizeof(u128) * (size_t)n);
    }
    if (bad > 1) code = 2;
end:
    free(v); free(t); free(e);
    return code;
}
