/* points.c: the solution of the six equations of a chart at one pair of masses, near a start, and the inverse of the matrix of derivatives there, with 113-bit numbers;
   both as whole numbers at scale 2^60.  The equations are given as a graph (constants, variables 0 = m2, 1 = m3, 2 = 1/m3, 3 to 8 = unknowns, sums, products).
   gcc -O2 -shared -fPIC -ffp-contract=off points.c -o points.so                                                                                                      */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __float128 Q;
typedef struct { Q r, i; } CQ;
typedef struct { double r, i; } CD;
typedef struct { int op, a, b, m; } N;                       /* op: 0 constant a, 1 variable, 2 add, 4 mul;  m: which variables stand below */
typedef struct { int n, F[6]; N *v; CQ *u, *du; CD *w, *dw; } G;
G *eq_new(int n, const int32_t *v, const int32_t *F) {
    G *g = calloc(1, sizeof(G)); g->n = n; g->v = calloc(n, sizeof(N)); g->u = calloc(n, sizeof(CQ)); g->du = calloc(9 * (size_t)n, sizeof(CQ)); g->w = calloc(n, sizeof(CD)); g->dw = calloc(9 * (size_t)n, sizeof(CD));
    for (int i = 0; i < n; i++) { N *x = g->v + i; x->op = v[3 * i]; x->a = v[3 * i + 1]; x->b = v[3 * i + 2]; x->m = x->op == 0 ? 0 : x->op == 1 ? 1 << x->a : g->v[x->a].m | g->v[x->b].m; }
    memcpy(g->F, F, sizeof g->F); return g;
}
#define RUN(NAME, C, U, D) static void NAME(G *g, const C *x, int to) { /* values and derivatives by the unknowns 3..to-1 */ \
    for (int i = 0; i < g->n; i++) { const N *v = g->v + i; C *o = g->U + i, *d = g->D + 9 * i; const C *a = g->U + (v->op > 1 ? v->a : 0), *b = g->U + (v->op > 1 ? v->b : 0), *da = g->D + 9 * (v->op > 1 ? v->a : 0), *db = g->D + 9 * (v->op > 1 ? v->b : 0); switch (v->op) { \
        case 0: o->r = v->a; o->i = 0; for (int t = 3; t < to; t++) d[t].r = d[t].i = 0; break; \
        case 1: *o = x[v->a]; for (int t = 3; t < to; t++) { d[t].r = t == v->a; d[t].i = 0; } break; \
        case 2: o->r = a->r + b->r; o->i = a->i + b->i; for (int t = 3; t < to; t++) { d[t].r = da[t].r + db[t].r; d[t].i = da[t].i + db[t].i; } break; \
        case 4: o->r = a->r * b->r - a->i * b->i; o->i = a->r * b->i + a->i * b->r; for (int t = 3; t < to; t++) { C z = {0, 0}; \
                if (g->v[v->a].m >> t & 1) { z.r = da[t].r * b->r - da[t].i * b->i; z.i = da[t].r * b->i + da[t].i * b->r; } \
                if (g->v[v->b].m >> t & 1) { z.r += a->r * db[t].r - a->i * db[t].i; z.i += a->r * db[t].i + a->i * db[t].r; } d[t] = z; } break; } } }
RUN(runq, CQ, u, du)
RUN(rund, CD, w, dw)
#define INV(NAME, C, R, AB) static int NAME(C A[6][6], C I[6][6]) { /* inverse by elimination with pivots */ \
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { I[i][j].r = i == j; I[i][j].i = 0; } \
    for (int c = 0; c < 6; c++) { int p = c; R m = 0; for (int r = c; r < 6; r++) { R t = AB(A[r][c].r) + AB(A[r][c].i); if (t > m) { m = t; p = r; } } if (!(m > 0)) return 0; \
        if (p != c) for (int j = 0; j < 6; j++) { C t = A[c][j]; A[c][j] = A[p][j]; A[p][j] = t; t = I[c][j]; I[c][j] = I[p][j]; I[p][j] = t; } \
        R q = A[c][c].r * A[c][c].r + A[c][c].i * A[c][c].i; C v = {A[c][c].r / q, -A[c][c].i / q}; \
        for (int j = 0; j < 6; j++) { C t = A[c][j]; A[c][j].r = t.r * v.r - t.i * v.i; A[c][j].i = t.r * v.i + t.i * v.r; t = I[c][j]; I[c][j].r = t.r * v.r - t.i * v.i; I[c][j].i = t.r * v.i + t.i * v.r; } \
        for (int r = 0; r < 6; r++) if (r != c) { C f = A[r][c]; if (f.r == 0 && f.i == 0) continue; for (int j = 0; j < 6; j++) { C a = A[c][j], b = I[c][j]; A[r][j].r -= f.r * a.r - f.i * a.i; A[r][j].i -= f.r * a.i + f.i * a.r; I[r][j].r -= f.r * b.r - f.i * b.i; I[r][j].i -= f.r * b.i + f.i * b.r; } } } return 1; }
static inline Q abq(Q x) { return x < 0 ? -x : x; }
INV(invq, CQ, Q, abq)
INV(invd, CD, double, fabs)
static void put(Q x, int64_t *o) { x *= (Q)1152921504606846976.0; Q f = x < 0 ? x - 0.5Q : x + 0.5Q; __int128 z = (__int128)f; o[0] = (int64_t)(uint64_t)z; o[1] = (int64_t)(z >> 64); }   /* nearest whole number of x 2^60, low and high word */
static const int DD[6] = {2, 0, 2, 0, 1, 2};                 /* the i-th equation is multiplied by this power of m3 in the certificate */
/* m2, m3 at scale 2^60; x0: 12 doubles (re im ..); out: 12 numbers of the solution (re im ..), 72 of the inverse, row by row (re im ..), two words each; answer: size of the last step, or -1 */
double point(G *g, int64_t m2, int64_t m3, const double *x0, int64_t *out) {
    CQ x[9]; CD y[9]; memset(x, 0, sizeof x); memset(y, 0, sizeof y); x[0].r = (Q)m2 / (Q)1152921504606846976.0; x[1].r = (Q)m3 / (Q)1152921504606846976.0; x[2].r = 1 / x[1].r; for (int t = 0; t < 3; t++) y[t].r = (double)x[t].r; for (int j = 0; j < 6; j++) { y[3 + j].r = x0[2 * j]; y[3 + j].i = x0[2 * j + 1]; }
    CD A[6][6], B[6][6]; double last = 1;
    for (int it = 0; it < 60; it++) { rund(g, y, 9); for (int r = 0; r < 6; r++) for (int j = 0; j < 6; j++) A[r][j] = g->dw[9 * g->F[r] + 3 + j]; if (!invd(A, B)) return -1; double m = 0;
        for (int j = 0; j < 6; j++) { CD d = {0, 0}; for (int r = 0; r < 6; r++) { CD f = g->w[g->F[r]]; d.r += B[j][r].r * f.r - B[j][r].i * f.i; d.i += B[j][r].r * f.i + B[j][r].i * f.r; } y[3 + j].r -= d.r; y[3 + j].i -= d.i; double t = (fabs(d.r) + fabs(d.i)) / (1e-3 + fabs(y[3 + j].r) + fabs(y[3 + j].i)); if (!(t < 1e300)) return -1; if (t > m) m = t; }
        if (m < 1e-12 || (it > 14 && m < 1e-8)) break; if (it == 59) return -1; }
    for (int j = 3; j < 9; j++) { x[j].r = y[j].r; x[j].i = y[j].i; }
    for (int it = 0; it < 16; it++) { runq(g, x, 0); double m = 0;
        for (int j = 0; j < 6; j++) { CQ d = {0, 0}; for (int r = 0; r < 6; r++) { CQ f = g->u[g->F[r]]; d.r += (Q)B[j][r].r * f.r - (Q)B[j][r].i * f.i; d.i += (Q)B[j][r].r * f.i + (Q)B[j][r].i * f.r; } x[3 + j].r -= d.r; x[3 + j].i -= d.i; double t = (double)(abq(d.r) + abq(d.i)); if (t > m) m = t; } last = m; if (m < 1e-29) break; }
    runq(g, x, 9); CQ J[6][6], Y[6][6]; for (int r = 0; r < 6; r++) for (int j = 0; j < 6; j++) J[r][j] = g->du[9 * g->F[r] + 3 + j]; if (!invq(J, Y)) return -1; Q s[3] = {1, x[2].r, x[2].r * x[2].r};
    for (int j = 0; j < 6; j++) { put(x[3 + j].r, out + 4 * j); put(x[3 + j].i, out + 4 * j + 2); }
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { put(Y[i][j].r * s[DD[j]], out + 24 + 4 * (6 * i + j)); put(Y[i][j].i * s[DD[j]], out + 26 + 4 * (6 * i + j)); }
    return last;
}
