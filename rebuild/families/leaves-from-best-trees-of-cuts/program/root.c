/* root.c: the zero of the six equations of a chart near a start, with 113-bit numbers, and the first derivatives there, rounded to double.
   The equations are given as a graph (constants p/q, variables 0 to 2 = parameters, 3 to 8 = unknowns, sums, products).  Newton's method in double first, then corrections with
   residuals in 113 bits.                    gcc -O2 -shared -fPIC -ffp-contract=off root.c -o root.so                                                                              */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __float128 Q;
typedef struct { Q r, i; } CQ;
typedef struct { double r, i; } CD;
typedef struct { int op, a, b, m; } N;                       /* op: 0 constant, 1 variable, 2 add, 4 mul;  m: which variables stand below */
typedef struct { int n, F[6]; N *v; CQ *k, *u, *du; CD *kd, *w, *dw; } G;
G *eq_new(int n, const int32_t *v, const int64_t *k, const int32_t *F) {
    G *g = calloc(1, sizeof(G)); g->n = n; g->v = calloc(n, sizeof(N)); g->k = calloc(n, sizeof(CQ)); g->u = calloc(n, sizeof(CQ)); g->du = calloc(9 * (size_t)n, sizeof(CQ)); g->kd = calloc(n, sizeof(CD)); g->w = calloc(n, sizeof(CD)); g->dw = calloc(9 * (size_t)n, sizeof(CD));
    for (int i = 0; i < n; i++) { N *x = g->v + i; x->op = v[3 * i]; x->a = v[3 * i + 1]; x->b = v[3 * i + 2]; x->m = x->op == 0 ? 0 : x->op == 1 ? 1 << x->a : g->v[x->a].m | g->v[x->b].m;
        if (x->op == 0) { g->k[i].r = (Q)k[4 * i] / (Q)k[4 * i + 1]; g->k[i].i = (Q)k[4 * i + 2] / (Q)k[4 * i + 3]; g->kd[i].r = (double)g->k[i].r; g->kd[i].i = (double)g->k[i].i; } }
    memcpy(g->F, F, sizeof g->F); return g;
}
#define RUN(NAME, C, K, U, D) static void NAME(G *g, const C *x, int from, int to) { /* values and derivatives by the variables from..to-1 */ \
    for (int i = 0; i < g->n; i++) { const N *v = g->v + i; C *o = g->U + i, *d = g->D + 9 * i; const C *a = g->U + v->a, *b = g->U + v->b, *da = g->D + 9 * v->a, *db = g->D + 9 * v->b; switch (v->op) { \
        case 0: *o = g->K[i]; for (int t = from; t < to; t++) d[t].r = d[t].i = 0; break; \
        case 1: *o = x[v->a]; for (int t = from; t < to; t++) { d[t].r = t == v->a; d[t].i = 0; } break; \
        case 2: o->r = a->r + b->r; o->i = a->i + b->i; for (int t = from; t < to; t++) { d[t].r = da[t].r + db[t].r; d[t].i = da[t].i + db[t].i; } break; \
        case 4: o->r = a->r * b->r - a->i * b->i; o->i = a->r * b->i + a->i * b->r; for (int t = from; t < to; t++) { C z = {0, 0}; \
                if (g->v[v->a].m >> t & 1) { z.r = da[t].r * b->r - da[t].i * b->i; z.i = da[t].r * b->i + da[t].i * b->r; } \
                if (g->v[v->b].m >> t & 1) { z.r += a->r * db[t].r - a->i * db[t].i; z.i += a->r * db[t].i + a->i * db[t].r; } d[t] = z; } break; } } }
RUN(runq, CQ, k, u, du)
RUN(rund, CD, kd, w, dw)
static int solve(CD A[6][6], CD *b) {                         /* elimination with pivots; b becomes the solution */
    for (int c = 0; c < 6; c++) { int p = c; double m = 0; for (int r = c; r < 6; r++) { double t = hypot(A[r][c].r, A[r][c].i); if (t > m) { m = t; p = r; } } if (!(m > 0)) return 0;
        if (p != c) { for (int j = 0; j < 6; j++) { CD t = A[c][j]; A[c][j] = A[p][j]; A[p][j] = t; } CD t = b[c]; b[c] = b[p]; b[p] = t; }
        double q = A[c][c].r * A[c][c].r + A[c][c].i * A[c][c].i; CD iv = {A[c][c].r / q, -A[c][c].i / q};
        for (int r = 0; r < 6; r++) if (r != c && (A[r][c].r != 0 || A[r][c].i != 0)) { CD f = {A[r][c].r * iv.r - A[r][c].i * iv.i, A[r][c].r * iv.i + A[r][c].i * iv.r}; for (int j = c; j < 6; j++) { A[r][j].r -= f.r * A[c][j].r - f.i * A[c][j].i; A[r][j].i -= f.r * A[c][j].i + f.i * A[c][j].r; } b[r].r -= f.r * b[c].r - f.i * b[c].i; b[r].i -= f.r * b[c].i + f.i * b[c].r; } }
    for (int c = 0; c < 6; c++) { double q = A[c][c].r * A[c][c].r + A[c][c].i * A[c][c].i; CD t = b[c]; b[c].r = (t.r * A[c][c].r + t.i * A[c][c].i) / q; b[c].i = (t.i * A[c][c].r - t.r * A[c][c].i) / q; } return 1;
}
static void put(Q x, uint64_t *o) {                           /* nearest whole number of x 2^80, 3 words */
    int neg = x < 0; if (neg) x = -x; x *= (Q)((unsigned __int128)1 << 80); Q hi = 0; unsigned __int128 h = (unsigned __int128)(x / (Q)((unsigned __int128)1 << 64)); hi = (Q)h * (Q)((unsigned __int128)1 << 64); Q lo = x - hi; if (lo < 0) { h -= 1; lo += (Q)((unsigned __int128)1 << 64); }
    unsigned __int128 l = (unsigned __int128)lo; Q f = lo - (Q)l; if (f > 0.5Q || (f == 0.5Q && (l & 1))) l++; h += l >> 64; uint64_t w0 = (uint64_t)l, w1 = (uint64_t)h, w2 = (uint64_t)(h >> 64);
    if (neg) { w0 = ~w0 + 1; w1 = ~w1 + (w0 == 0); w2 = ~w2 + (w0 == 0 && w1 == 0); } o[0] = w0; o[1] = w1; o[2] = w2;
}
static Q get(const uint64_t *p) { __int128 h = ((__int128)(int64_t)p[2] << 64) | p[1]; return ((Q)h * (Q)((unsigned __int128)1 << 64) + (Q)p[0]) / (Q)((unsigned __int128)1 << 80); }
/* in: pc 3 x 3 words, x0 12 doubles (re im ..); out: centre 12 x 3 words (6 re, 6 im), xf 12 doubles (re im ..), J 72 doubles, P 36 doubles, sq: the zero in 113 bits (12 numbers re im); answer: size of the last correction, or -1 */
double zero(G *g, const uint64_t *pc, const double *x0, uint64_t *c, double *xf, double *J, double *P) {
    CQ x[9]; CD y[9]; memset(x, 0, sizeof x); memset(y, 0, sizeof y); double last = 0; for (int t = 0; t < 3; t++) { x[t].r = get(pc + 3 * t); y[t].r = (double)x[t].r; } for (int j = 0; j < 6; j++) { y[3 + j].r = x0[2 * j]; y[3 + j].i = x0[2 * j + 1]; }
    CD A[6][6], B[6][6], b[6];
    for (int it = 0; it < 40; it++) { rund(g, y, 3, 9); double m = 0, s = 1; for (int r = 0; r < 6; r++) { b[r] = g->w[g->F[r]]; for (int j = 0; j < 6; j++) A[r][j] = g->dw[9 * g->F[r] + 3 + j]; } if (!solve(A, b)) return -1;
        for (int j = 0; j < 6; j++) { y[3 + j].r -= b[j].r; y[3 + j].i -= b[j].i; double t = fmax(fabs(b[j].r), fabs(b[j].i)), z = fmax(fabs(y[3 + j].r), fabs(y[3 + j].i)); if (!(t < 1e300)) return -1; if (t > m) m = t; if (z > s) s = z; } if (m < 1e-12 * s || (it > 12 && m < 1e-9 * s)) break; if (it == 39) return -1; }
    rund(g, y, 3, 9); for (int r = 0; r < 6; r++) for (int j = 0; j < 6; j++) B[r][j] = g->dw[9 * g->F[r] + 3 + j];
    for (int j = 3; j < 9; j++) { x[j].r = y[j].r; x[j].i = y[j].i; }
    for (int it = 0; it < 12; it++) { runq(g, x, 0, 0); Q s = 0; for (int r = 0; r < 6; r++) { Q a = g->u[g->F[r]].r, d = g->u[g->F[r]].i; if (a < 0) a = -a; if (d < 0) d = -d; if (a > s) s = a; if (d > s) s = d; } if (s == 0) { last = 0; break; }
        for (int r = 0; r < 6; r++) { b[r].r = (double)(g->u[g->F[r]].r / s); b[r].i = (double)(g->u[g->F[r]].i / s); } memcpy(A, B, sizeof A); if (!solve(A, b)) return -1; double m = 0;
        for (int j = 0; j < 6; j++) { x[3 + j].r -= s * (Q)b[j].r; x[3 + j].i -= s * (Q)b[j].i; double t = (double)s * fmax(fabs(b[j].r), fabs(b[j].i)); if (t > m) m = t; } last = m; if (m < 1e-31) break; }
    runq(g, x, 0, 9);
    for (int j = 0; j < 6; j++) { put(x[3 + j].r, c + 3 * j); put(x[3 + j].i, c + 18 + 3 * j); xf[2 * j] = (double)x[3 + j].r; xf[2 * j + 1] = (double)x[3 + j].i; }
    for (int r = 0; r < 6; r++) { for (int j = 0; j < 6; j++) { CQ z = g->du[9 * g->F[r] + 3 + j]; J[2 * (6 * r + j)] = (double)z.r; J[2 * (6 * r + j) + 1] = (double)z.i; } for (int t = 0; t < 3; t++) { CQ z = g->du[9 * g->F[r] + t]; P[2 * (3 * r + t)] = (double)z.r; P[2 * (3 * r + t) + 1] = (double)z.i; } }
    return last;
}
