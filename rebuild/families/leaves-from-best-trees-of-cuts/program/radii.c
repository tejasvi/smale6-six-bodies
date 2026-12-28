/* radii.c: the twelve radii of a leaf, in whole numbers at scale 2^80.
   The equations of a chart and their divided differences are given as a graph.  A quantity is  c + sum l_t q_t + sum Q_st q_s q_t + error,  |q_t| <= h_t, with whole numbers c, l, Q and a
   bound e of the error; all divisions round down in c, l, Q and up in e.  The preconditioner Y is affine in q.  Starting from radii 1 the radii grow by a quarter until the test
   mag(Y F)_a 2^80 + sum_b mag(1 - Y S)_ab r_b < r_a 2^80  holds in every row.  (c, l, Q do not depend on the radii, so they are computed once.)
   gcc -std=c23 -O2 -shared -fPIC radii.c -o radii.so    (needs _BitInt: gcc 14 or later, clang 16 or later)                                                                          */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#define W 384
typedef signed _BitInt(W) Z;
#define SH 80
typedef struct { Z c, l[3], q[6], e, la, qa; } T;           /* la, qa: magnitudes of the linear and quadratic parts */
typedef struct { T r, i; } C;
typedef struct { int op, a, b; } N;                          /* op: 0 constant, 1 variable, 2 add, 3 sub, 4 mul, 5 neg, 6 conj */
typedef struct { int n, nf; N *v; Z *k; int F[6], S[36]; C *u; Z *g; char *need; } G;
static const int PS[6] = {0,0,0,1,1,2}, PT[6] = {0,1,2,1,2,2};
static inline Z ab(Z a) { return a < 0 ? -a : a; }
static inline Z up(Z a) { return -((-a) >> SH); }
static inline Z up2(Z a) { return -((-a) >> (2 * SH)); }
static Z rd(const uint64_t *p) { Z z = (Z)(int64_t)p[2]; z = (z << 64) | (Z)(unsigned _BitInt(W))p[1]; z = (z << 64) | (Z)(unsigned _BitInt(W))p[0]; return z; }
static void mags(T *x, const Z *h) { Z s = 0; for (int t = 0; t < 3; t++) s += ab(x->l[t]) * h[t]; x->la = up(s); s = 0; for (int p = 0; p < 6; p++) if (x->q[p] != 0) s += ab(x->q[p]) * (h[PS[p]] * h[PT[p]]); x->qa = up2(s); }
static void mulc(T *o, const T *a, const T *b) {              /* c, l, Q of a product */
    o->c = (a->c * b->c) >> SH;
    for (int t = 0; t < 3; t++) o->l[t] = (a->c * b->l[t] + b->c * a->l[t]) >> SH;
    for (int p = 0; p < 6; p++) { int s = PS[p], t = PT[p]; Z x = a->l[s] * b->l[t]; if (s != t) x += a->l[t] * b->l[s]; if (b->q[p] != 0) x += a->c * b->q[p]; if (a->q[p] != 0) x += b->c * a->q[p]; o->q[p] = x >> SH; }
}
static inline Z mule(const T *a, const T *b, Z hq) {          /* error of a product */
    Z A = a->la + a->qa, B = b->la + b->qa;
    return up((ab(a->c) + A + a->e) * b->e + (ab(b->c) + B) * a->e + A * B - a->la * b->la) + 1 + hq;
}
static inline void lin(T *o, const T *a, const T *b, int sg) { if (sg > 0) { o->c = a->c + b->c; for (int t = 0; t < 3; t++) o->l[t] = a->l[t] + b->l[t]; for (int p = 0; p < 6; p++) o->q[p] = a->q[p] + b->q[p]; } else { o->c = a->c - b->c; for (int t = 0; t < 3; t++) o->l[t] = a->l[t] - b->l[t]; for (int p = 0; p < 6; p++) o->q[p] = a->q[p] - b->q[p]; } }
static inline void neg(T *o, const T *a) { o->c = -a->c; for (int t = 0; t < 3; t++) o->l[t] = -a->l[t]; for (int p = 0; p < 6; p++) o->q[p] = -a->q[p]; o->e = a->e; o->la = a->la; o->qa = a->qa; }
/* graph: n nodes, each 3 ints; constants: 2 x 3 words a node; roots: 6 rows, 36 slopes (row by row) */
G *graph_new(int n, const int32_t *v, const uint64_t *k, const int32_t *F, const int32_t *S) {
    G *g = calloc(1, sizeof(G)); g->n = n; g->v = malloc(n * sizeof(N)); g->k = aligned_alloc(64, (2 * (size_t)n * sizeof(Z) + 63) / 64 * 64); g->u = aligned_alloc(64, ((size_t)n * sizeof(C) + 63) / 64 * 64);
    for (int i = 0; i < n; i++) { g->v[i] = (N){v[3 * i], v[3 * i + 1], v[3 * i + 2]}; g->k[2 * i] = rd(k + 6 * i); g->k[2 * i + 1] = rd(k + 6 * i + 3); }
    memcpy(g->F, F, sizeof g->F); memcpy(g->S, S, sizeof g->S); return g;
}
void graph_free(G *g) { free(g->v); free(g->k); free(g->u); free(g); }
static void epass(G *g, const Z *r, Z hq) {                   /* errors of all nodes for the radii r (12 numbers) */
    for (int i = 0; i < g->n; i++) { N *v = g->v + i; C *o = g->u + i, *a = g->u + v->a, *b = g->u + v->b; switch (v->op) {
        case 0: o->r.e = o->i.e = 0; break;
        case 1: if (v->a < 3 || v->a >= 9) o->r.e = o->i.e = 0; else { o->r.e = r[v->a - 3]; o->i.e = r[v->a + 3]; } break;
        case 2: case 3: o->r.e = a->r.e + b->r.e; o->i.e = a->i.e + b->i.e; break;
        case 4: { Z x = mule(&a->r, &b->r, hq), y = mule(&a->i, &b->i, hq), z = mule(&a->r, &b->i, hq), w = mule(&a->i, &b->r, hq); o->r.e = x + y; o->i.e = z + w; } break;
        case 5: case 6: o->r.e = a->r.e; o->i.e = a->i.e; break; } }
}
/* in: 642 numbers of 3 words (pc h cR cI rR rI V Y Y1, rR rI are not read); out: 12 numbers of 3 words; answer: rounds used, or -1 */
int radii(G *g, const uint64_t *in, uint64_t *out) {
    static _Thread_local T YT[12][12], ST[12][12], FT[12]; static _Thread_local Z YF[12], M[12][12], Al[12][12], Be[12][12][12], MC[12][12]; Z h[3], pc[3], r[12], T_[12];
    for (int t = 0; t < 3; t++) { pc[t] = rd(in + 3 * t); h[t] = rd(in + 3 * (3 + t)); }
    const uint64_t *c0 = in + 18, *V = in + 90, *Y = in + 198, *Y1 = in + 630;
    Z hq = 0; for (int t = 0; t < 3; t++) hq += up(h[t]) + 1; for (int p = 0; p < 6; p++) hq += up2(h[PS[p]] * h[PT[p]]) + 1;
    for (int i = 0; i < g->n; i++) { N *v = g->v + i; C *o = g->u + i, *a = g->u + v->a, *b = g->u + v->b; switch (v->op) {
        case 0: memset(o, 0, sizeof *o); o->r.c = g->k[2 * i]; o->i.c = g->k[2 * i + 1]; break;
        case 1: memset(o, 0, sizeof *o); if (v->a < 3) { o->r.c = pc[v->a]; o->r.l[v->a] = (Z)1 << SH; } else if (v->a < 9) { int j = v->a - 3; o->r.c = rd(c0 + 3 * j); o->i.c = rd(c0 + 3 * (6 + j)); for (int t = 0; t < 3; t++) { o->r.l[t] = rd(V + 3 * (3 * j + t)); o->i.l[t] = rd(V + 3 * (3 * (6 + j) + t)); } } break;
        case 2: lin(&o->r, &a->r, &b->r, 1); lin(&o->i, &a->i, &b->i, 1); break;
        case 3: lin(&o->r, &a->r, &b->r, -1); lin(&o->i, &a->i, &b->i, -1); break;
        case 4: { T x, y; mulc(&x, &a->r, &b->r); mulc(&y, &a->i, &b->i); lin(&o->r, &x, &y, -1); mulc(&x, &a->r, &b->i); mulc(&y, &a->i, &b->r); lin(&o->i, &x, &y, 1); } break;
        case 5: neg(&o->r, &a->r); neg(&o->i, &a->i); break;
        case 6: o->r = a->r; neg(&o->i, &a->i); break; }
        mags(&o->r, h); mags(&o->i, h); }
    for (int a = 0; a < 12; a++) for (int c = 0; c < 12; c++) { T *y = &YT[a][c]; memset(y, 0, sizeof *y); y->c = rd(Y + 3 * (12 * a + c)); for (int t = 0; t < 3; t++) y->l[t] = rd(Y1 + 3 * (144 * t + 12 * a + c)); mags(y, h); Al[a][c] = ab(y->c) + y->la; }
    for (int j = 0; j < 12; j++) r[j] = 0;
    epass(g, r, hq);                                          /* F at the centre: no radii */
    for (int c = 0; c < 12; c++) FT[c] = c < 6 ? g->u[g->F[c]].r : g->u[g->F[c - 6]].i;
    for (int a = 0; a < 12; a++) { T s, x, y; memset(&s, 0, sizeof s); for (int c = 0; c < 12; c++) { mulc(&x, &YT[a][c], &FT[c]); x.e = mule(&YT[a][c], &FT[c], hq); lin(&y, &s, &x, 1); y.e = s.e + x.e; s = y; } mags(&s, h); YF[a] = ab(s.c) + s.la + s.qa + s.e; }
    for (int c = 0; c < 12; c++) for (int b = 0; b < 12; b++) { C *s = g->u + g->S[(c % 6) * 6 + b % 6]; T *o = &ST[c][b]; if (c < 6) { if (b < 6) *o = s->r; else neg(o, &s->i); } else *o = b < 6 ? s->i : s->r; }
    for (int a = 0; a < 12; a++) for (int b = 0; b < 12; b++) { T s, x, y; memset(&s, 0, sizeof s); for (int c = 0; c < 12; c++) { mulc(&x, &YT[a][c], &ST[c][b]); lin(&y, &s, &x, 1); s = y; Be[a][b][c] = YT[a][c].la * ST[c][b].qa; } neg(&x, &s); if (a == b) x.c += (Z)1 << SH; mags(&x, h); MC[a][b] = ab(x.c) + x.la + x.qa; }
    for (int j = 0; j < 12; j++) r[j] = 1;
    for (int it = 0; it < 40; it++) {
        epass(g, r, hq); int ok = 1;
        for (int c = 0; c < 6; c++) for (int b = 0; b < 6; b++) { C *s = g->u + g->S[c * 6 + b]; ST[c][b].e = s->r.e; ST[c][b + 6].e = s->i.e; ST[c + 6][b].e = s->i.e; ST[c + 6][b + 6].e = s->r.e; }
        for (int a = 0; a < 12; a++) { Z t = YF[a] << SH; for (int b = 0; b < 12; b++) { Z e = 0; for (int c = 0; c < 12; c++) e += up(Al[a][c] * ST[c][b].e + Be[a][b][c]) + 1 + hq; t += (MC[a][b] + e) * r[b]; } T_[a] = t; if (!(t < (r[a] << SH))) ok = 0; }
        if (ok) { for (int j = 0; j < 12; j++) { Z z = r[j]; out[3 * j] = (uint64_t)(unsigned _BitInt(W))z; out[3 * j + 1] = (uint64_t)(unsigned _BitInt(W))(z >> 64); out[3 * j + 2] = (uint64_t)(unsigned _BitInt(W))(z >> 128); } return it + 1; }
        if (it >= 8) { double w = 0; for (int a = 0; a < 12; a++) { double x = (double)(T_[a] >> 40) / (double)((r[a] << SH) >> 40); if (x > w) w = x; } if (w > 1e6) return -1; }
        for (int a = 0; a < 12; a++) { Z x = (1250 * T_[a]) / ((Z)1000 << SH) + 1; if (x > r[a]) r[a] = x; }
    }
    return -1;
}
