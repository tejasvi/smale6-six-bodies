/* bounds.c: exact bounds in whole numbers. A polynomial in two parameters (row a = coefficients of s^a t^b, complex whole numbers at 2^-60) comes with a remainder; products are cut at a total degree, what is cut off and what is
   lost by rounding goes into the remainder. The shapes of the lists (also of rows with zeros only) count, because every rounded coefficient adds 2 to the remainder. */
#include <stdint.h>
#include <string.h>
typedef __int128 I; typedef unsigned __int128 U; typedef struct { U lo; I hi; } W;            /* W: 256 bits, two's complement */
#define R 18
typedef struct { int n, len[R]; I c[R][R][2]; U e; } P;
static inline U ab(I x) { return x < 0 ? -(U)x : (U)x; }
static inline W umul(U a, U b) { uint64_t a0 = a, a1 = a >> 64, b0 = b, b1 = b >> 64; U p = (U)a0 * b0, q = (U)a0 * b1, r = (U)a1 * b0, s = (U)a1 * b1, m = (p >> 64) + (uint64_t)q + (uint64_t)r; W z; z.lo = (m << 64) | (uint64_t)p; z.hi = (I)(s + (q >> 64) + (r >> 64) + (m >> 64)); return z; }
static inline void add(W *a, W b) { U l = a->lo + b.lo; a->hi += b.hi + (l < a->lo); a->lo = l; }
static inline W neg(W a) { W z; z.lo = -a.lo; z.hi = ~a.hi + (a.lo == 0); return z; }
static inline void mac(W *s, I a, I b) { W z = umul(ab(a), ab(b)); if ((a < 0) != (b < 0)) z = neg(z); add(s, z); }
static inline I fl60(W a) { return (I)((U)(a.lo >> 60) | ((U)a.hi << 68)); }                 /* floor by 2^60 */
static inline U up60(W a) { W b = a; W c = { ((U)1 << 60) - 1, 0 }; add(&b, c); return (U)fl60(b); }
static inline W wab(W a) { return a.hi < 0 ? neg(a) : a; }
static int lenu(int n, int p, int q) { int k = 0; for (int t = 0; t < p && t < n; t++) { int h = t + (q < n - t ? q : n - t); if (t + 1 > k && q == 0) k = t + 1; if (h > k) k = h; } return k; }
static P ONE;
static void mul(int N, const P *x, const P *y, P *z) {
  int K = N + 2, nr = 0; static _Thread_local W s[R][R][2]; int len[R]; memset(len, 0, sizeof len); if (x->n) { nr = 0; for (int i = 0; i < x->n && i < K; i++) { int h = 0; for (int j = 0; j < y->n && j < K - i; j++) h = j + 1; if (i + h > nr) nr = i + h; if (i + 1 > nr && h == 0) nr = i; } }
  for (int a = 0; a < nr; a++) memset(s[a], 0, sizeof(W) * 2 * (K - a));
  for (int i = 0; i < x->n && i < K; i++) for (int j = 0; j < y->n && i + j < K; j++) { int a = i + j, m = K - a, h = lenu(m, x->len[i], y->len[j]); if (h > len[a]) len[a] = h;
    for (int p = 0; p < x->len[i] && p < m; p++) { I xr = x->c[i][p][0], xi = x->c[i][p][1]; for (int q = 0; q < y->len[j] && p + q < m; q++) { I yr = y->c[j][q][0], yi = y->c[j][q][1]; W *w = s[a][p + q]; mac(w, xr, yr); mac(w, -xi, yi); mac(w + 1, xr, yi); mac(w + 1, xi, yr); } } }
  U X[2 * R] = { 0 }, Y[2 * R] = { 0 }, sx = 0, sy = 0; int dx = 0, dy = 0;
  for (int i = 0; i < x->n; i++) for (int p = 0; p < x->len[i]; p++) { U v = ab(x->c[i][p][0]) + ab(x->c[i][p][1]); X[i + p] += v; sx += v; if (i + p + 1 > dx) dx = i + p + 1; }
  for (int j = 0; j < y->n; j++) for (int q = 0; q < y->len[j]; q++) { U v = ab(y->c[j][q][0]) + ab(y->c[j][q][1]); Y[j + q] += v; sy += v; if (j + q + 1 > dy) dy = j + q + 1; }
  W e = { 0, 0 }; int m = K; for (int d = 0; d < dx; d++) { U t = 0; for (int q = m; q < dy; q++) t += Y[q]; if (X[d] && t) add(&e, umul(X[d], t)); if (m > 0) m--; }
  int cnt = 0; P o; o.n = nr; for (int a = 0; a < nr; a++) { int k = N + 1 - a; if (k < 0) k = 0; int g = len[a] < k ? len[a] : k; o.len[a] = g; cnt += g; for (int b = 0; b < g; b++) { o.c[a][b][0] = fl60(s[a][b][0]); o.c[a][b][1] = fl60(s[a][b][1]); } for (int b = k; b < len[a]; b++) { add(&e, wab(s[a][b][0])); add(&e, wab(s[a][b][1])); } }
  add(&e, umul(sx, y->e)); add(&e, umul(sy, x->e)); add(&e, umul(x->e, y->e)); o.e = up60(e) + 2 * cnt; z->n = o.n; z->e = o.e; for (int a = 0; a < nr; a++) { z->len[a] = o.len[a]; memcpy(z->c[a], o.c[a], sizeof(I) * 2 * o.len[a]); } }
/* z += k x */
static void addk(P *z, I k, const P *x) { for (int a = 0; a < x->n; a++) { if (a >= z->n) z->len[a] = 0; for (int b = 0; b < x->len[a]; b++) { if (b >= z->len[a]) { z->c[a][b][0] = z->c[a][b][1] = 0; } z->c[a][b][0] += k * x->c[a][b][0]; z->c[a][b][1] += k * x->c[a][b][1]; } if (x->len[a] > z->len[a]) z->len[a] = x->len[a]; } if (x->n > z->n) z->n = x->n; z->e += ab(k) * x->e; }
static U maj(const P *x) { U s = 0; for (int a = 0; a < x->n; a++) for (int b = 0; b < x->len[a]; b++) s += ab(x->c[a][b][0]) + ab(x->c[a][b][1]); return s; }
static void cut(int N, P *x) { for (int a = 0; a < x->n; a++) { int k = N + 1 - a; if (k < 0) k = 0; for (int b = k; b < x->len[a]; b++) x->e += ab(x->c[a][b][0]) + ab(x->c[a][b][1]); if (x->len[a] > k) x->len[a] = k; } }
typedef struct { int top[8]; P *t[8]; } T;
#include <stdlib.h>
static void table(int N, const P *arg, const int *top, T *t) { for (int i = 0; i < 8; i++) { t->t[i] = malloc(sizeof(P) * (top[i] + 1)); t->t[i][0] = ONE; for (int e = 1; e <= top[i]; e++) mul(N, &t->t[i][e - 1], &arg[i], &t->t[i][e]); } }
static void release(T *t) { for (int i = 0; i < 8; i++) free(t->t[i]); }
/* whole numbers go in and out as pairs of 64 bits (low, high) */
static I get(const int64_t *v) { return ((I)v[1] << 64) | (uint64_t)v[0]; }
static void put(int64_t *v, U x) { v[0] = (int64_t)(uint64_t)x; v[1] = (int64_t)(uint64_t)(x >> 64); }
/* C: 6 polynomials of degree nc, Y: 36 of degree np, both as rows a = 0 ..; box: s0, hs, t0 (2), rt; K: 6 scales; Fb: bounds of the 6 equations along C; Bb: bounds of 1 - Y J K (6 x 6) */
int bounds(const int *n, const int *ex, const int *co, const int *top, const int64_t *Cv, int nc, const int64_t *Yv, int np, const int64_t *box, const int64_t *Kv, int nv, int nj, int64_t *Fb, int64_t *Bb) {
  memset(&ONE, 0, sizeof ONE); ONE.n = 1; ONE.len[0] = 1; ONE.c[0][0][0] = (I)1 << 60; if (nv + 2 >= R || nc >= R) return 1;
  P *A = calloc(8, sizeof(P)), *Yp = calloc(36, sizeof(P)), *G = calloc(36, sizeof(P)), *m = malloc(sizeof(P)), *f = malloc(sizeof(P)); I K[6]; for (int i = 0; i < 6; i++) K[i] = get(Kv + 2 * i);
  for (int i = 0; i < 6; i++) { A[i].n = nc + 1; for (int a = 0; a <= nc; a++) { A[i].len[a] = nc + 1 - a; for (int b = 0; b <= nc - a; b++, Cv += 4) { A[i].c[a][b][0] = get(Cv); A[i].c[a][b][1] = get(Cv + 2); } } }
  for (int i = 0; i < 36; i++) { Yp[i].n = np + 1; for (int a = 0; a <= np; a++) { Yp[i].len[a] = np + 1 - a; for (int b = 0; b <= np - a; b++, Yv += 4) { Yp[i].c[a][b][0] = get(Yv); Yp[i].c[a][b][1] = get(Yv + 2); } } }
  for (int i = 6; i < 8; i++) { A[i].n = 2; A[i].len[0] = 2; A[i].len[1] = 1; } A[6].c[0][0][0] = get(box); A[6].c[1][0][0] = get(box + 2); A[7].c[0][0][0] = get(box + 4); A[7].c[0][0][1] = get(box + 6); A[7].c[0][1][0] = get(box + 8);
  T t; table(nv, A, top, &t); const int *x = ex, *c = co;
  for (int l = 0; l < 6; l++) { memset(f, 0, sizeof(P)); for (int q = 0; q < n[l]; q++, x += 8, c++) { *m = ONE; for (int i = 0; i < 8; i++) if (x[i]) mul(nv, m, &t.t[i][x[i]], m); addk(f, *c, m); } put(Fb + 2 * l, maj(f) + f->e); } release(&t);
  for (int i = 0; i < 8; i++) cut(nj, &A[i]); table(nj, A, top, &t); x = ex; c = co;
  for (int l = 0; l < 6; l++) for (int q = 0; q < n[l]; q++, x += 8, c++) for (int j = 0; j < 6; j++) if (x[j]) { *m = ONE; for (int i = 0; i < 8; i++) { int e = x[i] - (i == j); if (e) mul(nj, m, &t.t[i][e], m); } addk(&G[6 * l + j], (I)*c * x[j], m); }
  release(&t);
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { memset(f, 0, sizeof(P)); for (int l = 0; l < 6; l++) { mul(nj, &Yp[6 * i + l], &G[6 * l + j], m); addk(f, 1, m); }
    int cnt = 0; U s = 0; for (int a = 0; a < f->n; a++) for (int b = 0; b < f->len[a]; b++) { cnt++; W r = { 0, 0 }, k = { 0, 0 }; mac(&r, K[j], f->c[a][b][0]); mac(&k, K[j], f->c[a][b][1]); I v = -fl60(r), w = -fl60(k); if (i == j && !a && !b) v += (I)1 << 60; s += ab(v) + ab(w); }
    if (i == j && !cnt) s += (U)1 << 60; put(Bb + 2 * (6 * i + j), s + up60(umul(ab(K[j]), f->e)) + 2 * cnt); }
  free(A); free(Yp); free(G); free(m); free(f); return 0; }
