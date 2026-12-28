/* cb_tm2k_v1.c : exact integer kernel for gk_tm2_v1.parts() (order-2 Taylor model Krawczyk mirror, SC = 2^80).
 * Bit-identical to the Python code by construction: every TM2 is (c, l[k], q[pairs], e) of integers; tmul / tadd / tneg / linmag / quadmag / mag use
 * the same formulas with floor (>> 80) and ceiling divisions. Stored values are 256-bit two's complement and are CHECKED to satisfy |v| < 2^249
 * after every operation (products and sums of <= 16 of them then fit in 512 bits); any violation sets ovf and the caller falls back to Python.
 * build: gcc -O3 -march=x86-64-v3 -shared -fPIC -o cb_tm2k_v1.so cb_tm2k_v1.c */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t w[4]; } I;            /* signed 256 */
typedef struct { uint64_t w[8]; } L;            /* signed 512 */
#define KM 4
#define PM 10
typedef struct { I c, l[KM], q[PM], e, lm, qm; int hm, z; } T;   /* hm: magnitudes cached; z: identically zero (c = l = q = e = 0) */
typedef struct { T re, im; } Z;
typedef struct { int k, np, ps[PM], pt[PM]; I h[KM], hh[PM], tail; int ovf; } X;

static inline int isz(const I *a) { return (a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0; }
static inline int neg(const I *a) { return (int64_t)a->w[3] < 0; }
static inline void chk(X *x, const I *a) { int64_t t = (int64_t)a->w[3] >> 57; if (t != 0 && t != -1) x->ovf = 1; }
static inline void addI(I *r, const I *a, const I *b) {
  u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a->w[i] + b->w[i]; r->w[i] = (uint64_t)c; c >>= 64; } }
static inline void negI(I *r, const I *a) {
  u128 c = 1; for (int i = 0; i < 4; i++) { c += (uint64_t)~a->w[i]; r->w[i] = (uint64_t)c; c >>= 64; } }
static inline void absI(I *r, const I *a) { if (neg(a)) negI(r, a); else *r = *a; }
static inline void addL(L *r, const L *b) {
  u128 c = 0; for (int i = 0; i < 8; i++) { c += (u128)r->w[i] + b->w[i]; r->w[i] = (uint64_t)c; c >>= 64; } }
static inline void subhi(L *r, const I *b) {     /* r -= b * 2^256 (mod 2^512) */
  u128 c = 1; for (int i = 0; i < 4; i++) { c += (u128)r->w[i + 4] + (uint64_t)~b->w[i]; r->w[i + 4] = (uint64_t)c; c >>= 64; } }
static inline void mulL(L *r, const I *a, const I *b) {
  uint64_t t[8] = {0};
  for (int i = 0; i < 4; i++) {
    uint64_t c = 0, ai = a->w[i];
    if (!ai) continue;
    for (int j = 0; j < 4; j++) { u128 p = (u128)ai * b->w[j] + t[i + j] + c; t[i + j] = (uint64_t)p; c = (uint64_t)(p >> 64); }
    t[i + 4] = c;
  }
  memcpy(r->w, t, 64);
  if (neg(a)) subhi(r, b);
  if (neg(b)) subhi(r, a);
}
static inline void macc(L *s, const I *a, const I *b) { if (isz(a) || isz(b)) return; L p; mulL(&p, a, b); addL(s, &p); }
static inline void msub(L *s, const I *a, const I *b) { if (isz(a) || isz(b)) return; I m; negI(&m, a); L p; mulL(&p, &m, b); addL(s, &p); }
static inline void fl80(X *x, I *r, const L *v) {        /* floor(v / 2^80) */
  uint64_t s = (uint64_t)((int64_t)v->w[7] >> 63);
  if (v->w[7] != s || v->w[6] != s || (uint64_t)((int64_t)v->w[5] >> 9) != s) x->ovf = 1;
  for (int i = 0; i < 4; i++) r->w[i] = (v->w[i + 1] >> 16) | (v->w[i + 2] << 48);
}
static inline void ce80(X *x, I *r, L *v) {              /* ceil(v / 2^80) = floor((v + 2^80 - 1) / 2^80) */
  static const L m = {{~0ull, 0xffffull, 0, 0, 0, 0, 0, 0}}; addL(v, &m); fl80(x, r, v); }
static inline void ce160(X *x, I *r, L *v) {             /* ceil(v / 2^160) */
  static const L m = {{~0ull, ~0ull, 0xffffffffull, 0, 0, 0, 0, 0}}; addL(v, &m);
  uint64_t s = (uint64_t)((int64_t)v->w[7] >> 63);
  if (v->w[7] != s || (uint64_t)((int64_t)v->w[6] >> 25) != s) x->ovf = 1;
  for (int i = 0; i < 4; i++) r->w[i] = (v->w[i + 2] >> 32) | (v->w[i + 3] << 32);
}
static void mags(X *x, T *a) {
  if (a->hm) return;
  L s = {{0}}, q = {{0}}; I v;
  for (int t = 0; t < x->k; t++) { absI(&v, &a->l[t]); macc(&s, &v, &x->h[t]); }
  ce80(x, &a->lm, &s);
  for (int p = 0; p < x->np; p++) { absI(&v, &a->q[p]); macc(&q, &v, &x->hh[p]); }
  ce160(x, &a->qm, &q);
  a->hm = 1;
}
static void tzero(X *x, T *r) { memset(r, 0, sizeof(T)); r->hm = 1; r->z = 1; }
static void tconst(X *x, T *r, const I *c) { memset(r, 0, sizeof(T)); r->c = *c; chk(x, c); r->hm = 1; r->z = isz(c); }
static void tmul(X *x, T *r, T *a, T *b) {
  if (a->z || b->z) { tzero(x, r); r->e = x->tail; r->z = 0; return; }   /* rest = 0 exactly, so e = 0 + 1 + hsum + qsum */
  mags(x, a); mags(x, b);
  L v = {{0}}; macc(&v, &a->c, &b->c); fl80(x, &r->c, &v);
  for (int t = 0; t < x->k; t++) { L u = {{0}}; macc(&u, &a->c, &b->l[t]); macc(&u, &b->c, &a->l[t]); fl80(x, &r->l[t], &u); }
  for (int p = 0; p < x->np; p++) {
    int s = x->ps[p], t = x->pt[p]; L u = {{0}};
    macc(&u, &a->c, &b->q[p]); macc(&u, &b->c, &a->q[p]); macc(&u, &a->l[s], &b->l[t]);
    if (s != t) macc(&u, &a->l[t], &b->l[s]);
    fl80(x, &r->q[p], &u);
  }
  I ac, bc, A, B, m; absI(&ac, &a->c); absI(&bc, &b->c);
  addI(&m, &a->lm, &a->qm); addI(&A, &m, &a->e); chk(x, &A);
  addI(&m, &b->lm, &b->qm); addI(&B, &m, &b->e); chk(x, &B);
  L w = {{0}}; macc(&w, &ac, &b->e); macc(&w, &bc, &a->e); macc(&w, &A, &B); msub(&w, &a->lm, &b->lm);
  ce80(x, &m, &w); addI(&r->e, &m, &x->tail); chk(x, &r->e);
  r->hm = 0; r->z = 0;
}
static void tadd(X *x, T *r, const T *a, const T *b, int sb) {   /* r = a + b (sb = 0) or a - b (sb = 1); the errors add */
  I m;
#define AD(f) do { if (sb) { negI(&m, &b->f); addI(&r->f, &a->f, &m); } else addI(&r->f, &a->f, &b->f); chk(x, &r->f); } while (0)
  AD(c); for (int t = 0; t < x->k; t++) AD(l[t]); for (int p = 0; p < x->np; p++) AD(q[p]);
#undef AD
  addI(&m, &a->e, &b->e); r->e = m; chk(x, &r->e); r->hm = 0; r->z = a->z && b->z;
}
static void tneg(X *x, T *r, const T *a) {
  negI(&r->c, &a->c); for (int t = 0; t < x->k; t++) negI(&r->l[t], &a->l[t]); for (int p = 0; p < x->np; p++) negI(&r->q[p], &a->q[p]);
  r->e = a->e; r->lm = a->lm; r->qm = a->qm; r->hm = a->hm; r->z = a->z;
}
static void tmag(X *x, I *r, T *a) { mags(x, a); I u, v; absI(&u, &a->c); addI(&v, &u, &a->lm); addI(&u, &v, &a->qm); addI(r, &u, &a->e); chk(x, r); }

/* op: 0 cst (a = index of its re / im pair in cst), 1 var (a = variable), 2 add, 3 sub, 4 mul, 5 neg, 6 conj; children precede parents */
static int dag(X *x, int nn, const uint8_t *op, const int32_t *a, const int32_t *b, const I *cst, int nr, const int32_t *root, const Z *tab, int N,
               int wrap, Z *out) {
  int32_t *rc = calloc(nn, 4), *sl = malloc(4 * (size_t)nn), *fr = malloc(4 * (size_t)nn);
  if (!rc || !sl || !fr) { free(rc); free(sl); free(fr); return 2; }
  for (int i = 0; i < nn; i++) { if (op[i] >= 2) rc[a[i]]++; if (op[i] >= 2 && op[i] <= 4) rc[b[i]]++; }
  for (int i = 0; i < nr; i++) rc[root[i]]++;
  int32_t *rc2 = malloc(4 * (size_t)nn); if (!rc2) { free(rc); free(sl); free(fr); return 2; }
  memcpy(rc2, rc, 4 * (size_t)nn);
  int nf = 0, top = 0;                                  /* dry run: slot of every node, number of slots */
  for (int i = 0; i < nn; i++) {
    sl[i] = nf ? fr[--nf] : top++;
    if (op[i] >= 2 && --rc2[a[i]] == 0) fr[nf++] = sl[a[i]];
    if (op[i] >= 2 && op[i] <= 4 && --rc2[b[i]] == 0) fr[nf++] = sl[b[i]];
    if (rc2[i] == 0) fr[nf++] = sl[i];
  }
  free(rc2); free(fr); free(rc);
  Z *S = aligned_alloc(64, ((size_t)top * sizeof(Z) + 63) & ~(size_t)63);
  if (!S) { free(sl); return 2; }
  T t1, t2; Z tmp;
  for (int i = 0; i < nn && !x->ovf; i++) {             /* operands may share the result slot only after their last use: compute into tmp */
    Z *u = op[i] >= 2 ? &S[sl[a[i]]] : 0, *v = op[i] >= 2 && op[i] <= 4 ? &S[sl[b[i]]] : 0;
    switch (op[i]) {
      case 0: tconst(x, &tmp.re, &cst[2 * a[i]]); tconst(x, &tmp.im, &cst[2 * a[i] + 1]); break;
      case 1: { int t = a[i]; if (t >= N && wrap) t -= N; if (t < N) tmp = tab[t]; else { tzero(x, &tmp.re); tzero(x, &tmp.im); } break; }
      case 2: tadd(x, &tmp.re, &u->re, &v->re, 0); tadd(x, &tmp.im, &u->im, &v->im, 0); break;
      case 3: tadd(x, &tmp.re, &u->re, &v->re, 1); tadd(x, &tmp.im, &u->im, &v->im, 1); break;
      case 4: tmul(x, &t1, &u->re, &v->re); tmul(x, &t2, &u->im, &v->im); tadd(x, &tmp.re, &t1, &t2, 1);
              tmul(x, &t1, &u->re, &v->im); tmul(x, &t2, &u->im, &v->re); tadd(x, &tmp.im, &t1, &t2, 0); break;
      case 5: tneg(x, &tmp.re, &u->re); tneg(x, &tmp.im, &u->im); break;
      case 6: tmp.re = u->re; tneg(x, &tmp.im, &u->im); break;
      default: free(S); free(sl); return 3;
    }
    S[sl[i]] = tmp;
  }
  if (!x->ovf) for (int i = 0; i < nr; i++) out[i] = S[sl[root[i]]];
  free(S); free(sl);
  return x->ovf ? 1 : 0;
}

int tm2_parts(int k, int n, const I *h, const I *tail, const I *pc, const I *cR, const I *cI, const I *V, const I *W, const I *rR, const I *rI,
              const I *Y, const I *Y1, int nF, const uint8_t *opF, const int32_t *aF, const int32_t *bF, const I *cF, const int32_t *rootF,
              int nS, const uint8_t *opS, const int32_t *aS, const int32_t *bS, const I *cS, const int32_t *rootS, I *YF, I *M) {
  if (k < 1 || k > KM) return 3;
  X x; memset(&x, 0, sizeof x); x.k = k; x.tail = *tail; chk(&x, tail);
  for (int s = 0; s < k; s++) for (int t = s; t < k; t++) { x.ps[x.np] = s; x.pt[x.np] = t; x.np++; }
  for (int t = 0; t < k; t++) { x.h[t] = h[t]; if (neg(&h[t]) || h[t].w[2] || h[t].w[3] || h[t].w[1] >> 56) return 1; }  /* 0 <= h < 2^120 */
  for (int p = 0; p < x.np; p++) { L v; mulL(&v, &h[x.ps[p]], &h[x.pt[p]]); memcpy(x.hh[p].w, v.w, 32); }
  int N = k + n, m2 = 2 * n, rc = 0;
  Z *tab = calloc(2 * N, sizeof(Z)), *R = malloc(n * sizeof(Z)), *S = malloc((size_t)n * n * sizeof(Z));
  T *y = malloc((size_t)m2 * m2 * sizeof(T));
  if (!tab || !R || !S || !y) { rc = 2; goto end; }
  Z *tc = tab, *tx = tab + N;                            /* centre environment (radii 0) and full environment */
  for (int t = 0; t < k; t++) {
    tconst(&x, &tc[t].re, &pc[t]); tc[t].re.l[t].w[1] = 1ull << 16; tc[t].re.hm = 0; tc[t].re.z = 0; tzero(&x, &tc[t].im); tx[t] = tc[t]; }
  for (int j = 0; j < n; j++) {
    T *a = &tc[k + j].re, *b = &tc[k + j].im;
    a->c = cR[j]; b->c = cI[j]; chk(&x, &a->c); chk(&x, &b->c);
    for (int t = 0; t < k; t++) { a->l[t] = V[j * k + t]; b->l[t] = V[(n + j) * k + t]; chk(&x, &a->l[t]); chk(&x, &b->l[t]); }
    if (W) for (int p = 0; p < x.np; p++) { a->q[p] = W[j * x.np + p]; b->q[p] = W[(n + j) * x.np + p]; chk(&x, &a->q[p]); chk(&x, &b->q[p]); }
    tx[k + j] = tc[k + j]; tx[k + j].re.e = rR[j]; tx[k + j].im.e = rI[j]; chk(&x, &rR[j]); chk(&x, &rI[j]);
    if (neg(&rR[j]) || neg(&rI[j])) { rc = 1; goto end; }
  }
  for (int a = 0; a < m2; a++) for (int c = 0; c < m2; c++) {
    T *q = &y[a * m2 + c]; memset(q, 0, sizeof(T)); q->c = Y[a * m2 + c]; chk(&x, &q->c);
    for (int t = 0; t < k; t++) { q->l[t] = Y1[(size_t)t * m2 * m2 + a * m2 + c]; chk(&x, &q->l[t]); } }
  if ((rc = dag(&x, nF, opF, aF, bF, cF, n, rootF, tc, N, 0, R))) goto end;
  if ((rc = dag(&x, nS, opS, aS, bS, cS, n * n, rootS, tx, N, 1, S))) goto end;
  for (int a = 0; a < m2 && !x.ovf; a++) {
    T acc, p, s; tzero(&x, &acc);
    for (int c = 0; c < m2; c++) { tmul(&x, &p, &y[a * m2 + c], c < n ? &R[c].re : &R[c - n].im); s = acc; tadd(&x, &acc, &s, &p, 0); }
    tmag(&x, &YF[a], &acc);
    for (int b = 0; b < m2; b++) {
      tzero(&x, &acc);
      for (int c = 0; c < m2; c++) {
        Z *z = &S[(c < n ? c : c - n) * n + (b < n ? b : b - n)]; T g;
        T *e = c < n ? (b < n ? &z->re : &z->im) : (b < n ? &z->im : &z->re);
        if (c < n && b >= n) { mags(&x, e); tneg(&x, &g, e); e = &g; }
        tmul(&x, &p, &y[a * m2 + c], e); s = acc; tadd(&x, &acc, &s, &p, 0);
      }
      I one = {{0, a == b ? 1ull << 16 : 0, 0, 0}}; T d; tconst(&x, &d, &one); tadd(&x, &p, &d, &acc, 1); tmag(&x, &M[a * m2 + b], &p);
    }
  }
  rc = x.ovf ? 1 : 0;
end:
  free(tab); free(R); free(S); free(y);
  return rc;
}
