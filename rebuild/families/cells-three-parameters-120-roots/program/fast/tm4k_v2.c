/* tm4k_v2.c : exact integer kernel for the ORDER-4 Taylor models of the KT4 leaf check (pk4_proto_v1 reference T4 / kt4_twin_v1,
 * kt43c_twin_v2), SC = 2^80, THREE real parameters (K = 3; the padded k = 4 layout with a dummy parameter of
 * half-width 0 that no row reads gives the same integers, only the constant tail differs and is passed in).
 * Same formulas as the Python code: floor (>> 80) for coefficients, ceiling divisions for magnitudes. Stored values are 256-bit two's complement
 * and are checked to satisfy |v| < 2^249 after every operation; any violation sets ovf and the caller falls back to Python.
 * The 256 / 512-bit helpers and the slot allocator dag() are those of cb_tm2k_v1.c, extended here.
 * build: gcc -O3 -march=x86-64-v3 -shared -fPIC -o tm4k_v2.so tm4k_v2.c */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
typedef struct { uint64_t w[4]; } I;            /* signed 256 */
typedef struct { uint64_t w[8]; } L;            /* signed 512 */
#define K 3
#define NP 6                                    /* pairs s <= t, index t (t + 1) / 2 + s */
#define NC 18                                   /* C[u][p] */
#define ND 54                                   /* D[u][v][p] */
#define NCO (1 + K + NP + NC + ND)              /* c, l, Q, C, D in one array */
#define OL 1
#define OQ (1 + K)
#define OC (1 + K + NP)
#define OD (1 + K + NP + NC)
typedef struct { I v[NCO]; I e, lm, qm, cm, dm; int hm, z; } T;   /* hm: magnitudes cached; z: identically zero with e = 0 */
typedef struct { T re, im; } Z;
typedef struct { I h[K]; uint64_t h1[K][2], h2[NP][3], h3[NC][4], h4[ND][5]; I tail; int ovf, canon; int cmap[NC], dmap[ND]; } X;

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
static inline void subhi(L *r, const I *b) {
  u128 c = 1; for (int i = 0; i < 4; i++) { c += (u128)r->w[i + 4] + (uint64_t)~b->w[i]; r->w[i + 4] = (uint64_t)c; c >>= 64; } }
static inline int sm(const I *a) { uint64_t s = (uint64_t)((int64_t)a->w[1] >> 63); return a->w[2] == s && a->w[3] == s; }   /* fits signed 128 */
static void mulL(L *r, const I *a, const I *b) {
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
static inline void macc(L *s, const I *a, const I *b) {            /* s += a b */
  if (sm(a) && sm(b)) {
    uint64_t a0 = a->w[0], a1 = a->w[1], b0 = b->w[0], b1 = b->w[1];
    if (!(a0 | a1) || !(b0 | b1)) return;
    u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
    u128 m = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    u128 hi = p11 + (p01 >> 64) + (p10 >> 64) + (m >> 64);
    if ((int64_t)a1 < 0) hi -= ((u128)b1 << 64) | b0;
    if ((int64_t)b1 < 0) hi -= ((u128)a1 << 64) | a0;
    uint64_t sg = (uint64_t)((int64_t)(uint64_t)(hi >> 64) >> 63);
    u128 c = (u128)s->w[0] + (uint64_t)p00; s->w[0] = (uint64_t)c; c >>= 64;
    c += (u128)s->w[1] + (uint64_t)m; s->w[1] = (uint64_t)c; c >>= 64;
    c += (u128)s->w[2] + (uint64_t)hi; s->w[2] = (uint64_t)c; c >>= 64;
    c += (u128)s->w[3] + (uint64_t)(hi >> 64); s->w[3] = (uint64_t)c; c >>= 64;
    for (int i = 4; i < 8; i++) { c += (u128)s->w[i] + sg; s->w[i] = (uint64_t)c; c >>= 64; }
    return;
  }
  if (isz(a) || isz(b)) return;
  L p; mulL(&p, a, b); addL(s, &p);
}
static inline void msub(L *s, const I *a, const I *b) { if (isz(a) || isz(b)) return; I m; negI(&m, a); macc(s, &m, b); }
static inline void fl80(X *x, I *r, const L *v) {                  /* floor(v / 2^80) */
  uint64_t s = (uint64_t)((int64_t)v->w[7] >> 63);
  if (v->w[7] != s || v->w[6] != s || (uint64_t)((int64_t)v->w[5] >> 9) != s) x->ovf = 1;
  for (int i = 0; i < 4; i++) r->w[i] = (v->w[i + 1] >> 16) | (v->w[i + 2] << 48);
}
static inline void ce80(X *x, I *r, L *v) { static const L m = {{~0ull, 0xffffull, 0, 0, 0, 0, 0, 0}}; addL(v, &m); fl80(x, r, v); }
/* magnitudes: acc (12 limbs, unsigned) += |v| * p, p of np limbs */
static inline void mg(uint64_t *acc, const I *v, const uint64_t *p, int np) {
  I u; if (isz(v)) return; absI(&u, v);
  int nv = (u.w[2] | u.w[3]) ? 4 : (u.w[1] ? 2 : 1);
  for (int i = 0; i < nv; i++) {
    uint64_t c = 0, ui = u.w[i];
    for (int j = 0; j < np; j++) { u128 q = (u128)ui * p[j] + acc[i + j] + c; acc[i + j] = (uint64_t)q; c = (uint64_t)(q >> 64); }
    for (int j = i + np; c && j < 12; j++) { u128 q = (u128)acc[j] + c; acc[j] = (uint64_t)q; c = (uint64_t)(q >> 64); }
  }
}
static inline void cesh(X *x, I *r, const uint64_t *acc, int limbs, int bits) {   /* ceil(acc / 2^(64 limbs + bits)) */
  int nz = 0; for (int i = 0; i < limbs; i++) nz |= acc[i] != 0;
  if (bits) nz |= (acc[limbs] & ((1ull << bits) - 1)) != 0;
  uint64_t o[12] = {0};
  for (int i = limbs; i < 12; i++) o[i - limbs] = bits ? (acc[i] >> bits) | (i + 1 < 12 ? acc[i + 1] << (64 - bits) : 0) : acc[i];
  if (nz) for (int i = 0; i < 12; i++) if (++o[i]) break;
  for (int i = 4; i < 12; i++) if (o[i]) x->ovf = 1;
  if (o[3] >> 57) x->ovf = 1;
  memcpy(r->w, o, 32);
}
static void mags(X *x, T *a) {
  if (a->hm) return;
  uint64_t s[12];
  memset(s, 0, sizeof s); for (int t = 0; t < K; t++) mg(s, &a->v[OL + t], x->h1[t], 2);
  cesh(x, &a->lm, s, 1, 16);
  memset(s, 0, sizeof s); for (int p = 0; p < NP; p++) mg(s, &a->v[OQ + p], x->h2[p], 3);
  cesh(x, &a->qm, s, 2, 32);
  memset(s, 0, sizeof s); for (int p = 0; p < NC; p++) mg(s, &a->v[OC + p], x->h3[p], 4);
  cesh(x, &a->cm, s, 3, 48);
  memset(s, 0, sizeof s); for (int p = 0; p < ND; p++) mg(s, &a->v[OD + p], x->h4[p], 5);
  cesh(x, &a->dm, s, 5, 0);
  a->hm = 1;
}
static void tzero(T *r) { memset(r, 0, sizeof(T)); r->hm = 1; r->z = 1; }
static void tconst(X *x, T *r, const I *c) { memset(r, 0, sizeof(T)); r->v[0] = *c; chk(x, c); r->hm = 1; r->z = isz(c); }
static const int PS[NP] = {0, 0, 1, 0, 1, 2}, PT[NP] = {0, 1, 1, 2, 2, 2};
static inline int pidx(int s, int t) { return t * (t + 1) / 2 + s; }
static void tmul(X *x, T *r, T *a, T *b) {
  if (a->z || b->z) { tzero(r); r->e = x->tail; r->z = 0; return; }
  mags(x, a); mags(x, b);
  const I *A = a->v, *B = b->v, *ac = &A[0], *bc = &B[0];
  L u; memset(&u, 0, sizeof u); macc(&u, ac, bc); fl80(x, &r->v[0], &u);
  for (int i = 1; i < 1 + K; i++) { memset(&u, 0, sizeof u); macc(&u, ac, &B[i]); macc(&u, bc, &A[i]); fl80(x, &r->v[i], &u); }
  for (int p = 0; p < NP; p++) {
    int s = PS[p], t = PT[p]; memset(&u, 0, sizeof u);
    macc(&u, ac, &B[OQ + p]); macc(&u, bc, &A[OQ + p]); macc(&u, &A[OL + s], &B[OL + t]); if (s != t) macc(&u, &A[OL + t], &B[OL + s]);
    fl80(x, &r->v[OQ + p], &u);
  }
  for (int w = 0; w < K; w++) for (int p = 0; p < NP; p++) {
    int i = OC + w * NP + p; memset(&u, 0, sizeof u);
    macc(&u, ac, &B[i]); macc(&u, bc, &A[i]); macc(&u, &A[OL + w], &B[OQ + p]); macc(&u, &B[OL + w], &A[OQ + p]);
    fl80(x, &r->v[i], &u);
  }
  for (int w = 0; w < K; w++) for (int v = 0; v < K; v++) for (int p = 0; p < NP; p++) {
    int i = OD + (w * K + v) * NP + p; memset(&u, 0, sizeof u);
    macc(&u, ac, &B[i]); macc(&u, bc, &A[i]); macc(&u, &A[OL + w], &B[OC + v * NP + p]); macc(&u, &B[OL + w], &A[OC + v * NP + p]);
    if (w <= v) macc(&u, &A[OQ + pidx(w, v)], &B[OQ + p]);
    fl80(x, &r->v[i], &u);
  }
  I aa, ba, MA, MB, m; absI(&aa, ac); absI(&ba, bc);
  addI(&m, &a->lm, &a->qm); addI(&MA, &m, &a->cm); addI(&m, &MA, &a->dm); addI(&MA, &m, &a->e); chk(x, &MA);
  addI(&m, &b->lm, &b->qm); addI(&MB, &m, &b->cm); addI(&m, &MB, &b->dm); addI(&MB, &m, &b->e); chk(x, &MB);
  memset(&u, 0, sizeof u); macc(&u, &aa, &b->e); macc(&u, &ba, &a->e); macc(&u, &MA, &MB);
  msub(&u, &a->lm, &b->lm); msub(&u, &a->lm, &b->qm); msub(&u, &a->lm, &b->cm); msub(&u, &a->qm, &b->lm); msub(&u, &a->qm, &b->qm); msub(&u, &a->cm, &b->lm);
  ce80(x, &m, &u); addI(&r->e, &m, &x->tail); chk(x, &r->e);
  r->hm = 0; r->z = 0;
}
static void tadd(X *x, T *r, const T *a, const T *b, int sb) {    /* r = a + b (sb = 0) or a - b (sb = 1); the errors add; r may be a */
  I m; int z = a->z && b->z;
  for (int i = 0; i < NCO; i++) {
    if (sb) { negI(&m, &b->v[i]); addI(&m, &a->v[i], &m); } else addI(&m, &a->v[i], &b->v[i]);
    chk(x, &m); r->v[i] = m; }
  addI(&m, &a->e, &b->e); chk(x, &m); r->e = m; r->hm = 0; r->z = z;
}
static void tneg(T *r, const T *a) {
  I m; for (int i = 0; i < NCO; i++) { negI(&m, &a->v[i]); r->v[i] = m; }
  r->e = a->e; r->lm = a->lm; r->qm = a->qm; r->cm = a->cm; r->dm = a->dm; r->hm = a->hm; r->z = a->z;
}
static void tcanon(X *x, T *a) {                                  /* cubic / quartic coefficients merged onto the sorted monomial key */
  I C[NC], D[ND]; memset(C, 0, sizeof C); memset(D, 0, sizeof D);
  for (int i = 0; i < NC; i++) { I *q = &C[x->cmap[i]]; addI(q, q, &a->v[OC + i]); }
  for (int i = 0; i < ND; i++) { I *q = &D[x->dmap[i]]; addI(q, q, &a->v[OD + i]); }
  for (int i = 0; i < NC; i++) { a->v[OC + i] = C[i]; chk(x, &C[i]); }
  for (int i = 0; i < ND; i++) { a->v[OD + i] = D[i]; chk(x, &D[i]); }
  a->hm = 0;
}
static void tmag(X *x, I *r, T *a, int withc) {                   /* (|c| +) la + qa + ca + da + e */
  mags(x, a); I u, v; if (withc) absI(&u, &a->v[0]); else memset(&u, 0, 32);
  addI(&v, &u, &a->lm); addI(&u, &v, &a->qm); addI(&v, &u, &a->cm); addI(&u, &v, &a->dm); addI(r, &u, &a->e); chk(x, r);
}

/* op: 0 cst (a = index of its re / im pair in cst), 1 var (a = variable), 2 add, 3 sub, 4 mul, 5 neg, 6 conj; children precede parents.
 * tab: K parameters, then n unknowns; var index v < K -> v, off <= v < off + n -> K + v - off, v >= off + n -> 0, else (dummy) rc 4 */
static int dag(X *x, int nn, const uint8_t *op, const int32_t *a, const int32_t *b, const I *cst, int nr, const int32_t *root, const Z *tab, int off,
               int n, Z *out) {
  int32_t *rc = calloc(nn, 4), *sl = malloc(4 * (size_t)nn), *fr = malloc(4 * (size_t)nn), *rc2 = malloc(4 * (size_t)nn);
  if (!rc || !sl || !fr || !rc2) { free(rc); free(sl); free(fr); free(rc2); return 2; }
  for (int i = 0; i < nn; i++) { if (op[i] >= 2) rc[a[i]]++; if (op[i] >= 2 && op[i] <= 4) rc[b[i]]++; }
  for (int i = 0; i < nr; i++) rc[root[i]]++;
  memcpy(rc2, rc, 4 * (size_t)nn);
  int nf = 0, top = 0;
  for (int i = 0; i < nn; i++) {
    sl[i] = nf ? fr[--nf] : top++;
    if (op[i] >= 2 && --rc2[a[i]] == 0) fr[nf++] = sl[a[i]];
    if (op[i] >= 2 && op[i] <= 4 && --rc2[b[i]] == 0) fr[nf++] = sl[b[i]];
    if (rc2[i] == 0) fr[nf++] = sl[i];
  }
  free(rc2); free(fr); free(rc);
  Z *S = aligned_alloc(64, ((size_t)top * sizeof(Z) + 63) & ~(size_t)63), *w = malloc(sizeof(Z)); T *t1 = malloc(2 * sizeof(T)), *t2 = t1 + 1;
  if (!S || !w || !t1) { free(sl); free(S); free(w); free(t1); return 2; }
  int ret = 0;
  for (int i = 0; i < nn && !x->ovf; i++) {
    Z *u = op[i] >= 2 ? &S[sl[a[i]]] : 0, *v = op[i] >= 2 && op[i] <= 4 ? &S[sl[b[i]]] : 0;
    switch (op[i]) {
      case 0: tconst(x, &w->re, &cst[2 * a[i]]); tconst(x, &w->im, &cst[2 * a[i] + 1]); break;
      case 1: { int t = a[i];
        if (t < K) *w = tab[t]; else if (t >= off && t < off + n) *w = tab[K + t - off]; else if (t >= off + n) { tzero(&w->re); tzero(&w->im); }
        else { ret = 4; goto done; } break; }
      case 2: tadd(x, &w->re, &u->re, &v->re, 0); tadd(x, &w->im, &u->im, &v->im, 0); break;
      case 3: tadd(x, &w->re, &u->re, &v->re, 1); tadd(x, &w->im, &u->im, &v->im, 1); break;
      case 4: tmul(x, t1, &u->re, &v->re); tmul(x, t2, &u->im, &v->im); tadd(x, &w->re, t1, t2, 1);
              tmul(x, t1, &u->re, &v->im); tmul(x, t2, &u->im, &v->re); tadd(x, &w->im, t1, t2, 0);
              if (x->canon == 1) { tcanon(x, &w->re); tcanon(x, &w->im); } break;
      case 5: tneg(&w->re, &u->re); tneg(&w->im, &u->im); break;
      case 6: w->re = u->re; tneg(&w->im, &u->im); break;
      default: ret = 3; goto done;
    }
    S[sl[i]] = *w;
  }
  if (!x->ovf) for (int i = 0; i < nr; i++) out[i] = S[sl[root[i]]];
done:
  free(S); free(sl); free(w); free(t1);
  return ret ? ret : (x->ovf ? 1 : 0);
}

static int setup(X *x, const I *h, const I *tail, int canon) {
  memset(x, 0, sizeof *x); x->tail = *tail; x->canon = canon; chk(x, tail);
  for (int t = 0; t < K; t++) { x->h[t] = h[t]; if (h[t].w[2] | h[t].w[3] | (h[t].w[1] >> 17) || (h[t].w[1] >> 16 && (h[t].w[0] || h[t].w[1] & 0xffff))) return 1; }
  /* 0 <= h <= 2^80, so h^2 <= 2^160 (3 limbs), h^3 <= 2^240 (4 limbs), h^4 <= 2^320 (6 limbs only at h = 2^80, refused below) */
  for (int t = 0; t < K; t++) if (h[t].w[1] >> 16) return 1;
  for (int t = 0; t < K; t++) { x->h1[t][0] = h[t].w[0]; x->h1[t][1] = h[t].w[1]; }
  for (int p = 0; p < NP; p++) { L v; mulL(&v, &h[PS[p]], &h[PT[p]]); memcpy(x->h2[p], v.w, 24); }
  for (int u = 0; u < K; u++) for (int p = 0; p < NP; p++) {
    I q = {{x->h2[p][0], x->h2[p][1], x->h2[p][2], 0}}; L v; mulL(&v, &q, &h[u]); memcpy(x->h3[u * NP + p], v.w, 32); }
  for (int u = 0; u < K; u++) for (int v = 0; v < K; v++) for (int p = 0; p < NP; p++) {
    I q = {{x->h2[p][0], x->h2[p][1], x->h2[p][2], 0}}, g; L t; mulL(&t, &h[u], &h[v]); memcpy(g.w, t.w, 32); mulL(&t, &q, &g);
    memcpy(x->h4[(u * K + v) * NP + p], t.w, 40); }
  for (int u = 0; u < K; u++) for (int p = 0; p < NP; p++) {      /* sorted key (a <= b <= c) -> u = a, pair (b, c) */
    int a = u, b = PS[p], c = PT[p], t; if (a > b) { t = a; a = b; b = t; } if (b > c) { t = b; b = c; c = t; } if (a > b) { t = a; a = b; b = t; }
    x->cmap[u * NP + p] = a * NP + pidx(b, c); }
  for (int u = 0; u < K; u++) for (int v = 0; v < K; v++) for (int p = 0; p < NP; p++) {
    int q[4] = {u, v, PS[p], PT[p]}; for (int i = 0; i < 3; i++) for (int j = 0; j < 3 - i; j++) if (q[j] > q[j + 1]) { int t = q[j]; q[j] = q[j + 1]; q[j + 1] = t; }
    x->dmap[(u * K + v) * NP + p] = (q[0] * K + q[1]) * NP + pidx(q[2], q[3]); }
  return 0;
}
static void env(X *x, Z *tab, int n, int kv, const I *pc, const I *cR, const I *cI, const I *V, const I *rR, const I *rI) {   /* V: 2n rows of kv entries */
  for (int t = 0; t < K; t++) { tconst(x, &tab[t].re, &pc[t]); tab[t].re.v[OL + t].w[1] = 1ull << 16; tab[t].re.hm = 0; tab[t].re.z = 0; tzero(&tab[t].im); }
  for (int j = 0; j < n; j++) {
    T *a = &tab[K + j].re, *b = &tab[K + j].im; memset(a, 0, sizeof(T)); memset(b, 0, sizeof(T));
    a->v[0] = cR[j]; b->v[0] = cI[j]; chk(x, &cR[j]); chk(x, &cI[j]);
    for (int t = 0; t < K; t++) { a->v[OL + t] = V[j * kv + t]; b->v[OL + t] = V[(n + j) * kv + t]; chk(x, &a->v[OL + t]); chk(x, &b->v[OL + t]); }
    if (rR) { a->e = rR[j]; b->e = rI[j]; chk(x, &rR[j]); chk(x, &rI[j]); if (neg(&rR[j]) || neg(&rI[j])) x->ovf = 1; }
  }
}
/* ---- v2: "wire" interface = one Taylor model as NCO + 1 = 83 integers of 256 bits (c, l, Q, C, D, e), the first 83 entries of T ---- */
#define NW (NCO + 1)
static void get(X *x, T *r, const I *w) {
  memcpy(r, w, NW * sizeof(I)); r->hm = 0; uint64_t o = 0;
  for (int i = 0; i < NW; i++) { chk(x, &w[i]); o |= w[i].w[0] | w[i].w[1] | w[i].w[2] | w[i].w[3]; }
  if (neg(&r->e)) x->ovf = 1;
  r->z = o == 0;
}
int t4w_size(void) { return (int)sizeof(X); }
int t4w_ctx(X *x, const I *h, const I *tail) { return setup(x, h, tail, 0); }
int t4w_mul(X *x, const I *a, const I *b, I *r) {
  T p, q, s; x->ovf = 0; get(x, &p, a); get(x, &q, b); if (x->ovf) return 1; tmul(x, &s, &p, &q); memcpy(r, &s, NW * sizeof(I)); return x->ovf; }
int t4w_add(X *x, const I *a, const I *b, int sb, I *r) {
  T p, q, s; x->ovf = 0; get(x, &p, a); get(x, &q, b); tadd(x, &s, &p, &q, sb); memcpy(r, &s, NW * sizeof(I)); return x->ovf; }
int t4w_neg(X *x, const I *a, I *r) { T p, s; x->ovf = 0; get(x, &p, a); tneg(&s, &p); memcpy(r, &s, NW * sizeof(I)); return x->ovf; }
int t4w_canon(X *x, const I *a, I *r) { T p; x->ovf = 0; get(x, &p, a); tcanon(x, &p); memcpy(r, &p, NW * sizeof(I)); return x->ovf; }
int t4w_mags(X *x, const I *a, I *r) { T p; x->ovf = 0; get(x, &p, a); mags(x, &p); r[0] = p.lm; r[1] = p.qm; r[2] = p.cm; r[3] = p.dm; return x->ovf; }
/* env: 2 * nv wires (re, im of variable 0 .. nv - 1); out: 2 * nr wires */
int t4w_dag(X *x, int canon, int nv, const I *env_, int nn, const uint8_t *op, const int32_t *a, const int32_t *b, const I *cst, int nr,
            const int32_t *root, I *out) {
  int m = nv < K ? K : nv, rc = 2; Z *tab = calloc(m, sizeof(Z)), *R = malloc(nr * sizeof(Z));
  if (!tab || !R) goto end;
  x->ovf = 0; x->canon = canon ? 1 : 0;
  for (int i = 0; i < nv; i++) { get(x, &tab[i].re, env_ + (size_t)2 * i * NW); get(x, &tab[i].im, env_ + (size_t)(2 * i + 1) * NW); }
  for (int i = 0; i < nn; i++) if (op[i] == 1 && (a[i] < 0 || a[i] >= nv)) { rc = 4; goto end; }
  if ((rc = dag(x, nn, op, a, b, cst, nr, root, tab, K, m - K, R))) goto end;
  for (int i = 0; i < nr; i++) { memcpy(out + (size_t)2 * i * NW, &R[i].re, NW * sizeof(I)); memcpy(out + (size_t)(2 * i + 1) * NW, &R[i].im, NW * sizeof(I)); }
end:
  free(tab); free(R); return rc;
}
