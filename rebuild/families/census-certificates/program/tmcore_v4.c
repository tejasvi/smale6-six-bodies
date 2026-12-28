/* tmcore_v4.c (the numbers of a certificate are kept for the next call with other radii) : the interval Newton step of a certificate in C, on Taylor polynomials with complex coefficients in three box variables (scale 2^64), the same whole numbers as mixtm4_twin_v1.py and mixcore_twin_v4.py:
   tc_newton = centre X and preconditioner Y by the polynomial Newton iteration (mixcore: newton), tc_core = the numbers of the test (mixcore: checkCore). Polynomials go in and out packed as in tmfast_v2.c (every slot raised by 2^(W-1)), errors as 64 bytes, bounds as 16 bytes.
   Return code 0 = done; else a number lies outside the safe range and the caller runs the Python code. */
#include <stdlib.h>
#include <sys/mman.h>
#include <stdint.h>
#include <string.h>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef unsigned _BitInt(512) u512;
#define DMX 12
#define NMX 455
static const int WT[13][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}, {92, 118}, {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static int inited, NMON[DMX + 1], MONT[NMX][3], MDEG[NMX], PSTD[DMX + 1][NMX + 1];
static short MIDX[DMX + 1][DMX + 1][DMX + 1], MULT[NMX][NMX], PA[DMX + 1][50000], PB[DMX + 1][50000];
static void init(void) {
  int n = 0;
  for (int d = 0; d <= DMX; d++) {
    for (int i = 0; i <= d; i++)
      for (int j = 0; j <= i; j++) {
        MONT[n][0] = d - i; MONT[n][1] = i - j; MONT[n][2] = j; MDEG[n] = d; MIDX[d - i][i - j][j] = (short)n; n++;
      }
    NMON[d] = n;
  }
  for (int a = 0; a < NMX; a++)
    for (int b = 0; b < NMX; b++) MULT[a][b] = MDEG[a] + MDEG[b] <= DMX ? MIDX[MONT[a][0] + MONT[b][0]][MONT[a][1] + MONT[b][1]][MONT[a][2] + MONT[b][2]] : (short)-1;
  for (int D = 0; D <= 7; D++) { 
    int p = 0;
    for (int u = 0; u < NMON[D]; u++) {
      PSTD[D][u] = p;
      for (int a = 0; a < NMON[D]; a++)
        for (int b = 0; b < NMON[D]; b++)
          if (MULT[a][b] == u) { PA[D][p] = (short)a; PB[D][p] = (short)b; p++; }
    }
    PSTD[D][NMON[D]] = p;
  }
  inited = 1;
}
static u128 absi(i128 v) { return v < 0 ? (u128)(-v) : (u128)v; }
static int bits(u128 v) { return (uint64_t)(v >> 64) ? 128 - __builtin_clzll((uint64_t)(v >> 64)) : (uint64_t)v ? 64 - __builtin_clzll((uint64_t)v) : 0; }
static void split58(const i128 *x, int64_t *H, int64_t *L, int nm) {
  const i128 M58 = ((i128)1 << 58) - 1;
  for (int k = 0; k < nm; k++) {
    int64_t l = (int64_t)(x[k] & M58);
    if (l >= ((int64_t)1 << 57)) l -= ((int64_t)1 << 58);
    H[k] = (int64_t)((x[k] - l) >> 58); L[k] = l;
  }
}
static void tmul_keep(i128 *out, const i128 *A, const i128 *B, int D) {
  int nm = NMON[D], NZ1[NMX], NZ2[NMX], n1 = 0, n2 = 0, na = nm, nb = nm;
  while (na && !A[na - 1]) na--;
  while (nb && !B[nb - 1]) nb--;
  if (nb < na) { const i128 *z = A; A = B; B = z; int q = na; na = nb; nb = q; }      /* the factor of lower degree outside: its zeros are passed over */
  int64_t H1[NMX], L1[NMX], H2[NMX], L2[NMX];
  i128 LL[NMX], MI[NMX], HH[NMX];
  split58(A, H1, L1, nm); split58(B, H2, L2, nm);
  for (int k = 0; k < nm; k++) { if (H1[k]) NZ1[n1++] = k; if (H2[k]) NZ2[n2++] = k; MI[k] = 0; HH[k] = 0; LL[k] = 0; }
  if (D <= 7 && 3 * na > nm) {
    const int *ps = PSTD[D]; const short *pa = PA[D], *pb = PB[D];
    for (int u = 0; u < nm; u++) { i128 s = 0; for (int p = ps[u]; p < ps[u + 1]; p++) s += (i128)L1[pa[p]] * L2[pb[p]]; LL[u] = s; }
  } else
    for (int a = 0; a < na; a++) { int lim = NMON[D - MDEG[a]]; if (lim > nb) lim = nb; const short *m = MULT[a]; int64_t x = L1[a]; if (x) for (int b = 0; b < lim; b++) LL[m[b]] += (i128)x * L2[b]; }
  for (int i = 0; i < n1; i++) { int a = NZ1[i], lim = NMON[D - MDEG[a]]; if (lim > nb) lim = nb; for (int b = 0; b < lim; b++) MI[MULT[a][b]] += (i128)H1[a] * L2[b]; }
  for (int i = 0; i < n2; i++) { int b = NZ2[i], lim = NMON[D - MDEG[b]]; if (lim > na) lim = na; for (int a = 0; a < lim; a++) MI[MULT[b][a]] += (i128)L1[a] * H2[b]; }
  for (int i = 0; i < n1; i++) for (int j = 0; j < n2; j++) if (MDEG[NZ1[i]] + MDEG[NZ2[j]] <= D) HH[MULT[NZ1[i]][NZ2[j]]] += (i128)H1[NZ1[i]] * H2[NZ2[j]];
  for (int u = 0; u < nm; u++) { 
    i128 q1 = LL[u] >> 64, q2 = MI[u] >> 6; uint64_t r1 = (uint64_t)LL[u], r2 = (uint64_t)(MI[u] & 63);
    u128 low = ((u128)r2 << 58) + (u128)r1;
    out[u] = (i128)(((u128)HH[u] << 52) + (u128)q2 + (u128)q1 + (low >> 64));
  }
}
static unsigned char USED[DMX + 1][4000];
static int empty(const unsigned char *p, int D, int wb, int nin) { 
  if (!USED[D][0]) for (int k = 0; k < NMON[D]; k++) USED[D][MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]] = 1;
  for (int s = 0; s < nin; s++) if (!USED[D][s]) {
    const unsigned char *q = p + (long)wb * s; u128 lo; memcpy(&lo, q, 16); if (lo || q[wb - 1] != 0x80) return 0;
    for (int j = 16; j < wb - 1; j++) if (q[j]) return 0;
  }
  return 1;
}
static int unpack(i128 *c, const unsigned char *p, int D, int wb) {
  if (!empty(p, D, wb, D * WT[D][1] + 1)) return 1;
  for (int k = 0; k < NMON[D]; k++) {
    const unsigned char *q = p + (long)wb * (MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]);
    u128 lo; memcpy(&lo, q, 16); i128 v = (i128)lo; unsigned char f = v < 0 ? 0xFF : 0;
    for (int j = 16; j < wb - 1; j++) if (q[j] != f) return 1;
    if (q[wb - 1] != (v < 0 ? 0x7F : 0x80)) return 1;
    if (bits(absi(v)) > 117) return 1;
    c[k] = v;
  }
  return 0;
}
static int pack(unsigned char *p, const i128 *c, int D, int wb, int nin, u128 *bd) {
  memset(p, 0, (size_t)wb * nin); for (int s = 0; s < nin; s++) p[(long)wb * s + wb - 1] = 0x80;
  *bd = 0;
  for (int k = 0; k < NMON[D]; k++) {
    if (bits(absi(c[k])) > 117) return 1;
    *bd += absi(c[k]);
    unsigned char *q = p + (long)wb * (MONT[k][0] + WT[D][0] * MONT[k][1] + WT[D][1] * MONT[k][2]);
    u128 lo = (u128)c[k]; memcpy(q, &lo, 16);
    if (c[k] < 0) { for (int j = 16; j < wb - 1; j++) q[j] = 0xFF; q[wb - 1] = 0x7F; }
  }
  return bits(*bd) > 117;
}
static void ldeg(u128 *L, u128 *T, const i128 *c, int D) {
  for (int d = 0; d <= D + 1; d++) L[d] = 0;
  for (int k = 0; k < NMON[D]; k++) L[MDEG[k]] += absi(c[k]);
  T[D + 1] = 0; for (int m = D; m >= 0; m--) T[m] = T[m + 1] + L[m];
}
static u512 hib(const u128 *Lx, const u128 *Ty, int D) { u512 s = 0; for (int i = 0; i < D; i++) s += (u512)Lx[i + 1] * (u512)Ty[D - i]; return s; }

/* ---- polynomials in a working memory that is given back at the end of every call */
typedef struct { i128 *c; u512 e; u128 bd; } P;
typedef struct { P r, i; int no; } X;            /* no = 1: a slope that is not there */
static _Thread_local char *AR; static _Thread_local size_t AP; static _Thread_local int BAD, WB;
#define ARN ((size_t)3 << 30)
static void begin(int wb) {
  if (!inited) init();
  if (!AR) { AR = mmap(0, ARN, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (AR == MAP_FAILED) { AR = 0; BAD = 1; return; } }
  AP = 0; BAD = 0; WB = wb;
}
static void *grab(size_t n) { n = (n + 63) & ~(size_t)63; if (AP + n > ARN) { BAD = 1; AP = 0; } void *p = AR + AP; AP += n; return p; }
static P pn(int D) { P p; p.c = grab((size_t)NMON[D] * 16); p.e = 0; p.bd = 0; return p; }
static X xn(int D) { X x; x.r = pn(D); x.i = pn(D); x.no = 0; return x; }
#define NONE ((X){.no = 1})
static u128 l1(const i128 *c, int nm) { u128 s = 0; for (int k = 0; k < nm; k++) s += absi(c[k]); return s; }
static P pzero(int D) { P p = pn(D); memset(p.c, 0, (size_t)NMON[D] * 16); return p; }
static X czero(int D) { X x; x.r = pzero(D); x.i = pzero(D); x.no = 0; return x; }
static void big(u128 b) { if (bits(b) > 117) BAD = 1; }
static P pconst(int D, i128 v) { P p = pzero(D); p.c[0] = v; p.bd = absi(v); big(p.bd); return p; }
static P plin(int D, i128 c, i128 h, int ax) {
  P p = pzero(D); p.c[0] = c;
  if (D == 0) { p.e = absi(h); p.bd = absi(c); } else { p.c[ax == 0 ? MIDX[1][0][0] : ax == 1 ? MIDX[0][1][0] : MIDX[0][0][1]] = h; p.bd = absi(c) + absi(h); }
  big(p.bd); return p;
}
static P padd(int D, const P *x, const P *y, int neg) { P p = pn(D); int nm = NMON[D]; if (neg) for (int k = 0; k < nm; k++) p.c[k] = x->c[k] - y->c[k]; else for (int k = 0; k < nm; k++) p.c[k] = x->c[k] + y->c[k]; p.e = x->e + y->e; p.bd = x->bd + y->bd; big(p.bd); return p; }
static P pneg(int D, const P *x) { P p = pn(D); int nm = NMON[D]; for (int k = 0; k < nm; k++) p.c[k] = -x->c[k]; p.e = x->e; p.bd = x->bd; return p; }
static P pscale(int D, i128 v, const P *x) {
  P p = pn(D); int nm = NMON[D]; if (bits(x->bd) + bits(absi(v)) > 117) { BAD = 1; memset(p.c, 0, (size_t)nm * 16); return p; }
  for (int k = 0; k < nm; k++) p.c[k] = x->c[k] * v;
  p.e = x->e * (u512)absi(v); p.bd = x->bd * absi(v); return p;
}
static X cadd(int D, const X *x, const X *y) { X z; z.r = padd(D, &x->r, &y->r, 0); z.i = padd(D, &x->i, &y->i, 0); z.no = 0; return z; }
static X csub(int D, const X *x, const X *y) { X z; z.r = padd(D, &x->r, &y->r, 1); z.i = padd(D, &x->i, &y->i, 1); z.no = 0; return z; }
static X cneg(int D, const X *x) { X z; z.r = pneg(D, &x->r); z.i = pneg(D, &x->i); z.no = 0; return z; }
static X ccst(int D, i128 kr, i128 ki) { X z; if (bits(absi(kr)) > 50 || bits(absi(ki)) > 50) BAD = 1; z.r = pconst(D, kr * ((i128)1 << 64)); z.i = pconst(D, ki * ((i128)1 << 64)); z.no = 0; return z; }
static P pcstD(int D, i128 k, int e) {
  if (bits(absi(k)) > 50) { BAD = 1; return pzero(D); }
  if (e <= 64) return pconst(D, k * ((i128)1 << (64 - e)));
  i128 v = k * ((i128)1 << 64); P p = pconst(D, e - 0 < 127 ? v >> e : v < 0 ? -1 : 0); p.e += 1; return p;
}
static X cstD(int D, i128 kr, i128 ki, int e) { X z; z.r = pcstD(D, kr, e); z.i = pcstD(D, ki, e); z.no = 0; return z; }
static X ckmul(int D, const X *x, i128 kr, i128 ki) {
  X z; z.no = 0;
  if (ki == 0) { z.r = pscale(D, kr, &x->r); z.i = pscale(D, kr, &x->i); return z; }
  if (kr == 0) { P a = pscale(D, ki, &x->i); z.r = pneg(D, &a); z.i = pscale(D, ki, &x->r); return z; }
  P a = pscale(D, kr, &x->r), b = pscale(D, ki, &x->i), c = pscale(D, kr, &x->i), d = pscale(D, ki, &x->r); z.r = padd(D, &a, &b, 1); z.i = padd(D, &c, &d, 0); return z;
}
/* ---- memory between two calls of the test: when only the radii are new, every product has its old coefficients, only the errors are computed again */
typedef struct { i128 *r, *i; u128 rb, ib; u512 na, nb, nc, nd, hr, hi; } LG;
static _Thread_local LG *LO; static _Thread_local size_t LN, LM, LCAP; static _Thread_local int LMODE; static _Thread_local char *BR; static _Thread_local size_t BP;   /* LMODE 0 = off, 1 = write down, 2 = use again */
#define BRN ((size_t)2 << 30)
static void *keep(size_t n) { n = (n + 63) & ~(size_t)63; if (!BR) { BR = mmap(0, BRN, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (BR == MAP_FAILED) { BR = 0; return 0; } } if (BP + n > BRN) return 0; void *p = BR + BP; BP += n; return p; }
static X again(int D, const X *x, const X *y) {
  X z; z.no = 0; if (LN >= LM) { BAD = 1; return xn(D); }
  const LG *q = LO + LN++; const P *a = &x->r, *b = &x->i, *c = &y->r, *d = &y->i; u512 one = 1, r = (one << 64) - 1; int nm = NMON[D]; z.r.c = q->r; z.i.c = q->i; z.r.bd = q->rb; z.i.bd = q->ib;
  z.r.e = ((q->na * c->e + q->nc * a->e + q->nb * d->e + q->nd * b->e + a->e * c->e + b->e * d->e + q->hr + r) >> 64) + (u512)(2 * nm);
  z.i.e = ((q->na * d->e + q->nd * a->e + q->nb * c->e + q->nc * b->e + a->e * d->e + b->e * c->e + q->hi + r) >> 64) + (u512)(2 * nm);
  if (z.r.e >> 230 || z.i.e >> 230) BAD = 1;
  return z;
}
static X cmul(int D, const X *x, const X *y, int we) {
  if (LMODE == 2) return again(D, x, y);
  X z = xn(D); LG g; memset(&g, 0, sizeof g); int nm = NMON[D]; const P *a = &x->r, *b = &x->i, *c = &y->r, *d = &y->i; i128 s[NMX], k1[NMX], k2[NMX], k3[NMX];
  u128 u = a->bd + b->bd, v = c->bd + d->bd; int lim = 8 * WB - 2 < 180 ? 8 * WB - 2 : 180;
  if (BAD || bits(u) > 117 || bits(v) > 117 || (u512)u * (u512)v >= (u512)1 << lim) { BAD = 1; memset(z.r.c, 0, (size_t)nm * 16); memset(z.i.c, 0, (size_t)nm * 16); return z; }
  if (we) {
    u128 L[4][DMX + 2], T[4][DMX + 2]; ldeg(L[0], T[0], a->c, D); ldeg(L[1], T[1], b->c, D); ldeg(L[2], T[2], c->c, D); ldeg(L[3], T[3], d->c, D);
    u512 na = T[0][0], nb = T[1][0], nc = T[2][0], nd = T[3][0], one = 1, r = (one << 64) - 1, er, ei;
    g.na = na; g.nb = nb; g.nc = nc; g.nd = nd; g.hr = hib(L[0], T[2], D) + hib(L[1], T[3], D); g.hi = hib(L[0], T[3], D) + hib(L[1], T[2], D);
    er = na * c->e + nc * a->e + nb * d->e + nd * b->e + a->e * c->e + b->e * d->e + g.hr;
    ei = na * d->e + nd * a->e + nb * c->e + nc * b->e + a->e * d->e + b->e * c->e + g.hi;
    z.r.e = ((er + r) >> 64) + (u512)(2 * nm); z.i.e = ((ei + r) >> 64) + (u512)(2 * nm);
    if (z.r.e >> 230 || z.i.e >> 230) BAD = 1;
  }
  for (int k = 0; k < nm; k++) s[k] = a->c[k] + b->c[k];
  tmul_keep(k1, c->c, s, D);
  for (int k = 0; k < nm; k++) s[k] = c->c[k] + d->c[k];
  tmul_keep(k2, b->c, s, D);
  for (int k = 0; k < nm; k++) s[k] = d->c[k] - c->c[k];
  tmul_keep(k3, a->c, s, D);
  for (int k = 0; k < nm; k++) { z.r.c[k] = k1[k] - k2[k]; z.i.c[k] = k1[k] + k3[k]; }
  z.r.bd = l1(z.r.c, nm); z.i.bd = l1(z.i.c, nm); big(z.r.bd); big(z.i.bd);
  if (LMODE == 1) { /* write down */
    if (LN >= LCAP) { size_t m = LCAP ? 2 * LCAP : 4096; LG *p = realloc(LO, m * sizeof *p); if (!p) { LMODE = 0; return z; } LO = p; LCAP = m; }
    g.r = keep((size_t)nm * 16); g.i = g.r ? keep((size_t)nm * 16) : 0; if (!g.i) { LMODE = 0; return z; }
    memcpy(g.r, z.r.c, (size_t)nm * 16); memcpy(g.i, z.i.c, (size_t)nm * 16); g.rb = z.r.bd; g.ib = z.i.bd; LO[LN++] = g; }
  return z;
}
/* cast to another degree: what falls away goes into the error; the bound stays */
static P pcast(int Ds, int Dd, const P *x) {
  P p = pn(Dd); int ns = NMON[Ds], nd = NMON[Dd], n = ns < nd ? ns : nd; memcpy(p.c, x->c, (size_t)n * 16); if (nd > n) memset(p.c + n, 0, (size_t)(nd - n) * 16);
  p.e = x->e + (u512)(ns > n ? l1(x->c + n, ns - n) : 0); p.bd = x->bd; return p;
}
static X ccast(int Ds, int Dd, const X *x) { X z; z.r = pcast(Ds, Dd, &x->r); z.i = pcast(Ds, Dd, &x->i); z.no = x->no; return z; }
/* ---- straight-line programs: rows op, a, b, c with op 0 v, 1 c, 2 a, 3 s, 4 m, 5 n, 6 k, 7 p, 8 d */
typedef struct { int op; int64_t a, b, c; } I;
typedef struct { int n; const I *p; } PR;
static X tpow(int D, const X *A, int m, int we) { X acc = *A; for (int t = 0; t < m; t++) acc = cmul(D, &acc, A, we); return acc; }
static const X *at(const X *r, int n, int64_t i, const X *z) { return i >= 0 && i < n ? r + i : z; }
static X *values(int D, const X *env, int ne, PR p, int we) {
  X *R = grab(sizeof(X) * (size_t)p.n), Z = czero(D);
  for (int t = 0; t < p.n; t++) { const I *q = p.p + t; const X *x = at(R, t, q->a, &Z), *y = at(R, t, q->b, &Z);
    switch (q->op) {
      case 0: R[t] = *at(env, ne, q->a, &Z); break;
      case 1: R[t] = ccst(D, q->a, q->b); break;
      case 2: R[t] = cadd(D, x, y); break;
      case 3: R[t] = csub(D, x, y); break;
      case 4: R[t] = cmul(D, x, y, we); break;
      case 5: R[t] = cneg(D, x); break;
      case 6: R[t] = ckmul(D, x, q->b, q->c); break;
      case 7: { X u = tpow(D, x, q->b > 2 ? (int)q->b - 2 : 0, we); R[t] = cmul(D, &u, x, we); break; }
      default: R[t] = cstD(D, q->a, q->b, (int)q->c);
    }
    if (BAD) return R; }
  return R;
}
/* values and slopes: S[t * (nu + 1)] the value, behind it the nu slopes */
static X *slopes(int D, int k, int nu, const X *env, int ne, PR p, int we) {
  int w = nu + 1; X *S = grab(sizeof(X) * (size_t)p.n * w), Z = czero(D), *Q = grab(sizeof(X) * w); Q[0] = Z; for (int j = 1; j < w; j++) Q[j] = NONE;
  for (int t = 0; t < p.n; t++) { const I *q = p.p + t; X *o = S + (size_t)t * w; const X *x = q->a >= 0 && q->a < t ? S + q->a * w : Q, *y = q->b >= 0 && q->b < t ? S + q->b * w : Q;
    switch (q->op) {
      case 0: o[0] = *at(env, ne, q->a, &Z); for (int j = 0; j < nu; j++) o[1 + j] = k <= q->a && q->a - k == j ? ccst(D, 1, 0) : NONE; break;
      case 1: o[0] = ccst(D, q->a, q->b); for (int j = 1; j < w; j++) o[j] = NONE; break;
      case 2: case 3: { int neg = q->op == 3; o[0] = neg ? csub(D, x, y) : cadd(D, x, y);
        for (int j = 1; j < w; j++) o[j] = x[j].no && y[j].no ? NONE : y[j].no ? x[j] : x[j].no ? (neg ? cneg(D, y + j) : y[j]) : neg ? csub(D, x + j, y + j) : cadd(D, x + j, y + j);
        break; }
      case 4: o[0] = cmul(D, x, y, we);
        for (int j = 1; j < w; j++) {
          if (x[j].no && y[j].no) o[j] = NONE; else if (x[j].no) o[j] = cmul(D, x, y + j, we); else if (y[j].no) o[j] = cmul(D, x + j, y, we);
          else { X u = cmul(D, x, y + j, we), v = cmul(D, x + j, y, we); o[j] = cadd(D, &u, &v); } }
        break;
      case 5: o[0] = cneg(D, x); for (int j = 1; j < w; j++) o[j] = x[j].no ? NONE : cneg(D, x + j); break;
      case 6: o[0] = ckmul(D, x, q->b, q->c); for (int j = 1; j < w; j++) o[j] = x[j].no ? NONE : ckmul(D, x + j, q->b, q->c); break;
      case 7: { X u = tpow(D, x, q->b > 2 ? (int)q->b - 2 : 0, we), m = ckmul(D, &u, q->b, 0); o[0] = cmul(D, &u, x, we); for (int j = 1; j < w; j++) o[j] = x[j].no ? NONE : cmul(D, &m, x + j, we); break; }
      default: o[0] = cstD(D, q->a, q->b, (int)q->c); for (int j = 1; j < w; j++) o[j] = NONE;
    }
    if (BAD) return S; }
  return S;
}
static void params(int D, X *env, int k, const i128 *pc, const i128 *h) { for (int t = 0; t < k; t++) { env[t].r = plin(D, pc[t], h[t], t); env[t].i = pzero(D); env[t].no = 0; } }
static X *matmul(int D, int n, const X *A, const X *B) {
  X *R = grab(sizeof(X) * (size_t)n * n);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { X acc = czero(D); for (int l = 0; l < n; l++) if (!A[i * n + l].no) { X u = cmul(D, A + i * n + l, B + l * n + j, 0); acc = cadd(D, &acc, &u); } R[i * n + j] = acc; }
  return R;
}
/* ---- in and out */
static P getp(const unsigned char **in, int D) { P p = pn(D); long nb = (long)WB * (D * WT[D][1] + 1); if (D == 0) { u128 lo; memcpy(&lo, *in, 16); p.c[0] = (i128)lo; } else if (unpack(p.c, *in, D, WB)) { BAD = 1; memset(p.c, 0, (size_t)NMON[D] * 16); } *in += nb; memcpy(&p.e, *in, 64); *in += 64; memcpy(&p.bd, *in, 16); *in += 16; return p; }
static void putp(unsigned char **out, const P *p, int D) { int nin = D * WT[D][1] + 1; u128 b; if (pack(*out, p->c, D, WB, nin, &b)) BAD = 1; *out += (long)WB * nin; memcpy(*out, &p->e, 64); *out += 64; memcpy(*out, &p->bd, 16); *out += 16; }
static void rd(i128 *v, const unsigned char **in, int n) { memcpy(v, *in, (size_t)n * 16); *in += (size_t)n * 16; }

/* centre and preconditioner. in: pc, h (np numbers each), x0 (2 nu), y0 (2 nu^2), 16 bytes each; out: X (nu complex, degree xdeg), Y (nu x nu, degree ydeg) */
int tc_newton(int wb, int k, int nu, int np, int xdeg, int ydeg, const I *prog, int nprog, const int *outs, const unsigned char *in, unsigned char *out) {
  begin(wb); if (BAD || xdeg > DMX || ydeg > 7 || nu > 16 || np > 8) return 2;
  PR p = {nprog, prog}; i128 pc[8], h[8], v[2 * 16 * 17]; rd(pc, &in, np); rd(h, &in, np); X x[16], y[256]; int cur = 0;
  rd(v, &in, 2 * nu); for (int j = 0; j < nu; j++) { x[j].r = pconst(0, v[2 * j]); x[j].i = pconst(0, v[2 * j + 1]); x[j].no = 0; }
  rd(v, &in, 2 * nu * nu); X y0[256]; for (int j = 0; j < nu * nu; j++) { y0[j].r = pconst(0, v[2 * j]); y0[j].i = pconst(0, v[2 * j + 1]); y0[j].no = 0; y[j] = y0[j]; }
  for (int D = 1; D <= xdeg; D++) {
    X env[24], Yc[256]; params(D, env, np, pc, h); for (int j = 0; j < nu; j++) env[np + j] = ccast(D - 1, D, x + j);
    X *V = values(D, env, np + nu, p, 0), Z = czero(D); if (BAD) return 1;
    for (int j = 0; j < nu * nu; j++) Yc[j] = ccast(0, D, y0 + j);
    for (int a = 0; a < nu; a++) { X acc = czero(D); for (int j = 0; j < nu; j++) { X u = cmul(D, Yc + a * nu + j, at(V, nprog, outs[j], &Z), 0); acc = cadd(D, &acc, &u); } x[a] = csub(D, env + np + a, &acc); }
    if (BAD) return 1;
  }
  { int D = ydeg; X env[24]; params(D, env, np, pc, h); for (int j = 0; j < nu; j++) env[np + j] = ccast(xdeg, D, x + j);
    X *S = slopes(D, k, nu, env, np + nu, p, 0); if (BAD) return 1;
    X J[256]; for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) J[i * nu + j] = outs[i] >= 0 && outs[i] < nprog ? S[(size_t)outs[i] * (nu + 1) + 1 + j] : NONE;
    int m = 0, fuel = 8;
    while (fuel-- > 0 && m < ydeg) { m = 2 * m + 1 < ydeg ? 2 * m + 1 : ydeg; X Jm[256], Yq[256], Zz[256];
      for (int j = 0; j < nu * nu; j++) { Jm[j] = J[j].no ? NONE : ccast(ydeg, m, J + j); Yq[j] = ccast(cur, m, y + j); }
      X *JY = matmul(m, nu, Jm, Yq); for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) { X two = ccst(m, i == j ? 2 : 0, 0); Zz[i * nu + j] = csub(m, &two, JY + i * nu + j); }
      X *R = matmul(m, nu, Yq, Zz); for (int j = 0; j < nu * nu; j++) y[j] = R[j];
      cur = m; if (BAD) return 1; }
  }
  for (int j = 0; j < nu; j++) { putp(&out, &x[j].r, xdeg); putp(&out, &x[j].i, xdeg); }
  for (int j = 0; j < nu * nu; j++) { putp(&out, &y[j].r, cur); putp(&out, &y[j].i, cur); }
  return BAD;
}
/* the numbers of the test. in: pc, h, rR, rI (nu numbers of 16 bytes each), X (degree DC), Y (degree DY); out (64 bytes each): the 2 nu sizes of Y F, then for all a, b the sizes of the real and the imaginary part of 1 - Y S */
int tc_core(int wb, int k, int nu, int np, int DR, int DM, int DC, int DY, const I *prog, int nprog, const int *outs, const unsigned char *in, unsigned char *out) {
  begin(wb); if (BAD || DR > DMX || DM > DMX || DC > DMX || DY > DMX || nu > 16 || np > 8) return 2;
  /* the same certificate as in the last call, but for the radii? */
  static _Thread_local unsigned char *KEY; static _Thread_local size_t KN, KC; static _Thread_local unsigned char KA[64 * 32]; size_t l1_ = (size_t)32 * np, l2 = (size_t)32 * nu, l3 = (size_t)2 * nu * ((size_t)wb * (DC * WT[DC][1] + 1) + 80) + (size_t)2 * nu * nu * ((size_t)wb * (DY * WT[DY][1] + 1) + 80), lp = (size_t)nprog * sizeof(I), lo = (size_t)nu * sizeof(int);
  int64_t head[9] = {wb, k, nu, np, DR, DM, DC, DY, nprog}; size_t n = sizeof head + lp + lo + l1_ + l3; int same = KN == n && !memcmp(KEY, head, sizeof head) && !memcmp(KEY + sizeof head, prog, lp) && !memcmp(KEY + sizeof head + lp, outs, lo) && !memcmp(KEY + sizeof head + lp + lo, in, l1_), samex;
  static _Thread_local X FK[16]; static _Thread_local i128 *FB; static _Thread_local size_t FC, LS, BS;      /* values of the equations at degree DR, and how many products belong to the slopes: they depend on X only */
  { size_t lx = (size_t)2 * nu * ((size_t)wb * (DC * WT[DC][1] + 1) + 80); const unsigned char *a = KEY + sizeof head + lp + lo + l1_, *b = in + l1_ + l2; samex = same && !memcmp(a, b, lx); same = samex && !memcmp(a + lx, b + lx, l3 - lx); }
  if (!same) { KN = 0; if (KC < n) { unsigned char *q = realloc(KEY, n); if (q) { KEY = q; KC = n; } } if (KC >= n) { memcpy(KEY, head, sizeof head); memcpy(KEY + sizeof head, prog, lp); memcpy(KEY + sizeof head + lp, outs, lo); memcpy(KEY + sizeof head + lp + lo, in, l1_); memcpy(KEY + sizeof head + lp + lo + l1_, in + l1_ + l2, l3); } }
  PR p = {nprog, prog}; i128 pc[8], h[8], rR[16], rI[16]; rd(pc, &in, np); rd(h, &in, np); rd(rR, &in, nu); rd(rI, &in, nu); X x[16], y[256];
  for (int j = 0; j < nu; j++) { x[j].r = getp(&in, DC); x[j].i = getp(&in, DC); x[j].no = 0; }
  for (int j = 0; j < nu * nu; j++) { y[j].r = getp(&in, DY); y[j].i = getp(&in, DY); y[j].no = 0; }
  if (BAD) return 1;
  for (int j = 0; j < nu; j++) { x[j].r.e = x[j].i.e = 0; x[j].r.bd = l1(x[j].r.c, NMON[DC]); x[j].i.bd = l1(x[j].i.c, NMON[DC]); }
  for (int j = 0; j < nu * nu; j++) { y[j].r.e = y[j].i.e = 0; y[j].r.bd = l1(y[j].r.c, NMON[DY]); y[j].i.bd = l1(y[j].i.c, NMON[DY]); }
  u512 q; X env[24]; params(DR, env, np, pc, h); for (int j = 0; j < nu; j++) env[np + j] = ccast(DC, DR, x + j);
  if (same) memcpy(out, KA, (size_t)128 * nu); else { X YR[256];
    if (!samex) {                    /* the values, kept for the next call with the same X */
      X *V = values(DR, env, np + nu, p, 1), Z = czero(DR); if (BAD) return 1;
      size_t m = (size_t)NMON[DR], w = m * 2 * nu; if (FC < w) { i128 *q = realloc(FB, w * 16); if (!q) return 2; FB = q; FC = w; }
      for (int j = 0; j < nu; j++) { const X *v = at(V, nprog, outs[j], &Z); FK[j] = *v; FK[j].r.c = FB + 2 * j * m; FK[j].i.c = FB + (2 * j + 1) * m; memcpy(FK[j].r.c, v->r.c, m * 16); memcpy(FK[j].i.c, v->i.c, m * 16); } }
    for (int j = 0; j < nu * nu; j++) YR[j] = ccast(DY, DR, y + j);
    u512 im[16]; for (int a = 0; a < nu; a++) { X acc = czero(DR); for (int j = 0; j < nu; j++) { X u = cmul(DR, YR + a * nu + j, FK + j, 1); acc = cadd(DR, &acc, &u); }
      q = (u512)l1(acc.r.c, NMON[DR]) + acc.r.e; memcpy(out + 64 * a, &q, 64); im[a] = (u512)l1(acc.i.c, NMON[DR]) + acc.i.e; }
    for (int a = 0; a < nu; a++) memcpy(out + 64 * (nu + a), im + a, 64); memcpy(KA, out, (size_t)128 * nu); }
  if (BAD) return 1;
  if (samex) { LMODE = 2; LN = 0; } else { LMODE = 1; LN = LM = 0; BP = 0; }
  out += 64 * 2 * nu; params(DM, env, np, pc, h);
  for (int j = 0; j < nu; j++) { env[np + j] = ccast(DC, DM, x + j); env[np + j].r.e += (u512)(u128)rR[j]; env[np + j].i.e += (u512)(u128)rI[j]; }
  { X *S = slopes(DM, k, nu, env, np + nu, p, 1), YM[256]; if (BAD) { LMODE = 0; KN = 0; return 1; }
    if (!samex) { LS = LN; BS = BP; } else if (!same) { LMODE = 1; LN = LS; BP = BS; }      /* new Y: the products behind the slopes are written down anew */
    for (int j = 0; j < nu * nu; j++) YM[j] = ccast(DY, DM, y + j);
    for (int a = 0; a < nu; a++) for (int b = 0; b < nu; b++) { X acc = ccst(DM, a == b, 0);
      for (int j = 0; j < nu; j++) if (outs[j] >= 0 && outs[j] < nprog) { const X *s = S + (size_t)outs[j] * (nu + 1) + 1 + b; if (!s->no) { X u = cmul(DM, YM + a * nu + j, s, 1); acc = csub(DM, &acc, &u); } }
      q = (u512)l1(acc.r.c, NMON[DM]) + acc.r.e; memcpy(out, &q, 64); q = (u512)l1(acc.i.c, NMON[DM]) + acc.i.e; memcpy(out + 64, &q, 64); out += 128; } }
  if (BAD) KN = 0; else if (LMODE == 1 && KC >= n) { LM = LN; KN = n; } else if (LMODE == 0) KN = 0;
  LMODE = 0; return BAD;
}
/* the values of a program: in: ne complex polynomials of degree D, out: the nprog values */
int tc_values(int wb, int D, int ne, const I *prog, int nprog, const unsigned char *in, unsigned char *out) {
  begin(wb); if (BAD || D > DMX || ne > 64) return 2;
  X env[64]; for (int j = 0; j < ne; j++) { env[j].r = getp(&in, D); env[j].i = getp(&in, D); env[j].no = 0; }
  if (BAD) return 1;
  PR p = {nprog, prog}; X *V = values(D, env, ne, p, 1); if (BAD) return 1;
  for (int t = 0; t < nprog; t++) { putp(&out, &V[t].r, D); putp(&out, &V[t].i, D); }
  return BAD;
}
/* the environment of the hulls: X (degree DC, errors dropped) cut to degree DM, what falls away and the radii go into the error. in: rR, rI (nu numbers of 16 bytes), X; out: nu complex polynomials of degree DM */
int tc_env(int wb, int nu, int DC, int DM, const unsigned char *in, unsigned char *out) {
  begin(wb); if (BAD || DC > DMX || DM > DMX || nu > 64) return 2;
  i128 r[128]; rd(r, &in, 2 * nu);
  for (int j = 0; j < nu; j++) for (int q = 0; q < 2; q++) { P p = getp(&in, DC); p.e = 0; p.bd = l1(p.c, NMON[DC]); P z = pcast(DC, DM, &p); z.e += (u512)(u128)r[q * nu + j]; putp(&out, &z, DM); if (BAD) return 1; }
  return 0;
}
