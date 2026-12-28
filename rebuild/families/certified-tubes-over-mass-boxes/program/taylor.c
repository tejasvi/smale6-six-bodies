/* Whole-number arithmetic of the inner values of the row program: a complex polynomial of degree at most D in three parameters
   (coefficients at the scale 2^64 as 128-bit integers, monomials by rising degree), one error and one bound for the real and for the
   imaginary part.  Products are cut at degree D, every coefficient is rounded down, everything cut off or rounded goes into the errors.
   A size of 2^118 or more ends the call with 1: exact or not at all.
   One value in memory: 2 nmon(D) coefficients (real parts, then imaginary parts), 2 errors, 2 bounds, 16 bytes each.
   Compile: cc -O2 -shared -fPIC -o taylor.so taylor.c */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
enum { DMAX = 12, MMAX = 455 };
#define LIM ((u128)1 << 118)
typedef struct { int D, nm; int cnt[DMAX + 2]; int deg[MMAX]; int *idx; } Kit;
typedef struct { int has, nd; i128 *c; u128 e[2], bd[2], er, n1[2]; u128 dg[2][DMAX + 1]; } XG;
typedef struct { u128 lo, hi; } u256;
typedef struct { char *p; size_t n, cap; } Arena;

static int nmon(int D) { return (D + 1) * (D + 2) * (D + 3) / 6; }
static Kit kits[DMAX + 1];
static Kit *kit(int D) {
  Kit *K = &kits[D]; if (K->idx) return K;
  int t[MMAX][3], n = 0; for (int d = 0; d <= D; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { t[n][0] = d - i; t[n][1] = i - j; t[n][2] = j; K->deg[n] = d; n++; }
  K->D = D; K->nm = n; for (int d = 0; d <= D; d++) K->cnt[d] = nmon(d);
  int *ix = malloc(sizeof(int) * n * n);
  for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) { int d = K->deg[a] + K->deg[b]; if (d > D) { ix[a * n + b] = -1; continue; }
    int i = t[a][1] + t[a][2] + t[b][1] + t[b][2], j = t[a][2] + t[b][2]; ix[a * n + b] = (d ? nmon(d - 1) : 0) + i * (i + 1) / 2 + j; }
  K->idx = ix; return K; }
static void *al(Arena *A, size_t n) { n = (n + 63) & ~(size_t)63; if (A->n + n > A->cap) return 0; void *r = A->p + A->n; A->n += n; return r; }
static inline u128 ab(i128 v) { return v < 0 ? -(u128)v : (u128)v; }
static inline void addmul(u256 *z, u128 a, u128 b) {
  u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
  u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10, lo = (u128)(u64)p00 | (mid << 64), hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
  z->lo += lo; z->hi += hi + (z->lo < lo); }
static inline int ceilS(u256 z, u128 *r) { u128 k = ((u128)1 << 64) - 1; z.lo += k; z.hi += (z.lo < k); if (z.hi >> 53) return 1; *r = (z.hi << 64) | (z.lo >> 64); return 0; }
static void norms(const Kit *K, XG *x) { if (x->nd || !x->has) return;
  for (int p = 0; p < 2; p++) { const i128 *c = x->c + p * K->nm; u128 s = 0; int m = 0; for (int d = 0; d <= K->D; d++) { u128 q = 0; for (; m < K->cnt[d]; m++) q += ab(c[m]); x->dg[p][d] = q; s += q; } x->n1[p] = s; } x->nd = 1; }
static inline void hiB(const Kit *K, u256 *z, const u128 *x, const u128 *tail) { for (int i = 0; i < K->D; i++) addmul(z, x[i + 1], tail[K->D - i]); }
/* truncated product, floor(coefficient / 2^64) */
static void pmul(const Kit *K, const i128 *x, const i128 *y, i128 *r) {
  int nm = K->nm; u128 S0[MMAX]; i128 S1[MMAX], S2[MMAX]; memset(S0, 0, sizeof(u128) * nm); memset(S1, 0, sizeof(i128) * nm); memset(S2, 0, sizeof(i128) * nm); u64 y0[MMAX]; i64 y1[MMAX];
  for (int j = 0; j < nm; j++) { y0[j] = (u64)y[j]; y1[j] = (i64)(y[j] >> 64); }
  for (int i = 0; i < nm; i++) { if (!x[i]) continue; u64 a0 = (u64)x[i]; i64 a1 = (i64)(x[i] >> 64); int m = K->cnt[K->D - K->deg[i]]; const int *ix = K->idx + (size_t)i * nm;
    for (int j = 0; j < m; j++) { int k = ix[j]; u128 p = (u128)a0 * y0[j]; S0[k] += (u64)p; S1[k] += (i128)(u64)(p >> 64) + (i128)a1 * (i128)y0[j] + (i128)y1[j] * (i128)a0; S2[k] += (i128)a1 * y1[j]; } }
  for (int k = 0; k < nm; k++) r[k] = (i128)(S0[k] >> 64) + S1[k] + (i128)((u128)S2[k] << 64); }

static int chk(const XG *z) { return z->e[0] >= LIM || z->e[1] >= LIM || z->bd[0] >= LIM || z->bd[1] >= LIM || z->er >= LIM; }
static void zero(XG *z) { memset(z, 0, sizeof *z); }
static int neg(const Kit *K, Arena *A, XG *z, const XG *x) { *z = *x; if (!x->has) return 0; z->c = al(A, sizeof(i128) * 2 * K->nm); if (!z->c) return 2; for (int i = 0; i < 2 * K->nm; i++) z->c[i] = -x->c[i]; return 0; }
static int addsub(const Kit *K, Arena *A, XG *z, const XG *x, const XG *y, int sg) {
  if (!y->has) { u128 er = x->er + y->er; *z = *x; z->er = er; return chk(z); }
  if (!x->has) { u128 er = x->er + y->er; int r = 0; if (sg > 0) *z = *y; else r = neg(K, A, z, y); z->er = er; return r ? r : chk(z); }
  zero(z); z->has = 1; z->c = al(A, sizeof(i128) * 2 * K->nm); if (!z->c) return 2;
  if (sg > 0) for (int i = 0; i < 2 * K->nm; i++) z->c[i] = x->c[i] + y->c[i]; else for (int i = 0; i < 2 * K->nm; i++) z->c[i] = x->c[i] - y->c[i];
  for (int p = 0; p < 2; p++) { z->e[p] = x->e[p] + y->e[p]; z->bd[p] = x->bd[p] + y->bd[p]; } z->er = x->er + y->er; return chk(z); }
static int mul(const Kit *K, Arena *A, XG *z, XG *x, XG *y) {
  zero(z); int nm = K->nm, D = K->D; norms(K, x); norms(K, y);
  u128 sx = x->has ? x->n1[0] + x->e[0] + x->n1[1] + x->e[1] : 0, sy = y->has ? y->n1[0] + y->e[0] + y->n1[1] + y->e[1] : 0; if (sx >= LIM || sy >= LIM) return 1;
  u256 q = {0, 0}; addmul(&q, x->er, sy); addmul(&q, y->er, sx); addmul(&q, x->er, y->er); if (ceilS(q, &z->er)) return 1;
  if (!x->has || !y->has) return chk(z);
  u256 g = {0, 0}; addmul(&g, x->bd[0] + x->bd[1], y->bd[0] + y->bd[1]); if (g.hi >> 54) return 1;   /* product >= 2^182: far inside the twin guard 2^190 */
  z->has = 1; z->c = al(A, sizeof(i128) * 2 * nm); if (!z->c) return 2;
  const i128 *a = x->c, *b = x->c + nm, *c = y->c, *d = y->c + nm; i128 s[MMAX], P1[MMAX], P2[MMAX], P3[MMAX];
  for (int i = 0; i < nm; i++) s[i] = a[i] + b[i]; pmul(K, s, c, P1);
  for (int i = 0; i < nm; i++) s[i] = c[i] + d[i]; pmul(K, b, s, P2);
  for (int i = 0; i < nm; i++) s[i] = d[i] - c[i]; pmul(K, a, s, P3);
  for (int i = 0; i < nm; i++) { z->c[i] = P1[i] - P2[i]; z->c[nm + i] = P1[i] + P3[i]; }
  u128 tc[2][DMAX + 2]; for (int p = 0; p < 2; p++) { tc[p][D + 1] = 0; for (int e = D; e >= 0; e--) tc[p][e] = tc[p][e + 1] + y->dg[p][e]; }
  u128 na = x->n1[0], nb = x->n1[1], nc = y->n1[0], nd = y->n1[1], ae = x->e[0], be = x->e[1], ce = y->e[0], de = y->e[1]; u256 r = {0, 0}, w = {0, 0};
  addmul(&r, na, ce); addmul(&r, nc, ae); addmul(&r, nb, de); addmul(&r, nd, be); addmul(&r, ae, ce); addmul(&r, be, de); hiB(K, &r, x->dg[0], tc[0]); hiB(K, &r, x->dg[1], tc[1]);
  addmul(&w, na, de); addmul(&w, nd, ae); addmul(&w, nb, ce); addmul(&w, nc, be); addmul(&w, ae, de); addmul(&w, be, ce); hiB(K, &w, x->dg[0], tc[1]); hiB(K, &w, x->dg[1], tc[0]);
  if (ceilS(r, &z->e[0]) || ceilS(w, &z->e[1])) return 1; z->e[0] += 2 * nm; z->e[1] += 2 * nm; norms(K, z); z->bd[0] = z->n1[0]; z->bd[1] = z->n1[1]; return chk(z); }
static int kmul(const Kit *K, Arena *A, XG *z, const XG *x, i64 kr, i64 ki) {
  zero(z); u128 ar = ab(kr), ai = ab(ki); if (x->er && (ar + ai) && x->er > (LIM - 1) / (ar + ai)) return 1; z->er = x->er * (ar + ai); if (!x->has) return chk(z);
  for (int p = 0; p < 2; p++) if ((ar + ai) && (x->bd[p] > (LIM - 1) / (ar + ai) || x->e[p] > (LIM - 1) / (ar + ai))) return 1;
  int nm = K->nm; z->has = 1; z->c = al(A, sizeof(i128) * 2 * nm); if (!z->c) return 2; const i128 *a = x->c, *b = x->c + nm;
  for (int i = 0; i < nm; i++) { z->c[i] = a[i] * kr - b[i] * ki; z->c[nm + i] = b[i] * kr + a[i] * ki; }
  z->e[0] = x->e[0] * ar + x->e[1] * ai; z->e[1] = x->e[1] * ar + x->e[0] * ai; z->bd[0] = x->bd[0] * ar + x->bd[1] * ai; z->bd[1] = x->bd[1] * ar + x->bd[0] * ai; return chk(z); }
/* the calls: a, b, r are values in memory */
static XG wrap(const Kit *K, char *b) { XG x; memset(&x, 0, sizeof x); x.has = 1; x.c = (i128 *)b; u128 *t = (u128 *)(b + 32 * (size_t)K->nm); x.e[0] = t[0]; x.e[1] = t[1]; x.bd[0] = t[2]; x.bd[1] = t[3]; return x; }
static int put(const Kit *K, const XG *z, char *b) { memcpy(b, z->c, 32 * (size_t)K->nm); u128 *t = (u128 *)(b + 32 * (size_t)K->nm); t[0] = z->e[0]; t[1] = z->e[1]; t[2] = z->bd[0]; t[3] = z->bd[1]; return 0; }
static char scr[1 << 20] __attribute__((aligned(64)));
int el_size(int D) { return 32 * nmon(D) + 64; }
int el_add(int D, char *a, char *b, char *r, int sg) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), y = wrap(K, b), z; int e = addsub(K, &A, &z, &x, &y, sg); return e ? e : put(K, &z, r); }
int el_neg(int D, char *a, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), z; int e = neg(K, &A, &z, &x); return e ? e : put(K, &z, r); }
int el_kmul(int D, char *a, i64 kr, i64 ki, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), z; int e = kmul(K, &A, &z, &x, kr, ki); return e ? e : put(K, &z, r); }
int el_mul(int D, char *a, char *b, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), y = wrap(K, b), z; int e = mul(K, &A, &z, &x, &y); return e ? e : put(K, &z, r); }
void el_mag(int D, char *a, u128 *out) { Kit *K = kit(D); XG x = wrap(K, a); norms(K, &x); out[0] = x.n1[0]; out[1] = x.n1[1]; out[2] = x.n1[0] + x.n1[1] + x.e[0] + x.e[1]; }
