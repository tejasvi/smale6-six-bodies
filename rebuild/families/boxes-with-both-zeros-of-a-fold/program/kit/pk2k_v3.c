/* pk2k_v3.c (= v2 with range 2^118 instead of 2^108, constants up to 2^54 in value, and the floating-point program solver pf_solve): exact integer kernel of the PK2 single-zero row test, same integers as the Python twin (pk2_xg_twin_v2 over pk2_mixtm5_twin_v1; S = 64, w = 192) for values with 0 or 1 kernel-coordinate
   coefficient.  A coefficient polynomial is stored as i128 per monomial (graded order of monos(D)), an error natural per part, a bound bd per part and the outer error er.  Whenever a size reaches 2^118 (or a product 2^182; for a fixed target monomial every index of a factor occurs once, so the sums stay below 2^121) the call
   returns 1 and the caller uses the Python twin: exact or not at all.  Two entry points: pk2_A (residual row norms A[a]) and pk2_B (slope row norms B[a][b] at given radii). */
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
static int cst(const Kit *K, Arena *A, XG *z, i64 kr, i64 ki, int sh) { zero(z); if (sh < 0 || sh > 64) return 1; z->has = 1; z->c = al(A, sizeof(i128) * 2 * K->nm); if (!z->c) return 2; memset(z->c, 0, sizeof(i128) * 2 * K->nm);
  if (ab(kr) >> (117 - sh) || ab(ki) >> (117 - sh)) return 1; z->c[0] = (i128)kr << sh; z->c[K->nm] = (i128)ki << sh; z->bd[0] = ab(z->c[0]); z->bd[1] = ab(z->c[K->nm]); return 0; }
static u128 magN(const Kit *K, XG *x) { norms(K, x); return (x->has ? x->n1[0] + x->e[0] + x->n1[1] + x->e[1] : 0) + x->er; }
/* data polynomial of degree dd, cast to degree K->D: dropped part goes to the error, bd stays the full sum */
static int data(const Kit *K, Arena *A, XG *z, const i128 *src, int dd, u128 er) { zero(z); int n = nmon(dd), m = n < K->nm ? n : K->nm; z->has = 1; z->er = er; z->c = al(A, sizeof(i128) * 2 * K->nm); if (!z->c) return 2; memset(z->c, 0, sizeof(i128) * 2 * K->nm);
  for (int p = 0; p < 2; p++) { u128 s = 0, t = 0; for (int i = 0; i < n; i++) { u128 q = ab(src[p * n + i]); if (q >= LIM) return 1; s += q; if (i >= m) t += q; else z->c[p * K->nm + i] = src[p * n + i]; } z->bd[p] = s; z->e[p] = t; } return chk(z); }

enum { VAR, CST, ADD, SUB, MUL, NEG, KMUL, POW, CSTD };
#define T(e) do { int r_ = (e); if (r_) { rc = r_; goto done; } } while (0)
/* env: entry i of 2N + 3: ehas[i], coefficients ecoef[i] (2 x nmon(dc)); Y: N x N x 2 x nmon(dy); arena of cap bytes given by the caller */
int pk2_A(int D, int N, int np, const int *op, const int *p1, const int *p2, const i64 *kr, const i64 *ki, const int *out, const int *ehas, const i128 *ecoef, int dc, const i128 *Y, int dy, char *mem, size_t cap, u128 *Aout) {
  Kit *K = kit(D); Arena A = {mem, 0, cap}; int rc = 0; XG *R = al(&A, sizeof(XG) * np), P, acc, t; if (!R) return 2; int nc = 2 * nmon(dc), ny = 2 * nmon(dy);
  for (int i = 0; i < np; i++) { XG *z = R + i; switch (op[i]) {
    case VAR: if (p1[i] < 2 * N + 3 && ehas[p1[i]]) T(data(K, &A, z, ecoef + (size_t)p1[i] * nc, dc, 0)); else zero(z); break;
    case CST: T(cst(K, &A, z, kr[i], ki[i], 64)); break; case CSTD: T(cst(K, &A, z, kr[i], ki[i], 64 - p1[i])); break;
    case ADD: T(addsub(K, &A, z, R + p1[i], R + p2[i], 1)); break; case SUB: T(addsub(K, &A, z, R + p1[i], R + p2[i], -1)); break;
    case MUL: T(mul(K, &A, z, R + p1[i], R + p2[i])); break; case NEG: T(neg(K, &A, z, R + p1[i])); break; case KMUL: T(kmul(K, &A, z, R + p1[i], kr[i], ki[i])); break;
    case POW: P = R[p1[i]]; for (int m = 0; m < p2[i] - 2; m++) { T(mul(K, &A, &t, &P, R + p1[i])); P = t; } T(mul(K, &A, z, &P, R + p1[i])); break; default: rc = 3; goto done; } }
  size_t keep = A.n; for (int a = 0; a < N; a++) { A.n = keep; zero(&acc); for (int j = 0; j < N; j++) { XG y, m, s; T(data(K, &A, &y, Y + (size_t)(a * N + j) * ny, dy, 0)); T(mul(K, &A, &m, &y, R + out[j])); T(addsub(K, &A, &s, &acc, &m, 1)); acc = s; } Aout[a] = magN(K, &acc); }
done: return rc; }
/* rad: outer error of the N centre entries (radN[l] + radN[N + l]) */
int pk2_B(int D, int N, int np, const int *op, const int *p1, const int *p2, const i64 *kr, const i64 *ki, const int *out, const int *ehas, const i128 *ecoef, int dc, const i128 *Y, int dy, const u128 *rad, char *mem, size_t cap, u128 *Bout) {
  Kit *K = kit(D); Arena A = {mem, 0, cap}; int rc = 0; XG *R = al(&A, sizeof(XG) * np), *S = al(&A, sizeof(XG) * np * N); char *h = al(&A, (size_t)np * N); XG P, t, u, v; if (!R || !S || !h) return 2; memset(h, 0, (size_t)np * N); int nc = 2 * nmon(dc), ny = 2 * nmon(dy);
  for (int i = 0; i < np; i++) { XG *z = R + i, *s = S + (size_t)i * N; char *q = h + (size_t)i * N; int a = p1[i], b = p2[i]; XG *sa = S + (size_t)a * N, *sb = S + (size_t)b * N; char *qa = h + (size_t)a * N, *qb = h + (size_t)b * N; switch (op[i]) {
    case VAR: if (a < 2 * N + 3 && ehas[a]) T(data(K, &A, z, ecoef + (size_t)a * nc, dc, a >= N + 3 ? rad[a - N - 3] : 0)); else zero(z); if (a >= N + 3 && a < 2 * N + 3) { T(cst(K, &A, s + a - N - 3, 1, 0, 64)); q[a - N - 3] = 1; } break;
    case CST: T(cst(K, &A, z, kr[i], ki[i], 64)); break; case CSTD: T(cst(K, &A, z, kr[i], ki[i], 64 - p1[i])); break;
    case ADD: case SUB: { int sg = op[i] == ADD ? 1 : -1; T(addsub(K, &A, z, R + a, R + b, sg)); for (int j = 0; j < N; j++) { if (!qa[j] && !qb[j]) continue; q[j] = 1; if (!qb[j]) s[j] = sa[j]; else if (!qa[j]) { if (sg > 0) s[j] = sb[j]; else T(neg(K, &A, s + j, sb + j)); } else T(addsub(K, &A, s + j, sa + j, sb + j, sg)); } break; }
    case MUL: T(mul(K, &A, z, R + a, R + b)); for (int j = 0; j < N; j++) { if (!qa[j] && !qb[j]) continue; q[j] = 1; if (!qa[j]) T(mul(K, &A, s + j, R + a, sb + j)); else if (!qb[j]) T(mul(K, &A, s + j, sa + j, R + b)); else { T(mul(K, &A, &t, R + a, sb + j)); T(mul(K, &A, &u, sa + j, R + b)); T(addsub(K, &A, s + j, &t, &u, 1)); } } break;
    case NEG: T(neg(K, &A, z, R + a)); for (int j = 0; j < N; j++) if (qa[j]) { q[j] = 1; T(neg(K, &A, s + j, sa + j)); } break;
    case KMUL: T(kmul(K, &A, z, R + a, kr[i], ki[i])); for (int j = 0; j < N; j++) if (qa[j]) { q[j] = 1; T(kmul(K, &A, s + j, sa + j, kr[i], ki[i])); } break;
    case POW: P = R[a]; for (int m = 0; m < p2[i] - 2; m++) { T(mul(K, &A, &t, &P, R + a)); P = t; } T(mul(K, &A, z, &P, R + a)); T(kmul(K, &A, &v, &P, p2[i], 0)); for (int j = 0; j < N; j++) if (qa[j]) { q[j] = 1; T(mul(K, &A, s + j, &v, sa + j)); } break;
    default: rc = 3; goto done; } }
  XG *YY = al(&A, sizeof(XG) * N * N); if (!YY) return 2; for (int a = 0; a < N * N; a++) { T(data(K, &A, YY + a, Y + (size_t)a * ny, dy, 0)); norms(K, YY + a); }
  size_t keep = A.n; for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) { A.n = keep; XG acc; T(cst(K, &A, &acc, a == b, 0, 64)); for (int j = 0; j < N; j++) { if (!h[(size_t)out[j] * N + b]) continue; XG m, s; T(mul(K, &A, &m, YY + a * N + j, S + (size_t)out[j] * N + b)); T(addsub(K, &A, &s, &acc, &m, -1)); acc = s; } Bout[a * N + b] = magN(K, &acc); }
done: return rc; }
/* arena memory: untouched pages cost nothing */
void *pk2_mem(size_t n) { return malloc(n); }
/* ---- element interface (v2): one inner value of the PK2 twin = (re, im) coefficient polynomials + errors + bounds in a flat buffer: 2 nm x i128, e[2], bd[2] (u128).  Same integers as cadd / csub / cneg / ckmul / cmulC / mag1. */
static XG wrap(const Kit *K, char *b) { XG x; memset(&x, 0, sizeof x); x.has = 1; x.c = (i128 *)b; u128 *t = (u128 *)(b + 32 * (size_t)K->nm); x.e[0] = t[0]; x.e[1] = t[1]; x.bd[0] = t[2]; x.bd[1] = t[3]; return x; }
static int put(const Kit *K, const XG *z, char *b) { memcpy(b, z->c, 32 * (size_t)K->nm); u128 *t = (u128 *)(b + 32 * (size_t)K->nm); t[0] = z->e[0]; t[1] = z->e[1]; t[2] = z->bd[0]; t[3] = z->bd[1]; return 0; }
static char scr[1 << 20] __attribute__((aligned(64)));
int el_size(int D) { return 32 * nmon(D) + 64; }
int el_add(int D, char *a, char *b, char *r, int sg) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), y = wrap(K, b), z; int e = addsub(K, &A, &z, &x, &y, sg); return e ? e : put(K, &z, r); }
int el_neg(int D, char *a, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), z; int e = neg(K, &A, &z, &x); return e ? e : put(K, &z, r); }
int el_kmul(int D, char *a, i64 kr, i64 ki, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), z; int e = kmul(K, &A, &z, &x, kr, ki); return e ? e : put(K, &z, r); }
int el_mul(int D, char *a, char *b, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), y = wrap(K, b), z; int e = mul(K, &A, &z, &x, &y); return e ? e : put(K, &z, r); }
/* r += a * b (the inner sum of gpcoef): same integers as cadd(acc, cmulC(a, b)) */
int el_fma(int D, char *a, char *b, char *r) { Kit *K = kit(D); Arena A = {scr, 0, sizeof scr}; XG x = wrap(K, a), y = wrap(K, b), z, c = wrap(K, r), s; int e = mul(K, &A, &z, &x, &y); if (e) return e; e = addsub(K, &A, &s, &c, &z, 1); return e ? e : put(K, &s, r); }
/* out[0..1] = n1 of re, im; out[2] = mag1 re + mag1 im */
void el_mag(int D, char *a, u128 *out) { Kit *K = kit(D); XG x = wrap(K, a); norms(K, &x); out[0] = x.n1[0]; out[1] = x.n1[1]; out[2] = x.n1[0] + x.n1[1] + x.e[0] + x.e[1]; }

/* ---- floating point: Newton for the program outputs in the unknowns y (inputs KP .. KP + nu - 1), values and gradients by forward mode; replaces eval_prog + solve_y + rows_jac of pk2_gen_v5 .. v17 */
#include <complex.h>
#include <math.h>
typedef double complex dc;
enum { NUM = 24 };
static int lus(int n, dc *A, dc *b) {  /* solve A x = b, partial pivoting, result in b */
  for (int k = 0; k < n; k++) { int p = k; double m = -1; for (int i = k; i < n; i++) { double q = cabs(A[i * n + k]); if (q > m) { m = q; p = i; } } if (!(m > 0)) return 1;
    if (p != k) { for (int j = 0; j < n; j++) { dc s = A[k * n + j]; A[k * n + j] = A[p * n + j]; A[p * n + j] = s; } dc s = b[k]; b[k] = b[p]; b[p] = s; }
    dc iv = 1 / A[k * n + k]; for (int i = k + 1; i < n; i++) { dc f = A[i * n + k] * iv; if (f == 0) continue; for (int j = k + 1; j < n; j++) A[i * n + j] -= f * A[k * n + j]; b[i] -= f * b[k]; } }
  for (int i = n - 1; i >= 0; i--) { dc s = b[i]; for (int j = i + 1; j < n; j++) s -= A[i * n + j] * b[j]; b[i] = s / A[i * n + i]; } return 0; }
static void ev(int np, const int *op, const int *p1, const int *p2, const dc *cst_, int nu, int KP, const dc *env, const dc *y, dc *v, dc *g, unsigned *m) {
  for (int i = 0; i < np; i++) { int a = p1[i], b = p2[i]; dc *z = g + (size_t)i * nu, *x = g + (size_t)a * nu, *w = g + (size_t)b * nu; switch (op[i]) {
    case VAR: if (a < KP) { v[i] = env[a]; m[i] = 0; } else { v[i] = y[a - KP]; m[i] = 1u << (a - KP); z[a - KP] = 1; } break;
    case CST: case CSTD: v[i] = cst_[i]; m[i] = 0; break;
    case ADD: v[i] = v[a] + v[b]; m[i] = m[a] | m[b]; for (int j = 0; j < nu; j++) if (m[i] >> j & 1) z[j] = (m[a] >> j & 1 ? x[j] : 0) + (m[b] >> j & 1 ? w[j] : 0); break;
    case SUB: v[i] = v[a] - v[b]; m[i] = m[a] | m[b]; for (int j = 0; j < nu; j++) if (m[i] >> j & 1) z[j] = (m[a] >> j & 1 ? x[j] : 0) - (m[b] >> j & 1 ? w[j] : 0); break;
    case MUL: { dc s = v[a], t = v[b]; v[i] = s * t; m[i] = m[a] | m[b]; for (int j = 0; j < nu; j++) if (m[i] >> j & 1) z[j] = (m[a] >> j & 1 ? x[j] * t : 0) + (m[b] >> j & 1 ? s * w[j] : 0); break; }
    case NEG: v[i] = -v[a]; m[i] = m[a]; for (int j = 0; j < nu; j++) if (m[i] >> j & 1) z[j] = -x[j]; break;
    case KMUL: v[i] = cst_[i] * v[a]; m[i] = m[a]; for (int j = 0; j < nu; j++) if (m[i] >> j & 1) z[j] = cst_[i] * x[j]; break;
    case POW: { dc s = v[a], r = 1; for (int k = 0; k < b - 1; k++) r *= s; v[i] = r * s; m[i] = m[a]; for (int j = 0; j < nu; j++) if (m[i] >> j & 1) z[j] = b * r * x[j]; break; } } } }
/* Newton: at most maxit steps, stops when max |F_i| rsk_i < tol; then F, J (nu x nu, row major), value and gradient of register regE (if regE >= 0) at the final y.  Returns the number of steps, -1 singular, -2 not finite */
int pf_solve(int np, const int *op, const int *p1, const int *p2, const dc *cst_, const int *out, int regE, int nu, int KP, const dc *env, dc *y, const double *rsk, double tol, int maxit, dc *Fo, dc *Jo, dc *vE, dc *gE) {
  static __thread dc *v = 0, *g = 0; static __thread unsigned *m = 0; static __thread int cap = 0; if (nu > NUM) return -3;
  if (np > cap) { free(v); free(g); free(m); v = malloc(sizeof(dc) * np); g = malloc(sizeof(dc) * np * NUM); m = malloc(sizeof(unsigned) * np); cap = np; }
  int it = 0; for (;; it++) { ev(np, op, p1, p2, cst_, nu, KP, env, y, v, g, m); double mx = 0; for (int i = 0; i < nu; i++) { double q = cabs(v[out[i]]) * rsk[i]; if (!(q <= mx)) mx = q; } if (!isfinite(mx)) return -2; if (mx < tol || it >= maxit) break;
    dc A[NUM * NUM], b[NUM]; for (int i = 0; i < nu; i++) { b[i] = v[out[i]]; for (int j = 0; j < nu; j++) A[i * nu + j] = m[out[i]] >> j & 1 ? g[(size_t)out[i] * nu + j] : 0; } if (lus(nu, A, b)) return -1; for (int i = 0; i < nu; i++) y[i] -= b[i]; }
  for (int i = 0; i < nu; i++) { Fo[i] = v[out[i]]; for (int j = 0; j < nu; j++) Jo[i * nu + j] = m[out[i]] >> j & 1 ? g[(size_t)out[i] * nu + j] : 0; }
  if (regE >= 0) { *vE = v[regE]; for (int j = 0; j < nu; j++) gE[j] = m[regE] >> j & 1 ? g[(size_t)regE * nu + j] : 0; } return it; }
