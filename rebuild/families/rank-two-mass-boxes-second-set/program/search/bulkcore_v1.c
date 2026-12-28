/* The square root of a complex number is formed in the order of steps of the function cmath.sqrt of CPython (Modules/cmathmodule.c), written again here for single numbers:
   Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release. */
/* The sum with a running correction is the method of A. Neumaier (1974) in the order of steps of the function sum() of CPython:
   Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef int64_t i64; typedef uint64_t u64; typedef _BitInt(256) big; typedef unsigned _BitInt(256) ubig;
#define KB 4096
#define GX ((u128)1 << 92)
#define SAT ((u128)1 << 100)
typedef struct { i64 d[12]; u64 m, S; u128 r, g; int k; } reg;
enum { O_MUL = 0, O_ADD, O_SUB, O_NEG, O_INV, O_POW, O_CONJ, O_RE, O_CSQRT, O_SIDE, O_CST };
enum { P_LR0 = 0, P_LE = 8, P_S01 = 9, P_R2 = 15, P_R3, P_ER, P_KR, P_KI, NPAR };
typedef struct { int c, a, b, e; } op;
typedef struct { int nin, n, nt, nq, ncon; op *o; int (*t)[2]; int q[4]; big *con; int nqc; int *qc; } prog;
#define NSLOT 1024
static prog PR[NSLOT];
static inline int bl(u128 x) { u64 h = (u64)(x >> 64), l = (u64)x; return h ? 128 - __builtin_clzll(h) : l ? 64 - __builtin_clzll(l) : 0; }
static inline int blb(ubig x) { u64 w[4]; memcpy(w, &x, 32); for (int i = 3; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]); return 0; }
static inline int seln(int n) { return n <= 46 ? 0 : (n - 43) / 4 * 4; }
static inline void poison(reg *z) { memset(z, 0, sizeof *z); z->g = GX; }
static inline u64 udiv(u128 a, u64 b) { u64 h = (u64)(a >> 64), l = (u64)a, q, r; if (h >= b) return (u64)(a / b); __asm__("divq %4" : "=a"(q), "=d"(r) : "0"(l), "1"(h), "r"(b) : "cc"); return q; }
static inline u64 octS(const i64 *d) {
  i64 any = 0, s1 = 0, s2 = 0; for (int j = 0; j < 5; j++) { i64 a = d[j], b = d[j + 6]; any |= a | b; a ^= a >> 63; b ^= b >> 63; s1 += a + b; i64 u = a - b; u ^= u >> 63; s2 += u; }
  return any ? ((u64)(182 * s1 + 75 * s2) >> 8) + 12 : 0; }
static inline u64 aSd(const i64 *d) {
  i64 any = 0, s1 = 0, s2 = 0; for (int j = 3; j < 5; j++) { i64 a = d[j], b = d[j + 6]; any |= a | b; a ^= a >> 63; b ^= b >> 63; s1 += a + b; i64 u = a - b; u ^= u >> 63; s2 += u; }
  return any ? ((u64)(182 * s1 + 75 * s2) >> 8) + 12 : 0; }
static inline u64 amgm(i64 cr, i64 ci) { u64 x = cr < 0 ? -cr : cr, y = ci < 0 ? -ci : ci, e = ((182 * (x + y) + 75 * (x > y ? x - y : y - x)) >> 8) + 1; return ((e + udiv((u128)x * x + (u128)y * y, e)) >> 1) + 1; }
static inline i64 rs(i128 v, int s, i128 h) { return (i64)((v + h) >> s); }
static void mul(reg *z, const reg *x, const reg *y) {
  if (bl(x->g) + bl(y->g) > 94) { poison(z); return; }
  u128 p = x->g * y->g; if (p >> 92) { poison(z); return; }
  int k = x->k + y->k; if (k < KB) { poison(z); return; }
  int s = seln(bl(p)); i128 h = s ? (i128)1 << (s - 1) : 0; reg t; const i64 a = x->d[5], b = x->d[11], c = y->d[5], e = y->d[11];
  for (int j = 0; j < 5; j++) {
    i128 re = (i128)a * y->d[j] - (i128)b * y->d[j + 6] + (i128)c * x->d[j] - (i128)e * x->d[j + 6], im = (i128)a * y->d[j + 6] + (i128)b * y->d[j] + (i128)c * x->d[j + 6] + (i128)e * x->d[j];
    t.d[j] = rs(re, s, h); t.d[j + 6] = rs(im, s, h); }
  t.d[5] = rs((i128)a * c - (i128)b * e, s, h); t.d[11] = rs((i128)a * e + (i128)b * c, s, h);
  t.k = k - KB + s; t.m = (u64)(((u128)x->m * y->m) >> s) + 2; t.S = octS(t.d); t.r = (((u128)x->m * y->r + (u128)y->m * x->r + (x->S + x->r) * (y->S + y->r)) >> s) + (s ? 6 : 0); t.g = (u128)t.m + t.S + t.r + 1; *z = t; }
static inline void far_(reg *z, const reg *x, u128 a) { *z = *x; z->r += a + 1; z->g += a + 1; if (z->g > SAT) z->g = SAT; if (z->r > SAT) z->r = SAT; }
static void add_(reg *z, const reg *x, const reg *y, int sg) {
  int s1 = x->k > y->k ? x->k - y->k : 0, s2 = y->k > x->k ? y->k - x->k : 0; reg n;
  if (sg < 0 && s2 > 40) { n = *y; for (int j = 0; j < 12; j++) n.d[j] = -n.d[j]; }
  if (s1 > 40) { if (y->g >= GX) poison(z); else far_(z, x, s1 > 127 ? 0 : y->g >> s1); return; }
  if (s2 > 40) { if (x->g >= GX) poison(z); else far_(z, sg < 0 ? &n : y, s2 > 127 ? 0 : x->g >> s2); return; }
  if (bl(x->g) + s1 > 93 || bl(y->g) + s2 > 93) { poison(z); return; }
  u128 p = (x->g << s1) + (y->g << s2); if (p >> 92) { poison(z); return; }
  int s = seln(bl(p)); i128 h = s ? (i128)1 << (s - 1) : 0; reg t;
  if (sg > 0) for (int j = 0; j < 12; j++) t.d[j] = rs(((i128)x->d[j] << s1) + ((i128)y->d[j] << s2), s, h);
  else for (int j = 0; j < 12; j++) t.d[j] = rs(((i128)x->d[j] << s1) - ((i128)y->d[j] << s2), s, h);
  t.k = x->k - s1 + s; t.m = amgm(t.d[5], t.d[11]); t.S = octS(t.d); t.r = (((x->r << s1) + (y->r << s2)) >> s) + (s ? 6 : 0); t.g = (u128)t.m + t.S + t.r + 1; *z = t; }
static inline void neg_(reg *z, const reg *x) { reg t = *x; for (int j = 0; j < 12; j++) t.d[j] = -t.d[j]; *z = t; }
static inline i64 bigrs(big v, int s) { return (i64)((v + (s ? (big)1 << (s - 1) : (big)0)) >> s); }
static void cst_(reg *z, big a, big b, long e) {
  ubig g = (ubig)(a < 0 ? -a : a) + (ubig)(b < 0 ? -b : b) + 1; int n = blb(g), t = 0;
  if (n + 46 <= 92) { t = 44 - seln(n + 46); if (t < 0) t = 0; }
  if (n + t > 92 || t + 1 > (e + KB > 0 ? e + KB : 0)) { poison(z); return; }
  int s = seln(n + t); memset(z, 0, sizeof *z); z->d[5] = bigrs(a << t, s); z->d[11] = bigrs(b << t, s); z->k = (int)(e + KB - t + s); z->m = amgm(z->d[5], z->d[11]); z->S = 0; z->r = s ? 6 : 0; z->g = (u128)z->m + z->r + 1; }
static reg ONE, TWO;
static void conj_(reg *z, const reg *x) {
  if (x->g >= GX) { poison(z); return; }
  reg t = *x; u64 a = aSd(x->d); t.d[3] = t.d[4] = t.d[9] = t.d[10] = 0; for (int j = 6; j < 12; j++) t.d[j] = -t.d[j];
  t.S = octS(t.d); t.r = x->r + a; t.g = (u128)t.m + t.S + t.r + 1; *z = t; }
static void re_(reg *z, const reg *x) {
  if (x->g >= GX) { poison(z); return; }
  reg t = *x; u64 a = aSd(x->d); t.d[3] = t.d[4] = 0; for (int j = 6; j < 12; j++) t.d[j] = 0;
  t.S = octS(t.d); t.r = x->r + a; t.g = (u128)t.m + t.S + t.r + 1; *z = t; }
static void side_(reg *z, const reg *x) {
  if (x->g >= GX || x->d[5] < 0) { poison(z); return; }
  reg t; memset(&t, 0, sizeof t); t.d[5] = x->d[5]; t.k = x->k; t.m = x->m; t.S = 0; t.r = x->S + x->r + (u64)(x->d[11] < 0 ? -x->d[11] : x->d[11]); t.g = (u128)t.m + t.r + 1; *z = t; }
static inline u128 shl_sat(u128 v, long sh) { if (!v) return 0; if (sh >= 0) return bl(v) + sh > 100 ? SAT : v << sh; return -sh > 127 ? 0 : v >> -sh; }
static inline u128 rho60(const reg *e) { return e->g >= GX ? (u128)1 << 60 : shl_sat(e->g, (long)e->k + 60 - KB) + 1; }
static u128 fldiv(u64 a, int e, u128 N) {
  if (!a) return 0; int b = bl(a), e1 = e < 127 - b ? e : 127 - b; u128 v = (u128)a << e1, q = v / N, r = v % N; e -= e1;
  while (e > 0) { int st = 126 - bl(N); if (st > e) st = e; if (st < 1) st = 1; if (bl(q) + st > 100) return SAT; r <<= st; q = (q << st) + r / N; r %= N; e -= st; }
  return q; }
static void qinv(reg *z, const reg *x) {
  i64 cr = x->d[5], ci = x->d[11]; u64 ar = cr < 0 ? -cr : cr, ai = ci < 0 ? -ci : ci; u128 N = (u128)ar * ar + (u128)ai * ai; int n = bl(x->m) + 46; if (!x->m) n = 0;
  if (n > 92) { poison(z); return; }
  int e = seln(n) + 42; u128 qr = N ? fldiv(ar, e, N) : 0, qi = N ? fldiv(ai, e, N) : 0; if (qr + qi > (u128)1 << 90) { poison(z); return; }
  if ((qr | qi) >> 62) { poison(z); return; }
  memset(z, 0, sizeof *z); z->d[5] = cr >= 0 ? (i64)qr : -(i64)qr; z->d[11] = ci >= 0 ? -(i64)qi : (i64)qi; int k = 2 * KB - x->k; if (k < 0) k = 0; k -= e; if (k < 0) k = 0; z->k = k; z->m = amgm(z->d[5], z->d[11]); z->g = (u128)z->m + 1; }
static void inv_(reg *z, const reg *x) {
  reg Q, P, E, A; qinv(&Q, x); mul(&P, &Q, x); add_(&E, &P, &ONE, -1); u128 rh = rho60(&E); add_(&E, &TWO, &P, -1); mul(&A, &Q, &E); if (rh > (u128)1 << 59) { poison(z); return; }
  u128 v = (u128)Q.m * (rh * rh / (((u128)1 << 60) - rh) + 1), ex = shl_sat(v, (long)Q.k - A.k - 60) + 1; A.r += ex; A.g += ex; if (A.r > SAT) A.r = SAT; if (A.g > SAT) A.g = SAT; *z = A; }
static void csqrt_(reg *z, const reg *x) {
  reg E, A; add_(&E, x, &ONE, -1); u128 rh = rho60(&E); add_(&A, x, &ONE, 1); if (rh > (u128)1 << 59 || A.k < 1) { poison(z); return; }
  u128 w = ((u128)1 << 61) - rh; ubig den = ((ubig)w * w) * 2; u128 th = (u128)(((ubig)(rh * rh) << 60) / den) + 1, ex = shl_sat(th, (long)KB - A.k - 59) + 1; A.k -= 1; A.r += ex; A.g += ex; if (A.r > SAT) A.r = SAT; if (A.g > SAT) A.g = SAT; *z = A; }
static inline int test_(const reg *x, int k) {
  if (x->g >= GX) return 0; u128 h = x->S + x->r; i64 cr = x->d[5], ci = x->d[11];
  if (k == 0) return cr > 0 && h + 1 <= (u128)cr;
  if (k == 1) return cr < 0 && h + 1 <= (u128)(-cr);
  if (h >> 60) return 0; return h * h + 1 <= (u128)((i128)cr * cr + (i128)ci * ci); }
static inline void exec(const prog *P, const op *o, reg *R, const big *par, int i) {
  reg *z = R + P->nin + i; const reg *a = R + o->a;
  switch (o->c) {
    case O_MUL: mul(z, a, R + o->b); break;
    case O_ADD: add_(z, a, R + o->b, 1); break;
    case O_SUB: add_(z, a, R + o->b, -1); break;
    case O_NEG: neg_(z, a); break;
    case O_INV: inv_(z, a); break;
    case O_POW: { if (o->b == 0) { *z = ONE; break; } reg t = *a, u = *a; for (int n = 1; n < o->b; n++) mul(&t, &t, &u); *z = t; break; }
    case O_CONJ: conj_(z, a); break;
    case O_RE: re_(z, a); break;
    case O_CSQRT: csqrt_(z, a); break;
    case O_SIDE: side_(z, a); break;
    case O_CST: { big A = o->a < NPAR ? par[o->a] : P->con[o->a - NPAR], B = o->b < NPAR ? par[o->b] : P->con[o->b - NPAR], E = o->e < NPAR ? par[o->e] : P->con[o->e - NPAR]; cst_(z, A, B, (long)E); break; } } }
static void run_(const prog *P, reg *R, const big *par) { for (int i = 0; i < P->n; i++) exec(P, P->o + i, R, par, i); }
int bl_load(int slot, int nin, int n, const int *ops, int nt, const int *tests, int nq, const int *q, int ncon, const i64 *con) {
  if (slot < 0 || slot >= NSLOT) return 1; prog *P = PR + slot; cst_(&ONE, 1, 0, 0); cst_(&TWO, 2, 0, 0);
  P->nin = nin; P->n = n; P->nt = nt; P->nq = nq; P->ncon = ncon; P->o = malloc(sizeof(op) * (n + 1)); memcpy(P->o, ops, sizeof(op) * n); P->t = malloc(sizeof(int) * 2 * (nt + 1)); memcpy(P->t, tests, sizeof(int) * 2 * nt);
  for (int i = 0; i < nq; i++) P->q[i] = q[i]; P->con = malloc(sizeof(big) * (ncon + 1)); for (int i = 0; i < ncon; i++) P->con[i] = con[i];
  char *need = calloc(nin + n + 1, 1); for (int i = 0; i < nq; i++) need[q[i]] = 1; P->nqc = 0; P->qc = malloc(sizeof(int) * (n + 1));
  for (int i = n - 1; i >= 0; i--) if (need[nin + i]) { op *o = P->o + i; if (o->c != O_CST) { need[o->a] = 1; if (o->c <= O_SUB) need[o->b] = 1; } }
  for (int i = 0; i < n; i++) if (need[nin + i]) P->qc[P->nqc++] = i; free(need); return 0; }

typedef struct { double re, im; } cd;
static inline cd C(double a, double b) { return (cd){a, b}; }
static inline cd cadd(cd a, cd b) { return C(a.re + b.re, a.im + b.im); }
static inline cd csub(cd a, cd b) { return C(a.re - b.re, a.im - b.im); }
static inline cd cmul(cd a, cd b) { return C(a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re); }
static inline cd cscale(cd a, double x) { return C(a.re * x, a.im * x); }
static inline double cabs_(cd a) { return hypot(a.re, a.im); }
static inline int cz(cd a) { return a.re == 0 && a.im == 0; }
static cd cdivc(cd a, cd b) {
  double ar = fabs(b.re), ai = fabs(b.im); if (ar >= ai) { double q = b.im / b.re, d = b.re + b.im * q; return C((a.re + a.im * q) / d, (a.im - a.re * q) / d); }
  double q = b.re / b.im, d = b.re * q + b.im; return C((a.re * q + a.im) / d, (a.im * q - a.re) / d); }
static cd rdivc(double a, cd b) {
  double ar = fabs(b.re), ai = fabs(b.im); if (ar >= ai) { double q = b.im / b.re, d = b.re + b.im * q; return C(a / d, (-a * q) / d); }
  double q = b.re / b.im, d = b.re * q + b.im; return C((a * q) / d, (-a) / d); }
static cd csqrtd(cd z) {
  if (cz(z)) return C(0, z.im); double ax = fabs(z.re), ay = fabs(z.im), s; if (ax < 2.2250738585072014e-308 && ay < 2.2250738585072014e-308) { ax = ldexp(ax, 54); s = ldexp(sqrt(ax + hypot(ax, ldexp(ay, 54))), -27); } else { ax /= 8.0; s = 2.0 * sqrt(ax + hypot(ax, ay / 8.0)); }
  double d = ay / (2.0 * s); return z.re >= 0 ? C(s, copysign(d, z.im)) : C(d, copysign(s, z.im)); }
static cd cpow_(cd x, int n) { cd r = C(1, 0), p = x; int first = 1; for (int m = 1; m <= n; m <<= 1) { if (n & m) { r = first ? p : cmul(r, p); first = 0; } p = cmul(p, p); } return r; }
typedef struct { double hi, lo; } cs_;
static inline void csa(cs_ *t, double x) { double s = t->hi + x; if (fabs(t->hi) >= fabs(x)) t->lo += (t->hi - s) + x; else t->lo += (x - s) + t->hi; t->hi = s; }
static inline double csv(cs_ t) { return t.lo != 0 && isfinite(t.lo) ? t.hi + t.lo : t.hi; }
static inline double p2(int e) { return ldexp(1.0, e); }
typedef struct { cd c, L[5]; double r; } dg;
static dg digs(const reg *x) { dg o; double q = p2(x->k - KB); o.c = C((double)x->d[5] * q, (double)x->d[11] * q); for (int j = 0; j < 5; j++) o.L[j] = C((double)x->d[j] * q, (double)x->d[j + 6] * q); o.r = (double)x->r * q; return o; }
static int hint(double v, big *o) { v = rint(v); if (!isfinite(v) || fabs(v) > 1e70) return 0; *o = (big)v; return 1; }

typedef struct { int E, n, p, q; const int (*m)[3]; const i64 (*x)[2]; i64 rad; } poly;
typedef struct { int cl, inv, cE; i64 cmu[3], hmu[3]; poly D, T; int full, adap, com, ref; int outs[11]; int gdet, gQ2, gQ3, gTD, gT2, gT3; int s[6]; } prob;
static __thread reg *RF, *RA, *RC, *RR;
static void ensure(void) { if (!RF) { RF = aligned_alloc(64, sizeof(reg) * 2200 / 64 * 64 + 64); RA = aligned_alloc(64, sizeof(reg) * 320 / 64 * 64 + 64); RC = aligned_alloc(64, sizeof(reg) * 320 / 64 * 64 + 64); RR = aligned_alloc(64, sizeof(reg) * 320 / 64 * 64 + 64); } }
static const int BIN[4][4] = {{1, 0, 0, 0}, {1, 1, 0, 0}, {1, 2, 1, 0}, {1, 3, 3, 1}};
static inline big babs(big x) { return x < 0 ? -x : x; }
static int block_(const prob *P, const int *ks, const i64 *ix, int *Eo, big *T) {
  int K = ks[0] + ks[1] + ks[2], Eb = P->cE; if (P->D.E < Eb) Eb = P->D.E; if (P->T.E < Eb) Eb = P->T.E; if (-P->D.q < Eb) Eb = -P->D.q; if (-P->T.q < Eb) Eb = -P->T.q; Eb -= 3 * K; *Eo = Eb; T[0] = Eb; big f[3][4][4];
  for (int j = 0; j < 3; j++) {
    int k = ks[j], s = P->cE - k - Eb; i64 c = 2 * ix[j] + 1 - ((i64)1 << k); T[1 + j] = (((big)P->cmu[j] << k) + (big)P->hmu[j] * c) << s; T[4 + j] = (big)P->hmu[j] << s;
    big pc[4] = {1, c, (big)c * c, (big)c * c * c}; for (int m = 0; m < 4; m++) for (int a = 0; a <= m; a++) f[j][m][a] = (BIN[m][a] * pc[m - a]) << (k * (3 - m)); }
  for (int w = 0; w < 2; w++) {
    const poly *Q = w ? &P->T : &P->D; big A[4][4][4][2]; memset(A, 0, sizeof A); int sh = Q->E - 3 * K - Eb;
    for (int t = 0; t < Q->n; t++) { const int *m = Q->m[t]; for (int a = 0; a <= m[0]; a++) for (int b = 0; b <= m[1]; b++) { big u = f[0][m[0]][a] * f[1][m[1]][b]; for (int c = 0; c <= m[2]; c++) { big v = u * f[2][m[2]][c]; A[a][b][c][0] += v * Q->x[t][0]; A[a][b][c][1] += v * Q->x[t][1]; } } }
    big r = (big)Q->rad << (-Q->q - Eb), h = 0; for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) if (a + b + c >= 2) h += babs(A[a][b][c][0]) + babs(A[a][b][c][1]);
    big *O = T + 7 + 9 * w; O[0] = A[0][0][0][0] << sh; O[1] = A[0][0][0][1] << sh; O[2] = A[1][0][0][0] << sh; O[3] = A[0][1][0][0] << sh; O[4] = A[0][0][1][0] << sh; O[5] = A[1][0][0][1] << sh; O[6] = A[0][1][0][1] << sh; O[7] = A[0][0][1][1] << sh; O[8] = r + (h << sh); }
  return Eb; }
static inline i64 rn(big a, int s) { return a >= 0 ? (i64)(a >> s) : -(i64)((-a) >> s); }
static void inreg(reg *z, int E, big c0, big c1, const big l[5][2]) {
  big g = babs(c0) + babs(c1) + 1; for (int j = 0; j < 5; j++) g += babs(l[j][0]) + babs(l[j][1]); int s = blb((ubig)g) - 45; if (s < 0) s = 0;
  for (int j = 0; j < 5; j++) { z->d[j] = rn(l[j][0], s); z->d[j + 6] = rn(l[j][1], s); } z->d[5] = rn(c0, s); z->d[11] = rn(c1, s); z->k = E + KB + s > 0 ? E + KB + s : 0; z->m = amgm(z->d[5], z->d[11]); z->S = octS(z->d); z->r = s ? 9 : 0; z->g = (u128)z->m + z->S + z->r + 1; }
static inline big rt2(big a) { return a * 141422 / 100000 + 1; }
static void forms(reg *R, const big *T) {
  int E = (int)T[0]; big l[5][2];
  for (int j = 0; j < 3; j++) { memset(l, 0, sizeof l); l[j][0] = T[4 + j]; inreg(R + j, E, T[1 + j], 0, l); }
  for (int w = 0; w < 2; w++) { const big *t = T + 7 + 9 * w; memset(l, 0, sizeof l); for (int j = 0; j < 3; j++) { l[j][0] = t[2 + j]; l[j][1] = t[5 + j]; } l[3 + w][0] = rt2(t[8]); inreg(R + 3 + w, E, t[0], t[1], l); } }
static void forms7(reg *R, const big *T, const big *T1) { forms(R, T); int E = (int)T1[0]; for (int w = 0; w < 2; w++) { const big *t = T1 + 7 + 9 * w; big l[5][2]; memset(l, 0, sizeof l); for (int j = 0; j < 3; j++) { l[j][0] = t[2 + j]; l[j][1] = t[5 + j]; } inreg(R + 5 + w, E, t[0], t[1], l); } }

static int eqs(const double *m, const int *s, cd w, cd y, cd *o) {
  cd w2 = cpow_(w, 2), u = C(1 - w.re, -w.im), u2 = cpow_(u, 2), y2 = cpow_(y, 2), v = C(1 - y.re, -y.im), v2 = cpow_(v, 2), dd = csub(w, y), d2 = cpow_(dd, 2); if (cz(w2) || cz(u2) || cz(y2) || cz(v2) || cz(d2)) return 0;
  cd a2 = rdivc(1, w2), b2 = rdivc(1, u2), a3 = rdivc(1, y2), b3 = rdivc(1, v2), d = rdivc(1, d2); double m0 = m[0], m1 = m[1], m2 = m[2];
  cd t = cscale(a2, m2 * s[1]), r0 = cadd(C(m1 * s[0] + t.re, t.im), cscale(a3, s[2])); t = cscale(b2, m2 * s[3]); cd r1 = cadd(C(-m0 * s[0] + t.re, t.im), cscale(b3, s[4]));
  cd r2 = cadd(csub(cscale(a2, -m0 * s[1]), cscale(b2, m1 * s[3])), cscale(d, s[5])), r3 = csub(csub(cscale(a3, -m0 * s[2]), cscale(b3, m1 * s[4])), cscale(d, m2 * s[5])), al = csub(r1, r0);
  t = cscale(w, m2); double M = m0 + m1 + m2 + 1; cd zb = cadd(C(m1 + t.re, t.im), y); zb = C(zb.re / M, zb.im / M); o[0] = csub(r2, cmul(al, csub(w, zb))); o[1] = csub(r3, cmul(al, csub(y, zb))); return 1; }
static int newton(const double *m, const int *s, cd z2, cd z3, cd *o) {
  for (int it = 0; it < 40; it++) {
    cd f[2], a[2], b[2], a_[2], b_[2], J[2][2]; if (!eqs(m, s, z2, z3, f)) return 0; double h2 = 1e-7 * cabs_(z2), h3 = 1e-7 * cabs_(z3);
    if (!eqs(m, s, C(z2.re + h2, z2.im), z3, a) || !eqs(m, s, z2, C(z3.re + h3, z3.im), b) || !eqs(m, s, C(z2.re - h2, z2.im), z3, a_) || !eqs(m, s, z2, C(z3.re - h3, z3.im), b_)) return 0;
    if (2 * h2 == 0 || 2 * h3 == 0) return 0; for (int i = 0; i < 2; i++) { cd x = csub(a[i], a_[i]), y = csub(b[i], b_[i]); J[i][0] = C(x.re / (2 * h2), x.im / (2 * h2)); J[i][1] = C(y.re / (2 * h3), y.im / (2 * h3)); }
    cd det = csub(cmul(J[0][0], J[1][1]), cmul(J[0][1], J[1][0])); if (cz(det)) return 0; cd d2 = cdivc(csub(cmul(f[0], J[1][1]), cmul(f[1], J[0][1])), det), d3 = cdivc(csub(cmul(J[0][0], f[1]), cmul(J[1][0], f[0])), det);
    z2 = csub(z2, d2); z3 = csub(z3, d3); if (!isfinite(z2.re) || !isfinite(z2.im) || !isfinite(z3.re) || !isfinite(z3.im)) return 0; if (cabs_(d2) < 1e-14 * cabs_(z2) && cabs_(d3) < 1e-14 * cabs_(z3)) break; }
  o[0] = z2; o[1] = z3; return 1; }
static int check7(const prob *P, const big *T, const big *T1, int m2, int m3, const big *kap) {
  const prog *G = PR + P->ref; big par[NPAR]; memset(par, 0, sizeof par); for (int i = 0; i < 6; i++) par[P_S01 + i] = P->s[i]; par[P_R2] = T1[15]; par[P_R3] = T1[24]; par[P_ER] = T1[0]; par[P_KR] = kap[0]; par[P_KI] = kap[1];
  forms7(RR, T, T1); run_(G, RR, par); for (int i = 0; i < G->nt; i++) if (!test_(RR + G->t[i][0], G->t[i][1])) return 0;
  if ((m2 || m3) && !test_(RR + P->gTD, 0)) return 0; if (m2 && !test_(RR + P->gT2, 0)) return 0; if (m3 && !test_(RR + P->gT3, 0)) return 0; return 1; }
static double upd(const reg *z) { dg t = digs(z); cs_ s = {0, 0}; for (int j = 0; j < 5; j++) csa(&s, cabs_(t.L[j])); return cabs_(t.c) + csv(s) + t.r; }
static int radii(const prob *P, const big *T, const big *T1, double q, big *kap, big *r) {
  big k0[2] = {(big)1 << 40, 0}; if (!check7(P, T, T1, 0, 0, k0)) return 0; if (RR[P->gQ2].g >= GX || RR[P->gQ3].g >= GX || RR[P->gdet].g >= GX) return 0;
  dg t = digs(RR + P->gdet); cs_ s = {0, 0}; for (int j = 0; j < 5; j++) csa(&s, cabs_(t.L[j])); double ad = cabs_(t.c), lo = ad - csv(s) - t.r; if (!(lo >= 0.02 * ad) || ad == 0) return 0;
  cd kz = C(t.c.re / ad / lo * 1.001, -t.c.im / ad / lo * 1.001); if (!hint(kz.re * 0x1p40, kap) || !hint(kz.im * 0x1p40, kap + 1)) return 0; double ak = cabs_(kz);
  double x = trunc(upd(RR + P->gQ2) * ak * q * 1.01), y = trunc(upd(RR + P->gQ3) * ak * q * 1.01); if (!(x < 1e70) || !(y < 1e70)) return 0; r[0] = (big)x + 4; r[1] = (big)y + 4; return 1; }
static inline big fl21(big x) { big n = x * 21, q = n / 20; if (n < 0 && q * 20 != n) q -= 1; return q; }
static int small_(const prob *P, const big *T, big *T1, big *kap) {
  double sc = p2((int)T[0]), c[3], h[3]; for (int i = 0; i < 3; i++) { c[i] = (double)T[1 + i] * sc; h[i] = (double)T[4 + i] * sc; } cd w0 = C((double)T[7] * sc, (double)T[8] * sc), v0 = C((double)T[16] * sc, (double)T[17] * sc), o[2], sl[3][4]; if (cz(v0)) return 0;
  if (!newton(c, P->s, w0, P->inv ? rdivc(1, v0) : v0, o)) return 0; cd w1 = o[0], y1 = o[1]; if (P->inv && cz(y1)) return 0; cd v1 = P->inv ? rdivc(1, y1) : y1;
  if (cabs_(csub(w1, w0)) > (double)(3 * T[15]) * sc || cabs_(csub(v1, v0)) > (double)(3 * T[24]) * sc) return 0;
  for (int i = 0; i < 3; i++) { double p[3] = {c[0], c[1], c[2]}; cd a[2], b[2]; p[i] = c[i] + h[i]; if (!newton(p, P->s, w1, y1, a)) return 0; p[i] = c[i] - h[i]; if (!newton(p, P->s, w1, y1, b)) return 0;
    if (P->inv) { if (cz(a[1]) || cz(b[1])) return 0; a[1] = rdivc(1, a[1]); b[1] = rdivc(1, b[1]); }
    for (int j = 0; j < 2; j++) { cd x = csub(a[j], b[j]), y = cadd(a[j], b[j]); sl[i][j] = C(x.re / 2, x.im / 2); sl[i][2 + j] = csub(C(y.re / 2, y.im / 2), j ? v1 : w1); } }
  cd ce[2]; for (int j = 0; j < 2; j++) { cs_ x = {0, 0}, y = {0, 0}; for (int i = 0; i < 3; i++) { csa(&x, sl[i][2 + j].re); csa(&y, sl[i][2 + j].im); } cd b = j ? v1 : w1; ce[j] = C(b.re + csv(x) / 2, b.im + csv(y) / 2); }
  int E0 = (int)T[0], E2 = E0 < -58 ? E0 : -58, ks = E0 - E2; double q = p2(-E2); big OLD[25]; OLD[0] = E2; for (int i = 1; i < 25; i++) OLD[i] = T[i] << ks;
  T1[0] = E2; for (int i = 1; i < 7; i++) T1[i] = OLD[i]; for (int j = 0; j < 2; j++) { big *t = T1 + 7 + 9 * j; if (!hint(ce[j].re * q, t) || !hint(ce[j].im * q, t + 1)) return 0; for (int i = 0; i < 3; i++) if (!hint(sl[i][j].re * q, t + 2 + i) || !hint(sl[i][j].im * q, t + 5 + i)) return 0; t[8] = OLD[15 + 9 * j]; }
  big r[2]; if (!radii(P, T, T1, q, kap, r)) return 0; int m2 = r[0] < OLD[15], m3 = r[1] < OLD[24];
  if (!m2) { for (int i = 7; i < 16; i++) T1[i] = OLD[i]; if (!radii(P, T, T1, q, kap, r)) return 0; m3 = r[1] < OLD[24]; }
  if (m2) T1[15] = r[0]; if (m3) T1[24] = r[1]; else for (int i = 16; i < 25; i++) T1[i] = OLD[i]; if (!m2 && !m3) return 0;
  for (int it = 0; it < 8; it++) { if (check7(P, T, T1, m2, m3, kap)) return 1; if (!test_(RR + P->gTD, 0)) { kap[0] = fl21(kap[0]); kap[1] = fl21(kap[1]); } if (m2 && !test_(RR + P->gT2, 0)) T1[15] = T1[15] * 6 / 5 + 1; if (m3 && !test_(RR + P->gT3, 0)) T1[24] = T1[24] * 6 / 5 + 1; }
  return 0; }

static int com_(const prob *P, const big *T, big *lam, int *kk) {
  const prog *A = PR + P->adap; big par[NPAR]; memset(par, 0, sizeof par); forms(RA, T); run_(A, RA, par); reg I[11]; for (int i = 0; i < 11; i++) I[i] = RA[P->outs[i]]; for (int i = 1; i < 8; i++) if (I[i].g >= GX) return 0;
  cd c[11]; for (int i = 0; i < 11; i++) c[i] = digs(I + i).c; double m[4] = {cmul(c[1], c[7]).re, c[7].re, c[2].re, 1.0}; cd Q[4] = {c[5], c[6], cadd(c[3], c[5]), cadd(c[4], c[5])}; int od[4] = {0, 1, 2, 3};
  for (int i = 1; i < 4; i++) for (int j = i; j > 0 && cabs_(Q[od[j]]) < cabs_(Q[od[j - 1]]); j--) { int t = od[j]; od[j] = od[j - 1]; od[j - 1] = t; }
  for (int z = 0; z < 4; z++) {
    int k = od[z], o[3], n = 0, bad = 0; for (int j = 0; j < 4; j++) if (j != k) { o[n++] = j; if (cabs_(Q[j]) == 0) bad = 1; } if (bad) continue;
    cd w[3]; for (int i = 0; i < 3; i++) w[i] = rdivc(m[o[i]], csqrtd(Q[o[i]])); double bg = 0; for (int a = 1; a >= -1; a -= 2) for (int b = 1; b >= -1; b -= 2) { double x = cabs_(cadd(cadd(w[0], cscale(w[1], a)), cscale(w[2], b))); if (x > bg) bg = x; }
    if (34 * pow(cabs_(Q[k]), 2) * pow(bg, 4) >= pow(m[k], 4)) continue;
    par[P_LE] = -40; int ok = 1; for (int i = 0; i < 3; i++) { cd l = rdivc(1, csqrtd(Q[o[i]])); if (!hint(l.re * 0x1p40, par + 2 * i) || !hint(l.im * 0x1p40, par + 2 * i + 1)) ok = 0; } if (!ok) return 0;
    const prog *G = PR + P->com + k; memcpy(RC, I, sizeof I); run_(G, RC, par); for (int i = 0; i < G->nt && ok; i++) if (!test_(RC + G->t[i][0], G->t[i][1])) ok = 0;
    if (ok) { for (int i = 0; i < 6; i++) lam[i] = par[i]; *kk = k; return 1; } }
  return 0; }

static int env_(const prob *P, const big *T, big *par) {
  const prog *G = PR + P->full; static __thread cd *V; if (!V) V = malloc(sizeof(cd) * 2400); double sc = p2((int)T[0]);
  V[0] = C((double)T[1] * sc, 0); V[1] = C((double)T[2] * sc, 0); V[2] = C((double)T[3] * sc, 0); V[3] = C((double)T[7] * sc, (double)T[8] * sc); V[4] = C((double)T[16] * sc, (double)T[17] * sc); memset(par, 0, sizeof(big) * NPAR);
  for (int i = 0; i < 6; i++) par[P_S01 + i] = P->s[i]; par[P_LE] = -40; for (int i = 0; i < 4; i++) par[2 * i] = (big)1 << 40;
  for (int n = 0; n < G->nqc; n++) { int i = G->qc[n]; const op *o = G->o + i; cd *z = V + G->nin + i, a = o->c == O_CST ? C(0, 0) : V[o->a];
    switch (o->c) { case O_MUL: *z = cmul(a, V[o->b]); break; case O_ADD: *z = cadd(a, V[o->b]); break; case O_SUB: *z = csub(a, V[o->b]); break; case O_NEG: *z = C(-a.re, -a.im); break; case O_INV: *z = cz(a) ? C(0, 0) : rdivc(1, a); break; case O_POW: *z = cpow_(a, o->b); break;
      case O_CONJ: *z = C(a.re, -a.im); break; case O_RE: *z = C(a.re, 0); break;
      case O_CST: { big A = o->a < NPAR ? par[o->a] : G->con[o->a - NPAR], B = o->b < NPAR ? par[o->b] : G->con[o->b - NPAR], E = o->e < NPAR ? par[o->e] : G->con[o->e - NPAR]; *z = cscale(C((double)A, (double)B), p2((int)E)); break; }
      default: return 0; } }
  for (int k = 0; k < 4; k++) { cd q = V[G->q[k]]; if (cz(q)) return 0; cd l = rdivc(1, csqrtd(q)); if (!hint(l.re * 0x1p40, par + 2 * k) || !hint(l.im * 0x1p40, par + 2 * k + 1)) return 0; }
  return 1; }
typedef struct { int n; double v; } ratt;
static ratt rat30(const reg *z) {
  if (z->g >= GX) return (ratt){99, 1e300}; dg t = digs(z); double c = cabs_(t.c), q[5]; for (int j = 0; j < 5; j++) q[j] = cabs_(t.L[j]); double S = q[0] + q[1] + q[2], F = q[3] + q[4];
  for (int n = 0; n < 24; n++) if (S / p2(n) + F + t.r / p2(2 * n) < 0.95 * c) return (ratt){n, (S + F + t.r) / c};
  return (ratt){99, (S + F + t.r) / (c > 1e-300 ? c : 1e-300)}; }
static uint32_t mix_(const prog *G, const reg *R, unsigned char *ok) {
  uint32_t sel = 0; int need = 0; unsigned char out[71]; for (int i = 0; i < 12; i++) out[i] = ok[i]; for (int i = 12; i < 71; i++) out[i] = 1;
  for (int p = 0; p < 28; p++) { if (ok[15 + p]) sel |= 1u << p; else if (ok[43 + p]) need = 1; else { need = 1; ratt a = rat30(R + G->t[15 + p][0]), b = rat30(R + G->t[43 + p][0]); out[(a.n < b.n || (a.n == b.n && a.v < b.v) ? 15 : 43) + p] = 0; } }
  if (need) for (int i = 12; i < 15; i++) out[i] = ok[i]; memcpy(ok, out, 71); return sel; }
static double rat_(const reg *z) { if (z->g >= GX) return 1e9; double q = p2(z->k - KB), c = cabs_(C((double)z->d[5] * q, (double)z->d[11] * q)); return c != 0 ? (double)((u128)z->S + z->r) * q / c : 1e9; }
static void take(const reg *R, const int *a, int n, double *c) { for (int i = 0; i < n; i++) { const reg *z = R + a[i]; if (z->g >= GX) continue; dg t = digs(z); if (cz(t.c)) continue; double q = cabs_(t.c); for (int j = 0; j < 3; j++) c[j] += cabs_(t.L[j]) / q; } }
static double mx3(const double *c) { double m = c[0]; if (c[1] > m) m = c[1]; if (c[2] > m) m = c[2]; return m; }
static void contrib(const prog *G, const reg *R, const unsigned char *ok, int axr, double *c) {
  c[0] = c[1] = c[2] = 0;
  if (!axr) { int a[71], n = 0; for (int i = 0; i < 4; i++) if (!ok[i]) a[n++] = G->q[i]; if (n) take(R, a, n, c); if (mx3(c) <= 0) { n = 0; for (int i = 0; i < 71 && n < 8; i++) if (!ok[i]) a[n++] = G->t[i][0]; take(R, a, n, c); } if (mx3(c) <= 0) take(R, G->q, 4, c); return; }
  double s[3] = {1e-12, 1e-12, 1e-12}; int nd[64], n = 0; for (int i = 0; i < 12; i++) { const reg *z = R + G->t[i][0]; if (z->g >= GX) continue; dg t = digs(z); if (!cz(t.c)) { double q = cabs_(t.c); for (int j = 0; j < 3; j++) s[j] += cabs_(t.L[j]) / q; } }
  cs_ S_ = {0, 0}; for (int j = 0; j < 3; j++) csa(&S_, s[j]); double S = csv(S_), wv = -1; int wr = -1; for (int i = 0; i < 12; i++) if (!test_(R + G->t[i][0], G->t[i][1])) nd[n++] = G->t[i][0];
  for (int i = 12; i < 15; i++) { double v = rat_(R + G->t[i][0]); int r = G->t[i][0]; if (v > wv || (v == wv && r > wr)) { wv = v; wr = r; } }
  for (int q = 0; q < 28; q++) { double r1 = rat_(R + G->t[15 + q][0]), rg = rat_(R + G->t[43 + q][0]); int gr = G->t[43 + q][0]; if (wv > rg || (wv == rg && wr > gr)) { rg = wv; gr = wr; } if ((r1 < rg ? r1 : rg) >= 1) nd[n++] = r1 <= rg ? G->t[15 + q][0] : gr; }
  for (int i = 0; i < n; i++) { const reg *z = R + nd[i]; if (z->g >= GX) continue; dg t = digs(z); cs_ hs = {0, 0}; for (int j = 0; j < 5; j++) csa(&hs, cabs_(t.L[j])); double h = csv(hs) + t.r, w = rat_(z); if (w > 8.0) w = 8.0; for (int j = 0; j < 3; j++) c[j] += w * (cabs_(t.L[j]) + t.r * s[j] / S) / (h > 1e-300 ? h : 1e-300); }
  if (!(mx3(c) > 0)) { c[0] = s[0]; c[1] = s[1]; c[2] = s[2]; } }

typedef struct { int ks[3], kind, comk; uint32_t mask; i64 ix[3]; big T[25], T1[25], lam[8], kap[2]; } leaf;
typedef struct { i64 nodes, leaves, holes, ref, com, evals; } stat_;
static int visit_(const prob *P, const int *ks, const i64 *ix, int axr, int maxk, leaf *L, int *ax, stat_ *st) {
  int Eb; big T[25], T1[25], kap[2], par[NPAR]; st->nodes++; block_(P, ks, ix, &Eb, T); for (int j = 0; j < 3; j++) { L->ks[j] = ks[j]; L->ix[j] = ix[j]; }
  if (com_(P, T, L->lam, &L->comk)) { L->kind = 1; memcpy(L->T, T, sizeof T); st->leaves++; st->com++; return 1; }
  int rf = P->ref >= 0 && small_(P, T, T1, kap); const big *U = rf ? T1 : T; st->ref += rf; const prog *G = PR + P->full; unsigned char ok[71]; int all = 0, have = 0; uint32_t sel = 0;
  if (env_(P, U, par)) { have = 1; st->evals++; forms(RF, U); run_(G, RF, par); for (int i = 0; i < G->nt; i++) ok[i] = test_(RF + G->t[i][0], G->t[i][1]); sel = mix_(G, RF, ok); all = 1; for (int i = 0; i < G->nt; i++) all &= ok[i]; }
  if (all) { L->kind = rf ? 2 : 3; L->mask = sel; memcpy(L->T, T, sizeof T); if (rf) { memcpy(L->T1, T1, sizeof T1); memcpy(L->kap, kap, sizeof kap); } memcpy(L->lam, par, sizeof L->lam); st->leaves++; return 1; }
  if (ks[0] + ks[1] + ks[2] >= maxk) { st->holes++; return -1; }
  double c[3] = {0, 0, 0}; if (have) contrib(G, RF, ok, axr, c);
  if (!have || !(mx3(c) > 0)) { int b = 0; for (int j = 1; j < 3; j++) if (ks[j] < ks[b]) b = j; *ax = b; return 0; }
  int b = 0; for (int j = 1; j < 3; j++) if (c[j] > c[b]) b = j; *ax = b; return 0; }
typedef struct { int ks[3]; i64 ix[3]; } node;
static void mkprob(prob *P, const int *ip, const i64 *lp, const int *Dm, const i64 *Dx, const int *Tm, const i64 *Tx) {
  P->cl = ip[0]; P->inv = ip[1]; P->cE = ip[2]; P->D = (poly){ip[3], ip[4], 0, ip[5], (const int (*)[3])Dm, (const i64 (*)[2])Dx, lp[6]}; P->T = (poly){ip[6], ip[7], 0, ip[8], (const int (*)[3])Tm, (const i64 (*)[2])Tx, lp[7]}; P->full = ip[9]; P->adap = ip[10]; P->com = ip[11]; P->ref = ip[12];
  for (int i = 0; i < 11; i++) P->outs[i] = ip[13 + i]; P->gdet = ip[24]; P->gQ2 = ip[25]; P->gQ3 = ip[26]; P->gTD = ip[27]; P->gT2 = ip[28]; P->gT3 = ip[29]; for (int j = 0; j < 3; j++) { P->cmu[j] = lp[j]; P->hmu[j] = lp[3 + j]; } for (int i = 0; i < 6; i++) P->s[i] = i ? 1 - 2 * ((P->cl >> (5 - i)) & 1) : 1; }
int bl_leafsize(void) { return sizeof(leaf); }
i64 bl_walk(const int *ip, const i64 *lp, const int *Dm, const i64 *Dx, const int *Tm, const i64 *Tx, int axr, int maxk, i64 maxnodes, int stophole, char *code, i64 ncode, leaf *out, i64 nout, i64 *stats) {
  prob P; mkprob(&P, ip, lp, Dm, Dx, Tm, Tx); ensure(); stat_ st = {0}; static __thread node *S; if (!S) S = malloc(sizeof(node) * 4096); int sp = 0; memset(S, 0, sizeof(node)); sp = 1; i64 nc = 0, nl = 0; leaf L; memset(&L, 0, sizeof L);
  while (sp) { node n = S[--sp]; if (nc + 2 >= ncode || nl >= nout) return -1; if (st.nodes >= maxnodes || (stophole && st.holes)) { st.holes++; code[nc++] = 'H'; continue; }
    int ax = 0, v = visit_(&P, n.ks, n.ix, axr, maxk, &L, &ax, &st); if (v == 1) { code[nc++] = 'L'; out[nl++] = L; memset(&L, 0, sizeof L); } else if (v < 0) code[nc++] = 'H'; else { code[nc++] = 'a' + ax; node a = n; a.ks[ax]++; a.ix[ax] = 2 * n.ix[ax] + 1; S[sp++] = a; a.ix[ax] = 2 * n.ix[ax]; S[sp++] = a; } }
  code[nc] = 0; memcpy(stats, &st, sizeof st); return nl; }
int bl_run(int slot, const big *T, const big *T1, const big *par, i64 *dig, u64 *meta) {
  ensure(); const prog *G = PR + slot; if (T1) forms7(RF, T, T1); else forms(RF, T); run_(G, RF, par); for (int i = 0; i < G->nin + G->n; i++) { memcpy(dig + 12 * i, RF[i].d, 96); u64 *m = meta + 7 * i; m[0] = RF[i].k; m[1] = RF[i].m; m[2] = RF[i].S; m[3] = (u64)RF[i].r; m[4] = (u64)(RF[i].r >> 64); m[5] = (u64)RF[i].g; m[6] = (u64)(RF[i].g >> 64); } return G->nin + G->n; }
int bl_regsize(void) { return sizeof(reg); }
void bl_exec(int slot, const reg *in, const big *par, reg *out) { const prog *G = PR + slot; memcpy(out, in, sizeof(reg) * G->nin); run_(G, out, par); }
int bl_test(const reg *x, int k) { return test_(x, k); }
void bl_digs(const reg *x, double *o) { dg t = digs(x); o[0] = t.c.re; o[1] = t.c.im; for (int j = 0; j < 5; j++) { o[2 + 2 * j] = t.L[j].re; o[3 + 2 * j] = t.L[j].im; } o[12] = t.r; }
void bl_inreg(reg *z, int E, const big *c, const big *l) { big L[5][2]; memcpy(L, l, sizeof L); inreg(z, E, c[0], c[1], L); }
void bl_forms(reg *R, const big *T) { forms(R, T); }
void bl_forms7(reg *R, const big *T, const big *T1) { forms7(R, T, T1); }
void bl_block(const int *ip, const i64 *lp, const int *Dm, const i64 *Dx, const int *Tm, const i64 *Tx, const int *ks, const i64 *ix, big *T) { prob P; int E; mkprob(&P, ip, lp, Dm, Dx, Tm, Tx); block_(&P, ks, ix, &E, T); }
