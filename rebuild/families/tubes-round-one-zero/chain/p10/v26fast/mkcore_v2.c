 
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64; typedef unsigned _BitInt(320) u320;
#define GM 12
#define NMX 455
typedef struct { short s1, l1, s2, l2, st, lt; } RP;
typedef struct { int g, nm, nr, np; int off[GM + 1][GM + 1]; short deg[NMX]; RP *p; } Bas;
static Bas B[GM + 1]; static int ready = 0;
static void init(void) {
  if (ready) return;
  for (int g = 0; g <= GM; g++) { Bas *b = &B[g]; b->g = g; int k = 0; b->nr = 0; memset(b->off, -1, sizeof b->off);
    for (int c = 0; c <= g; c++) for (int r = 0; r <= g - c; r++) { b->off[r][c] = k; b->nr++; for (int i = 0; i <= g - r - c; i++) b->deg[k + i] = i + r + c; k += g - r - c + 1; }
    b->nm = k; b->p = 0; int n = 0;
    for (int pass = 0; pass < 2; pass++) { n = 0;
      for (int c1 = 0; c1 <= g; c1++) for (int b1 = 0; b1 <= g - c1; b1++) for (int c2 = 0; c1 + c2 <= g; c2++) for (int b2 = 0; b1 + b2 + c1 + c2 <= g; b2++) {
        if (pass) { RP *q = &b->p[n]; q->s1 = b->off[b1][c1]; q->l1 = g - b1 - c1 + 1; q->s2 = b->off[b2][c2]; q->l2 = g - b2 - c2 + 1; q->st = b->off[b1 + b2][c1 + c2]; q->lt = g - b1 - b2 - c1 - c2 + 1; }
        n++; }
      if (!pass) b->p = malloc(n * sizeof(RP)); }
    b->np = n; }
  ready = 1; }
int mk_nm(int g) { init(); return B[g].nm; }
void mk_rows(int g, int *off) { init(); for (int r = 0; r <= GM; r++) for (int c = 0; c <= GM; c++) off[r * (GM + 1) + c] = B[g].off[r][c]; }

 
typedef struct { char *p; size_t n, cap; } Ar;
static Ar MA;
static void *mget_(size_t n) { n = (n + 63) & ~(size_t)63; if (MA.n + n > MA.cap) return 0; void *q = MA.p + MA.n; MA.n += n; return q; }
static int need(size_t cap) { if (MA.cap < cap) { free(MA.p); MA.p = aligned_alloc(64, cap); MA.cap = MA.p ? cap : 0; } MA.n = 0; return MA.p != 0; }

 
static void f_mul(int g, const double *restrict a, const double *restrict b, double *restrict o) {
  const Bas *q = &B[g]; const int nm = q->nm; const double *ai = a + nm, *bi = b + nm; double *oi = o + nm; memset(o, 0, 2 * nm * sizeof(double));
  for (int k = 0; k < q->np; k++) { const RP *p = &q->p[k]; const double *yr = b + p->s2, *yi = bi + p->s2;
    int n1 = p->l1 < p->lt ? p->l1 : p->lt;
    for (int i = 0; i < n1; i++) { double xr = a[p->s1 + i], xi = ai[p->s1 + i]; if (xr == 0 && xi == 0) continue; int m = p->lt - i; if (m > p->l2) m = p->l2; double *R = o + p->st + i, *I = oi + p->st + i;
      for (int j = 0; j < m; j++) { R[j] += xr * yr[j] - xi * yi[j]; I[j] += xr * yi[j] + xi * yr[j]; } } } }
static void f_nor(int g, const double *a, double *N) { const Bas *q = &B[g]; for (int d = 0; d <= g; d++) N[d] = 0; for (int i = 0; i < q->nm; i++) N[q->deg[i]] += sqrt(a[i] * a[i] + a[q->nm + i] * a[q->nm + i]); }
 
static void f_mule(int g, const double *a, const double *b, double *o) {
  int nm = B[g].nm; double Na[GM + 2], Nb[GM + 2], tl[GM + 3]; f_mul(g, a, b, o); f_nor(g, a, Na); f_nor(g, b, Nb); tl[g + 1] = 0; for (int d = g; d >= 0; d--) tl[d] = tl[d + 1] + Nb[d];
  double hi = 0, ma = 0; for (int d = 0; d <= g; d++) { hi += Na[d] * tl[g - d + 1]; ma += Na[d]; } double ea = a[2 * nm], eb = b[2 * nm]; o[2 * nm] = hi + ma * eb + tl[0] * ea + ea * eb; }
static double f_mag(int g, const double *a) { int nm = B[g].nm; double s = 0; for (int i = 0; i < nm; i++) s += sqrt(a[i] * a[i] + a[nm + i] * a[nm + i]); return s + a[2 * nm]; }
 
static void f_run(int g, int n, const int *op, const int *a, const int *b, const double *cr, const double *ci, const double *env, double *R, int err) {
  int nm = B[g].nm, sz = 2 * nm + 1;
  for (int k = 0; k < n; k++) { double *r = R + (size_t)k * sz; const double *x = R + (size_t)a[k] * sz, *y = R + (size_t)b[k] * sz;
    switch (op[k]) {
      case 0: memset(r, 0, sz * sizeof(double)); r[0] = cr[k]; r[nm] = ci[k]; break;
      case 1: memcpy(r, env + (size_t)a[k] * sz, sz * sizeof(double)); break;
      case 2: for (int i = 0; i < sz; i++) r[i] = x[i] + y[i]; break;
      case 3: if (err) f_mule(g, x, y, r); else { f_mul(g, x, y, r); r[2 * nm] = 0; } break;
      default: for (int i = 0; i < 2 * nm; i++) r[i] = -x[i]; r[2 * nm] = x[2 * nm]; } } }
static void f_par(int g, const double *pc, const double *h, double *env) { int nm = B[g].nm, sz = 2 * nm + 1; memset(env, 0, 3 * sz * sizeof(double));
  int u[3]; if (g >= 1) { u[0] = B[g].off[0][0] + 1; u[1] = B[g].off[1][0]; u[2] = B[g].off[0][1]; } for (int t = 0; t < 3; t++) { env[t * sz] = pc[t]; if (g >= 1) env[t * sz + u[t]] = h[t]; } }
static void f_trunc(int gs, int gd, const double *x, double *o) { const Bas *s = &B[gs], *d = &B[gd]; memset(o, 0, (2 * d->nm + 1) * sizeof(double)); double dr = 0;
  for (int c = 0; c <= gs; c++) for (int r = 0; r <= gs - c; r++) { int q = s->off[r][c], w = d->off[r][c] < 0 || r + c > gd ? -1 : d->off[r][c]; for (int i = 0; i <= gs - r - c; i++) {
      if (w >= 0 && i + r + c <= gd) { o[w + i] = x[q + i]; o[d->nm + w + i] = x[s->nm + q + i]; } else dr += sqrt(x[q + i] * x[q + i] + x[s->nm + q + i] * x[s->nm + q + i]); } }
  o[2 * d->nm] = x[2 * s->nm] + dr; }
static int f_inv(int n, const double *Mr, const double *Mi, double *Ir, double *Ii) {  
  double A[16][32], C[16][32]; for (int i = 0; i < n; i++) for (int j = 0; j < 2 * n; j++) { A[i][j] = j < n ? Mr[i * n + j] : (j - n == i); C[i][j] = j < n ? Mi[i * n + j] : 0; }
  for (int k = 0; k < n; k++) { int p = k; double best = -1; for (int i = k; i < n; i++) { double v = A[i][k] * A[i][k] + C[i][k] * C[i][k]; if (v > best) { best = v; p = i; } } if (!(best > 0)) return 1;
    if (p != k) for (int j = 0; j < 2 * n; j++) { double t = A[k][j]; A[k][j] = A[p][j]; A[p][j] = t; t = C[k][j]; C[k][j] = C[p][j]; C[p][j] = t; }
    double d = A[k][k] * A[k][k] + C[k][k] * C[k][k], ur = A[k][k] / d, ui = -C[k][k] / d; for (int j = 0; j < 2 * n; j++) { double x = A[k][j] * ur - C[k][j] * ui, y = A[k][j] * ui + C[k][j] * ur; A[k][j] = x; C[k][j] = y; }
    for (int i = 0; i < n; i++) if (i != k) { double fr = A[i][k], fi = C[i][k]; if (fr == 0 && fi == 0) continue; for (int j = 0; j < 2 * n; j++) { double x = A[k][j], y = C[k][j]; A[i][j] -= fr * x - fi * y; C[i][j] -= fr * y + fi * x; } } }
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { Ir[i * n + j] = A[i][n + j]; Ii[i * n + j] = C[i][n + j]; } return 0; }
typedef struct { int n; const int *op, *a, *b; const double *cr, *ci; int no; const int *out; } FP;
 
int mk_fcheck0(int n, int np, const int *pop, const int *pa, const int *pb, const double *pcr, const double *pci, const int *pout, int nj, const int *jop, const int *ja, const int *jb, const double *jcr, const double *jci, const int *jout,
              const double *x0, const double *Y0r, const double *Y0i, const double *pc, const double *h, int cd, int yd, int gR, int gM, double *res) {
  init(); int nc = B[cd].nm, sc = 2 * nc + 1, ny = B[yd].nm, sy = 2 * ny + 1, sR = 2 * B[gR].nm + 1, sM = 2 * B[gM].nm + 1; int mx = np > nj ? np : nj;
  size_t cap = sizeof(double) * ((size_t)(mx + 16) * (size_t)(sR > sM ? sR : sM) * 2 + (size_t)n * sc + (size_t)8 * n * n * (sy > sM ? sy : sM) + (size_t)(n + 3) * (sc + sy + sR + 2 * sM) + (size_t)n * n * sR) + ((size_t)1 << 20);
  if (!need(cap)) return 2;
   
  double *env = mget_((n + 3) * sc * 8), *R = mget_((size_t)mx * (sR > sM ? sR : sM) * 8), *X = mget_(n * sc * 8), *D = mget_((sR > sM ? sR : sM) * 8 * 2); if (!env || !R || !X || !D) return 2;
  memset(X, 0, n * sc * 8); for (int i = 0; i < n; i++) { X[i * sc] = x0[2 * i]; X[i * sc + nc] = x0[2 * i + 1]; }
  f_par(cd, pc, h, env);
  for (int it = 0; it < cd + 3; it++) { memcpy(env + 3 * sc, X, n * sc * 8); f_run(cd, np, pop, pa, pb, pcr, pci, env, R, 0);
    for (int i = 0; i < n; i++) { memset(D, 0, sc * 8); for (int j = 0; j < n; j++) { double yr = Y0r[i * n + j], yi = Y0i[i * n + j]; const double *f = R + (size_t)pout[j] * sc; for (int t = 0; t < nc; t++) { D[t] += yr * f[t] - yi * f[nc + t]; D[nc + t] += yr * f[nc + t] + yi * f[t]; } }
      double *x = X + i * sc; for (int t = 0; t < 2 * nc; t++) x[t] -= D[t]; x[2 * nc] = 0; } }
   
  double *ey = mget_((n + 3) * sy * 8), *J = mget_((size_t)n * n * sy * 8), *Y = mget_((size_t)n * n * sy * 8), *Z = mget_((size_t)n * n * sy * 8), *W = mget_((size_t)n * n * sy * 8); if (!ey || !J || !Y || !Z || !W) return 2;
  f_par(yd, pc, h, ey); for (int i = 0; i < n; i++) { f_trunc(cd, yd, X + i * sc, ey + (3 + i) * sy); ey[(3 + i) * sy + 2 * ny] = 0; }
  f_run(yd, nj, jop, ja, jb, jcr, jci, ey, R, 0); for (int k = 0; k < n * n; k++) memcpy(J + (size_t)k * sy, R + (size_t)jout[k] * sy, sy * 8);
  double Mr[256], Mi[256], Ir[256], Ii[256]; for (int k = 0; k < n * n; k++) { Mr[k] = J[(size_t)k * sy]; Mi[k] = J[(size_t)k * sy + ny]; } if (f_inv(n, Mr, Mi, Ir, Ii)) return 1;
  memset(Y, 0, (size_t)n * n * sy * 8); for (int k = 0; k < n * n; k++) { Y[(size_t)k * sy] = Ir[k]; Y[(size_t)k * sy + ny] = Ii[k]; }
  for (int it = 0; it < 5; it++) {
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { double *z = Z + (size_t)(i * n + j) * sy; memset(z, 0, sy * 8); for (int l = 0; l < n; l++) { f_mul(yd, J + (size_t)(i * n + l) * sy, Y + (size_t)(l * n + j) * sy, D); for (int t = 0; t < 2 * ny; t++) z[t] -= D[t]; } if (i == j) z[0] += 2; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { double *z = W + (size_t)(i * n + j) * sy; memset(z, 0, sy * 8); for (int l = 0; l < n; l++) { f_mul(yd, Y + (size_t)(i * n + l) * sy, Z + (size_t)(l * n + j) * sy, D); for (int t = 0; t < 2 * ny; t++) z[t] += D[t]; } }
    double *q = Y; Y = W; W = q; }
   
  double *eR = mget_((n + 3) * sR * 8), *YR = mget_((size_t)n * n * sR * 8); if (!eR || !YR) return 2; double A[16];
  f_par(gR, pc, h, eR); for (int i = 0; i < n; i++) f_trunc(cd, gR, X + i * sc, eR + (3 + i) * sR); f_run(gR, np, pop, pa, pb, pcr, pci, eR, R, 1); for (int k = 0; k < n * n; k++) f_trunc(yd, gR, Y + (size_t)k * sy, YR + (size_t)k * sR);
  for (int i = 0; i < n; i++) { double *acc = D + sR; memset(acc, 0, sR * 8); for (int j = 0; j < n; j++) { f_mule(gR, YR + (size_t)(i * n + j) * sR, R + (size_t)pout[j] * sR, D); for (int t = 0; t < sR; t++) acc[t] += D[t]; } A[i] = f_mag(gR, acc); }
   
  double *eM = mget_((n + 3) * sM * 8), *YM = mget_((size_t)n * n * sM * 8), *xe = mget_(n * 8); if (!eM || !YM || !xe) return 2;
  f_par(gM, pc, h, eM); for (int i = 0; i < n; i++) { f_trunc(cd, gM, X + i * sc, eM + (3 + i) * sM); xe[i] = eM[(3 + i) * sM + sM - 1]; } for (int k = 0; k < n * n; k++) f_trunc(yd, gM, Y + (size_t)k * sy, YM + (size_t)k * sM);
  double r[16], bestr = 0; int have = 0, bok = 0; for (int i = 0; i < n; i++) { r[i] = 3 * A[i]; if (!(r[i] > 1e-300)) r[i] = 1e-300; }
  for (int it = 0; it < 6; it++) { for (int i = 0; i < n; i++) eM[(3 + i) * sM + sM - 1] = xe[i] + r[i]; f_run(gM, nj, jop, ja, jb, jcr, jci, eM, R, 1); double img[16], rat = -INFINITY; int fin = 1;
    for (int i = 0; i < n; i++) { double s = A[i]; for (int l = 0; l < n; l++) { double *acc = D + sM; memset(acc, 0, sM * 8); if (i == l) acc[0] = 1; for (int j = 0; j < n; j++) { f_mule(gM, YM + (size_t)(i * n + j) * sM, R + (size_t)jout[j * n + l] * sM, D); for (int t = 0; t < sM - 1; t++) acc[t] -= D[t]; acc[sM - 1] += D[sM - 1]; } s += f_mag(gM, acc) * r[l]; } img[i] = s; }
    for (int i = 0; i < n; i++) { double q = img[i] / r[i]; if (!isfinite(img[i])) fin = 0; if (q > rat || q != q) rat = q; }
    if (rat != rat) return 3;
    if (!have || rat < bestr) { have = 1; bestr = rat; bok = rat < 1; }
    if (rat < 1) break; if (!fin || rat > 1e6) break; for (int i = 0; i < n; i++) r[i] = img[i] * 1.25; }
  res[0] = bok; res[1] = bestr; return 0; }

 
typedef double v4 __attribute__((vector_size(32))); typedef long long v4i __attribute__((vector_size(32)));
typedef struct { unsigned short p, q; } PQ;             
typedef struct { int have, n; int *st; PQ *v; } PL;     
static PL LS[GM + 1][GM + 1];                           
static const PL *plist(int g, int d) {
  if (d > g) d = g; PL *L = &LS[g][d]; if (L->have) return L; const Bas *b = &B[g];
  for (int pass = 0; pass < 2; pass++) { int n = 0, t = 0;
    for (int c = 0; c <= g; c++) for (int r = 0; r <= g - c; r++) for (int i = 0; i <= g - r - c; i++, t++) { if (pass) L->st[t] = n;
      for (int c1 = 0; c1 <= c && c1 <= d; c1++) for (int r1 = 0; r1 <= r && r1 + c1 <= d; r1++) for (int i1 = 0; i1 <= i && i1 + r1 + c1 <= d; i1++) { if (pass) { L->v[n].p = 4 * (b->off[r1][c1] + i1); L->v[n].q = 4 * (b->off[r - r1][c - c1] + i - i1); } n++; } }
    if (!pass) { L->v = malloc(n * sizeof(PQ)); L->st = malloc((b->nm + 1) * sizeof(int)); if (!L->v || !L->st) return 0; } else L->st[t] = n; L->n = n; }
  L->have = 1; return L; }
static inline v4 ld(const double *p) { v4 r; memcpy(&r, p, 32); return r; }
static inline void sd(double *p, v4 x) { memcpy(p, &x, 32); }
static inline v4 bc(double x) { return (v4){x, x, x, x}; }
#define LANE(p) ld(p)
 
#define STEP(AR, Ai, BR, BI, s) { v4 xr = AR, xi = Ai, yr = BR, yi = BI; s##0 += xr * yr; s##1 += xi * yi; s##2 += xr * yi; s##3 += xi * yr; }
static void k_mul4(const PL *L, int nm, const double *a, const double *b, double *o) { const double *ai = a + 4 * nm, *bi = b + 4 * nm; double *oi = o + 4 * nm;
  for (int t = 0; t < nm; t++) { const PQ *q = L->v + L->st[t], *z = L->v + L->st[t + 1]; v4 u0 = bc(0), u1 = u0, u2 = u0, u3 = u0, w0 = u0, w1 = u0, w2 = u0, w3 = u0;
    for (; q + 1 < z; q += 2) { STEP(ld(a + q[0].p), ld(ai + q[0].p), ld(b + q[0].q), ld(bi + q[0].q), u) STEP(ld(a + q[1].p), ld(ai + q[1].p), ld(b + q[1].q), ld(bi + q[1].q), w) }
    if (q < z) STEP(ld(a + q[0].p), ld(ai + q[0].p), ld(b + q[0].q), ld(bi + q[0].q), u)
    sd(o + 4 * t, (u0 + w0) - (u1 + w1)); sd(oi + 4 * t, (u2 + w2) + (u3 + w3)); } }
 
static void k_ns(const PL *L, int nm, int n, const double *const *a, const double *const *b, double *o) { double *oi = o + 4 * nm;
  for (int t = 0; t < nm; t++) { const PQ *q0 = L->v + L->st[t], *z = L->v + L->st[t + 1]; v4 u0 = bc(0), u1 = u0, u2 = u0, u3 = u0, w0 = u0, w1 = u0, w2 = u0, w3 = u0;
    for (int l = 0; l < n; l++) { const double *x = a[l], *xi_ = x + nm, *y = b[l], *yi_ = y + 4 * nm; const PQ *q = q0;
      for (; q + 1 < z; q += 2) { STEP(bc(x[q[0].p >> 2]), bc(xi_[q[0].p >> 2]), ld(y + q[0].q), ld(yi_ + q[0].q), u) STEP(bc(x[q[1].p >> 2]), bc(xi_[q[1].p >> 2]), ld(y + q[1].q), ld(yi_ + q[1].q), w) }
      if (q < z) STEP(bc(x[q[0].p >> 2]), bc(xi_[q[0].p >> 2]), ld(y + q[0].q), ld(yi_ + q[0].q), u) }
    sd(o + 4 * t, (u0 + w0) - (u1 + w1)); sd(oi + 4 * t, (u2 + w2) + (u3 + w3)); } }
static void k_wn(const PL *L, int nm, int n, const double *const *w_, const double *const *s_, double *o) { double *oi = o + 4 * nm;
  for (int t = 0; t < nm; t++) { const PQ *q0 = L->v + L->st[t], *z = L->v + L->st[t + 1]; v4 u0 = bc(0), u1 = u0, u2 = u0, u3 = u0, w0 = u0, w1 = u0, w2 = u0, w3 = u0;
    for (int l = 0; l < n; l++) { const double *x = w_[l], *xi_ = x + 4 * nm, *y = s_[l], *yi_ = y + nm; const PQ *q = q0;
      for (; q + 1 < z; q += 2) { STEP(ld(x + q[0].p), ld(xi_ + q[0].p), bc(y[q[0].q >> 2]), bc(yi_[q[0].q >> 2]), u) STEP(ld(x + q[1].p), ld(xi_ + q[1].p), bc(y[q[1].q >> 2]), bc(yi_[q[1].q >> 2]), w) }
      if (q < z) STEP(ld(x + q[0].p), ld(xi_ + q[0].p), bc(y[q[0].q >> 2]), bc(yi_[q[0].q >> 2]), u) }
    sd(o + 4 * t, (u0 + w0) - (u1 + w1)); sd(oi + 4 * t, (u2 + w2) + (u3 + w3)); } }
 
static void wide(const double *const *x, int m, double *o) { int i = 0;
  for (; i + 4 <= m; i += 4) { v4 a = ld(x[0] + i), b = ld(x[1] + i), c = ld(x[2] + i), d = ld(x[3] + i); v4 p = __builtin_shuffle(a, b, (v4i){0, 4, 2, 6}), q = __builtin_shuffle(a, b, (v4i){1, 5, 3, 7}), r = __builtin_shuffle(c, d, (v4i){0, 4, 2, 6}), s = __builtin_shuffle(c, d, (v4i){1, 5, 3, 7});
    sd(o + 4 * i, __builtin_shuffle(p, r, (v4i){0, 1, 4, 5})); sd(o + 4 * i + 4, __builtin_shuffle(q, s, (v4i){0, 1, 4, 5})); sd(o + 4 * i + 8, __builtin_shuffle(p, r, (v4i){2, 3, 6, 7})); sd(o + 4 * i + 12, __builtin_shuffle(q, s, (v4i){2, 3, 6, 7})); }
  for (; i < m; i++) for (int k = 0; k < 4; k++) o[4 * i + k] = x[k][i]; }
static void narrow(const double *o, int m, double *const *x, int n) { int i = 0;
  if (n == 4) for (; i + 4 <= m; i += 4) { v4 a = ld(o + 4 * i), b = ld(o + 4 * i + 4), c = ld(o + 4 * i + 8), d = ld(o + 4 * i + 12); v4 p = __builtin_shuffle(a, b, (v4i){0, 4, 2, 6}), q = __builtin_shuffle(a, b, (v4i){1, 5, 3, 7}), r = __builtin_shuffle(c, d, (v4i){0, 4, 2, 6}), s = __builtin_shuffle(c, d, (v4i){1, 5, 3, 7});
    sd(x[0] + i, __builtin_shuffle(p, r, (v4i){0, 1, 4, 5})); sd(x[1] + i, __builtin_shuffle(q, s, (v4i){0, 1, 4, 5})); sd(x[2] + i, __builtin_shuffle(p, r, (v4i){2, 3, 6, 7})); sd(x[3] + i, __builtin_shuffle(q, s, (v4i){2, 3, 6, 7})); }
  for (; i < m; i++) for (int k = 0; k < n; k++) x[k][i] = o[4 * i + k]; }
 
static void nor2(int g, const double *a, double *N) { const Bas *q = &B[g]; int nm = q->nm; double T[NMX + 4]; const double *b = a + nm; int i = 0; for (; i + 4 <= nm; i += 4) { v4 x = ld(a + i), y = ld(b + i); sd(T + i, __builtin_ia32_sqrtpd256(x * x + y * y)); } for (; i < nm; i++) T[i] = sqrt(a[i] * a[i] + b[i] * b[i]);
  for (int d = 0; d <= g; d++) N[d] = 0; for (i = 0; i < nm; i++) N[q->deg[i]] += T[i]; }
 
static void perr(int g, const double *Na, const double *Nb, double *hi, double *ma, double *mb) { double tl[GM + 3]; tl[g + 1] = 0; for (int d = g; d >= 0; d--) tl[d] = tl[d + 1] + Nb[d]; double h = 0, m = 0; for (int d = 0; d <= g; d++) { h += Na[d] * tl[g - d + 1]; m += Na[d]; } *hi = h; *ma = m; *mb = tl[0]; }
 
typedef struct { int n, nl; const int *op, *a, *b; const double *cr, *ci; int *kd, *dg, *ord, *lst; double *hi, *ma, *mb; } PR;  
static int prep(PR *P, int n, const int *op, const int *a, const int *b, const double *cr, const double *ci) {
  P->n = n; P->op = op; P->a = a; P->b = b; P->cr = cr; P->ci = ci; P->kd = mget_(n * 4); P->dg = mget_(n * 4); P->ord = mget_(n * 4); int *lv = mget_(n * 4); P->lst = mget_((2 * n + 4) * 4); P->hi = mget_(n * 8); P->ma = mget_(n * 8); P->mb = mget_(n * 8); if (!P->mb) return 0; int top = 0;
  for (int k = 0; k < n; k++) { int o = op[k], x = a[k], y = b[k]; switch (o) {
      case 0: P->kd[k] = 0; P->dg[k] = 0; lv[k] = 0; break;
      case 1: P->kd[k] = 1; P->dg[k] = x < 3 ? 1 : 2; lv[k] = 0; break;
      case 2: P->kd[k] = 2; P->dg[k] = P->dg[x] > P->dg[y] ? P->dg[x] : P->dg[y]; lv[k] = lv[x] > lv[y] ? lv[x] : lv[y]; break;
      case 3: if (P->dg[x] == 0) { P->kd[k] = 5; P->dg[k] = P->dg[y]; lv[k] = lv[x] > lv[y] ? lv[x] : lv[y]; } else if (P->dg[y] == 0) { P->kd[k] = 6; P->dg[k] = P->dg[x]; lv[k] = lv[x] > lv[y] ? lv[x] : lv[y]; } else { P->kd[k] = 3; P->dg[k] = 3; lv[k] = 1 + (lv[x] > lv[y] ? lv[x] : lv[y]); } break;
      default: P->kd[k] = 4; P->dg[k] = P->dg[x]; lv[k] = lv[x]; }
    if (lv[k] > top) top = lv[k]; }
   
  int m = 0; if (2 * top + 3 > 2 * n + 3) return 0; for (int l = 0; l <= top; l++) { P->lst[2 * l] = m; for (int c = 1; c <= 3; c++) for (int k = 0; k < n; k++) if (lv[k] == l && P->kd[k] == 3) { int e = P->dg[a[k]] < P->dg[b[k]] ? P->dg[a[k]] : P->dg[b[k]]; if (e == c) P->ord[m++] = k; } P->lst[2 * l + 1] = m - P->lst[2 * l]; for (int k = 0; k < n; k++) if (lv[k] == l && P->kd[k] != 3) P->ord[m++] = k; }
  P->lst[2 * top + 2] = m; P->nl = top + 1; return m == n; }
 
static int run2(PR *P, int g, int cdeg, const double *env, double *R, double *wk, int err, double *N, char *hasN) {
  int nm = B[g].nm, sz = 2 * nm + 1; double *A = wk, *C = wk + 8 * nm, *O = wk + 16 * nm; if (err) memset(hasN, 0, P->n);
  for (int l = 0; l < P->nl; l++) { int s = P->lst[2 * l], np = P->lst[2 * l + 1], e = P->lst[2 * l + 2];
    for (int k = s; k < s + np; k += 4) { int m = s + np - k; if (m > 4) m = 4; const double *x[4], *y[4]; double *o[4]; int d = 0;
      for (int j = 0; j < 4; j++) { int q = P->ord[k + (j < m ? j : 0)], u = P->a[q], v = P->b[q]; if (P->dg[u] > P->dg[v]) { int t = u; u = v; v = t; } x[j] = R + (size_t)u * sz; y[j] = R + (size_t)v * sz; o[j] = R + (size_t)q * sz; int f = P->dg[u] == 1 ? 1 : P->dg[u] == 2 ? cdeg : g; if (f > d) d = f; }
      const PL *L = plist(g, d); if (!L) return 0; wide(x, 2 * nm, A); wide(y, 2 * nm, C); k_mul4(L, nm, A, C, O); narrow(O, 2 * nm, o, m);
      for (int j = 0; j < m; j++) { int q = P->ord[k + j]; double *r = R + (size_t)q * sz; r[2 * nm] = 0; if (err) { int u = P->a[q], v = P->b[q]; double *Nu = N + (size_t)u * (g + 1), *Nv = N + (size_t)v * (g + 1); if (!hasN[u]) { nor2(g, R + (size_t)u * sz, Nu); hasN[u] = 1; } if (!hasN[v]) { nor2(g, R + (size_t)v * sz, Nv); hasN[v] = 1; }
          perr(g, Nu, Nv, P->hi + q, P->ma + q, P->mb + q); double ea = R[(size_t)u * sz + 2 * nm], eb = R[(size_t)v * sz + 2 * nm]; r[2 * nm] = P->hi[q] + P->ma[q] * eb + P->mb[q] * ea + ea * eb; } } }
    for (int k = s + np; k < e; k++) { int q = P->ord[k]; double *r = R + (size_t)q * sz; const double *x = R + (size_t)P->a[q] * sz, *y = R + (size_t)P->b[q] * sz;
      switch (P->kd[q]) {
        case 0: memset(r, 0, sz * sizeof(double)); r[0] = P->cr[q]; r[nm] = P->ci[q]; break;
        case 1: memcpy(r, env + (size_t)P->a[q] * sz, sz * sizeof(double)); break;
        case 2: for (int i = 0; i < sz; i++) r[i] = x[i] + y[i]; break;
        case 4: for (int i = 0; i < 2 * nm; i++) r[i] = -x[i]; r[2 * nm] = x[2 * nm]; break;
        default: { if (P->kd[q] == 6) { const double *t = x; x = y; y = t; } double cr = x[0], ci = x[nm]; for (int i = 0; i < nm; i++) { r[i] = cr * y[i] - ci * y[nm + i]; r[nm + i] = cr * y[nm + i] + ci * y[i]; } P->ma[q] = sqrt(cr * cr + ci * ci); r[2 * nm] = P->ma[q] * y[2 * nm]; } } } }
  return 1; }
 
static void rerr(const PR *P, const double *enve, double *E) {
  for (int k = 0; k < P->n; k++) { int a = P->a[k], b = P->b[k]; switch (P->kd[k]) { case 0: E[k] = 0; break; case 1: E[k] = enve[a]; break; case 2: E[k] = E[a] + E[b]; break; case 3: E[k] = P->hi[k] + P->ma[k] * E[b] + P->mb[k] * E[a] + E[a] * E[b]; break; case 4: E[k] = E[a]; break; case 5: E[k] = P->ma[k] * E[b]; break; default: E[k] = P->ma[k] * E[a]; } } }
 
static void redeg(int gs, int gd, const double *x, double *o) { const Bas *s = &B[gs], *d = &B[gd]; if (gs == gd) { memcpy(o, x, 2 * s->nm * 8); return; } memset(o, 0, 2 * d->nm * 8); int g = gs < gd ? gs : gd;
  for (int c = 0; c <= g; c++) for (int r = 0; r <= g - c; r++) { int q = s->off[r][c], w = d->off[r][c], m = g - r - c + 1; memcpy(o + w, x + q, m * 8); memcpy(o + d->nm + w, x + s->nm + q, m * 8); } }

int mk_fcheck(int n, int np, const int *pop, const int *pa, const int *pb, const double *pcr, const double *pci, const int *pout, int nj, const int *jop, const int *ja, const int *jb, const double *jcr, const double *jci, const int *jout,
              const double *x0, const double *Y0r, const double *Y0i, const double *pc, const double *h, int cd, int yd, int gR, int gM, double *res) {
  init(); if (n > 16 || cd > GM || yd > GM || gR > GM || gM > GM || cd < 1 || yd < 1) return 2; int mx = np > nj ? np : nj, nc = B[cd].nm, sc = 2 * nc + 1, ny = B[yd].nm, sR = 2 * B[gR].nm + 1, sM = 2 * B[gM].nm + 1, sx = sR > sM ? sR : sM; if (sc > sx) sx = sc; if (2 * ny + 1 > sx) sx = 2 * ny + 1;
  int nv = (n + 3) / 4;  
  size_t cap = 8 * ((size_t)(mx + 32) * sx + (size_t)(mx + 8) * (GM + 1) + (size_t)(n + 3) * 5 * sx + (size_t)n * sx * 6 + (size_t)(n + 4) * n * sx * 14 + 32 * (size_t)sx) + (size_t)64 * mx * 24 + ((size_t)1 << 20);
  if (!need(cap)) return 2; PR P, J; if (!prep(&P, np, pop, pa, pb, pcr, pci) || !prep(&J, nj, jop, ja, jb, jcr, jci)) return 2;
  double *R = mget_((size_t)mx * sx * 8), *env = mget_((size_t)(n + 3) * sx * 8), *wk = mget_((size_t)32 * sx * 8), *X = mget_((size_t)n * sc * 8), *Q = mget_((size_t)n * sx * 8), *N = mget_((size_t)(mx + 2) * (GM + 1) * 8); char *hN = mget_(mx + 8); if (!R || !env || !wk || !X || !Q || !N || !hN) return 2;
   
  int gx = 0; memset(Q, 0, (size_t)n * sx * 8); for (int i = 0; i < n; i++) { Q[i * sc] = x0[2 * i]; Q[i * sc + 1] = x0[2 * i + 1]; } int lo = cd < yd ? cd : yd;
  for (int g = 1; g <= lo; g++) { int m = B[g].nm, s = 2 * m + 1; f_par(g, pc, h, env); for (int i = 0; i < n; i++) { redeg(gx, g, Q + i * sc, env + (size_t)(3 + i) * s); env[(size_t)(3 + i) * s + 2 * m] = 0; }
    if (!run2(&P, g, g, env, R, wk, 0, 0, 0)) return 2; for (int i = 0; i < n; i++) { double *q = Q + i * sc; memcpy(q, env + (size_t)(3 + i) * s, 2 * m * 8); for (int j = 0; j < n; j++) { double yr = Y0r[i * n + j], yi = Y0i[i * n + j]; const double *f = R + (size_t)pout[j] * s; for (int t = 0; t < m; t++) { q[t] -= yr * f[t] - yi * f[m + t]; q[m + t] -= yr * f[m + t] + yi * f[t]; } } } gx = g; }
   
  size_t sy = 2 * ny; double *Jn = mget_((size_t)n * n * sy * 8), *Yn = mget_((size_t)n * n * sy * 8), *Jd = mget_((size_t)n * n * sy * 8), *Yd = mget_((size_t)n * n * sy * 8), *Yw = mget_((size_t)4 * nv * n * sy * 8), *Zw = mget_((size_t)4 * nv * n * sy * 8); if (!Jn || !Yn || !Jd || !Yd || !Yw || !Zw) return 2;
  f_par(yd, pc, h, env); for (int i = 0; i < n; i++) { redeg(gx, yd, Q + i * sc, env + (size_t)(3 + i) * (sy + 1)); env[(size_t)(3 + i) * (sy + 1) + sy] = 0; } if (!run2(&J, yd, gx, env, R, wk, 0, 0, 0)) return 2; for (int k = 0; k < n * n; k++) memcpy(Jn + k * sy, R + (size_t)jout[k] * (sy + 1), sy * 8);
  double Mr[256], Mi[256], Ir[256], Ii[256]; for (int k = 0; k < n * n; k++) { Mr[k] = Jn[k * sy]; Mi[k] = Jn[k * sy + ny]; } if (f_inv(n, Mr, Mi, Ir, Ii)) return 1; int gy = 0; for (int k = 0; k < n * n; k++) { Yn[k * sy] = Ir[k]; Yn[k * sy + 1] = Ii[k]; }
  static const double zero_[2 * NMX]; const double *pa_[16], *pw_[16], *q4[4]; double *o4[4];
  for (int last = 0; !last;) { int g = 2 * gy + 1; if (g >= yd) { last = gy == yd || yd == 0; g = yd; } int m = B[g].nm; size_t s = 2 * m; const PL *L = plist(g, g); if (!L) return 2;
    for (int k = 0; k < n * n; k++) { redeg(yd, g, Jn + k * sy, Jd + k * s); redeg(gy, g, Yn + k * sy, Yd + k * s); }
    for (int l = 0; l < n; l++) for (int v = 0; v < nv; v++) { for (int j = 0; j < 4; j++) q4[j] = 4 * v + j < n ? Yd + (size_t)(l * n + 4 * v + j) * s : zero_; wide(q4, s, Yw + ((size_t)l * nv + v) * 4 * s); }
    for (int i = 0; i < n; i++) for (int v = 0; v < nv; v++) { double *z = Zw + ((size_t)i * nv + v) * 4 * s; for (int l = 0; l < n; l++) { pa_[l] = Jd + (size_t)(i * n + l) * s; pw_[l] = Yw + ((size_t)l * nv + v) * 4 * s; } k_ns(L, m, n, pa_, pw_, z); for (size_t t = 0; t < 4 * s; t++) z[t] = -z[t]; if (i / 4 == v) z[i % 4] += 2; }
    for (int i = 0; i < n; i++) for (int v = 0; v < nv; v++) { for (int l = 0; l < n; l++) { pa_[l] = Yd + (size_t)(i * n + l) * s; pw_[l] = Zw + ((size_t)l * nv + v) * 4 * s; } k_ns(L, m, n, pa_, pw_, wk); int c = n - 4 * v; if (c > 4) c = 4; for (int j = 0; j < c; j++) o4[j] = Yn + (size_t)(i * n + 4 * v + j) * sy; narrow(wk, s, o4, c); } gy = g; }
   
  { int m = nc; size_t s = sc; int steps = 1; if (cd > yd) steps += (cd - yd + yd) / (yd + 1); double *Yc = mget_((size_t)n * nv * 4 * 2 * m * 8), *Yt = mget_((size_t)n * n * 2 * m * 8); if (!Yc || !Yt) return 2; const PL *L = plist(cd, yd); if (!L) return 2;
    for (int k = 0; k < n * n; k++) redeg(yd, cd, Yn + k * sy, Yt + (size_t)k * 2 * m); for (int j = 0; j < n; j++) for (int v = 0; v < nv; v++) { for (int i = 0; i < 4; i++) q4[i] = 4 * v + i < n ? Yt + (size_t)((4 * v + i) * n + j) * 2 * m : zero_; wide(q4, 2 * m, Yc + ((size_t)j * nv + v) * 8 * m); }
    f_par(cd, pc, h, env); for (int i = 0; i < n; i++) { redeg(gx, cd, Q + i * sc, X + i * s); X[i * s + 2 * m] = 0; }
    for (int it = 0; it < steps; it++) { memcpy(env + 3 * s, X, n * s * 8); if (!run2(&P, cd, cd, env, R, wk, 0, 0, 0)) return 2;
      for (int v = 0; v < nv; v++) { for (int j = 0; j < n; j++) { pw_[j] = Yc + ((size_t)j * nv + v) * 8 * m; pa_[j] = R + (size_t)pout[j] * s; } k_wn(L, m, n, pw_, pa_, wk); int c = n - 4 * v; if (c > 4) c = 4; for (int i = 0; i < c; i++) { double *x = X + (size_t)(4 * v + i) * s; for (int t = 0; t < 2 * m; t++) x[t] -= wk[4 * t + i]; } } } }
   
  double A[16]; { int m = B[gR].nm; size_t s = sR; double *Yt = mget_((size_t)n * n * s * 8), *Yc = mget_((size_t)n * nv * 8 * m * 8), *NY = mget_((size_t)(n * n + n) * (GM + 1) * 8), *NF = NY + (size_t)n * n * (GM + 1); if (!Yt || !Yc || !NY) return 2; const PL *L = plist(gR, yd); if (!L) return 2;
    f_par(gR, pc, h, env); for (int i = 0; i < n; i++) f_trunc(cd, gR, X + i * sc, env + (3 + i) * s); if (!run2(&P, gR, cd < gR ? cd : gR, env, R, wk, 1, N, hN)) return 2;
    for (int k = 0; k < n * n; k++) { double t_[2 * NMX + 1]; memcpy(t_, Yn + k * sy, sy * 8); t_[sy] = 0; f_trunc(yd, gR, t_, Yt + (size_t)k * s); nor2(gR, Yt + (size_t)k * s, NY + (size_t)k * (GM + 1)); } for (int j = 0; j < n; j++) nor2(gR, R + (size_t)pout[j] * s, NF + (size_t)j * (GM + 1));
    for (int j = 0; j < n; j++) for (int v = 0; v < nv; v++) { for (int i = 0; i < 4; i++) q4[i] = 4 * v + i < n ? Yt + (size_t)((4 * v + i) * n + j) * s : zero_; wide(q4, 2 * m, Yc + ((size_t)j * nv + v) * 8 * m); }
    for (int v = 0; v < nv; v++) { for (int j = 0; j < n; j++) { pw_[j] = Yc + ((size_t)j * nv + v) * 8 * m; pa_[j] = R + (size_t)pout[j] * s; } k_wn(L, m, n, pw_, pa_, wk);
      for (int i = 4 * v; i < n && i < 4 * v + 4; i++) { double e = 0, q = 0; const double *w = wk + i - 4 * v; for (int t = 0; t < m; t++) q += sqrt(w[4 * t] * w[4 * t] + w[4 * (m + t)] * w[4 * (m + t)]); for (int j = 0; j < n; j++) { double hi, ma, mb, ea = Yt[(size_t)(i * n + j) * s + 2 * m], eb = R[(size_t)pout[j] * s + 2 * m]; perr(gR, NY + (size_t)(i * n + j) * (GM + 1), NF + (size_t)j * (GM + 1), &hi, &ma, &mb); e += hi + ma * eb + mb * ea + ea * eb; } A[i] = q + e; } } }
   
  int m = B[gM].nm; size_t s = sM; double *Yt = mget_((size_t)n * n * s * 8), *Jw = mget_((size_t)n * nv * 8 * m * 8), *NY = mget_((size_t)2 * n * n * (GM + 1) * 8), *NJ = NY + (size_t)n * n * (GM + 1), *hi = mget_((size_t)n * n * n * 8), *ma = mget_((size_t)n * n * 8), *mb = mget_((size_t)n * n * 8), *CC = mget_((size_t)n * n * 8), *E = mget_((size_t)nj * 8); double xe[16], enve[24]; if (!Yt || !Jw || !NY || !hi || !ma || !mb || !CC || !E) return 2; const PL *L = plist(gM, yd); if (!L) return 2;
  f_par(gM, pc, h, env); for (int i = 0; i < n; i++) { f_trunc(cd, gM, X + i * sc, env + (3 + i) * s); xe[i] = env[(3 + i) * s + s - 1]; env[(3 + i) * s + s - 1] = 0; } if (!run2(&J, gM, cd < gM ? cd : gM, env, R, wk, 1, N, hN)) return 2;
  for (int k = 0; k < n * n; k++) { double t_[2 * NMX + 1]; memcpy(t_, Yn + k * sy, sy * 8); t_[sy] = 0; f_trunc(yd, gM, t_, Yt + (size_t)k * s); nor2(gM, Yt + (size_t)k * s, NY + (size_t)k * (GM + 1)); nor2(gM, R + (size_t)jout[k] * s, NJ + (size_t)k * (GM + 1)); }
  for (int j = 0; j < n; j++) for (int v = 0; v < nv; v++) { for (int l = 0; l < 4; l++) q4[l] = 4 * v + l < n ? R + (size_t)jout[j * n + 4 * v + l] * s : zero_; wide(q4, 2 * m, Jw + ((size_t)j * nv + v) * 8 * m); }
  for (int i = 0; i < n; i++) for (int v = 0; v < nv; v++) { for (int j = 0; j < n; j++) { pa_[j] = Yt + (size_t)(i * n + j) * s; pw_[j] = Jw + ((size_t)j * nv + v) * 8 * m; } k_ns(L, m, n, pa_, pw_, wk);
      for (int l = 4 * v; l < n && l < 4 * v + 4; l++) { double q = 0; const double *w = wk + l - 4 * v; for (int t = 0; t < m; t++) { double x = w[4 * t] - (t == 0 && i == l), y = w[4 * (m + t)]; q += sqrt(x * x + y * y); } CC[i * n + l] = q; } }
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) for (int l = 0; l < n; l++) { double a, b; perr(gM, NY + (size_t)(i * n + j) * (GM + 1), NJ + (size_t)(j * n + l) * (GM + 1), hi + (size_t)(i * n + j) * n + l, &a, &b); ma[i * n + j] = a; mb[j * n + l] = b; }
  double r[16], bestr = 0; int have = 0, bok = 0; for (int i = 0; i < n; i++) { r[i] = 3 * A[i]; if (!(r[i] > 1e-300)) r[i] = 1e-300; } for (int i = 0; i < 3; i++) enve[i] = 0;
  for (int it = 0; it < 6; it++) { for (int i = 0; i < n; i++) enve[3 + i] = xe[i] + r[i]; rerr(&J, enve, E); double img[16], rat = -INFINITY; int fin = 1;
    for (int i = 0; i < n; i++) { double q = A[i]; for (int l = 0; l < n; l++) { double e = CC[i * n + l]; for (int j = 0; j < n; j++) { double ea = Yt[(size_t)(i * n + j) * s + s - 1], eb = E[jout[j * n + l]]; e += hi[(size_t)(i * n + j) * n + l] + ma[i * n + j] * eb + mb[j * n + l] * ea + ea * eb; } q += e * r[l]; } img[i] = q; }
    for (int i = 0; i < n; i++) { double q = img[i] / r[i]; if (!isfinite(img[i])) fin = 0; if (q > rat || q != q) rat = q; }
    if (rat != rat) return 3;
    if (!have || rat < bestr) { have = 1; bestr = rat; bok = rat < 1; }
    if (rat < 1) break; if (!fin || rat > 1e6) break; for (int i = 0; i < n; i++) r[i] = img[i] * 1.25; }
  res[0] = bok; res[1] = bestr; return 0; }

 
typedef i128 *CT; static int bad;
#define SZ(g) (4 + 2 * B[g].nm)
#define LIM ((i128)1 << 116)
#define ELIM ((u128)1 << 120)
static inline i128 iab(i128 x) { return x < 0 ? -x : x; }
static inline void zer(int g, CT o) { memset(o, 0, SZ(g) * 16); }
static inline void cpy(int g, CT o, const i128 *x) { memcpy(o, x, SZ(g) * 16); }
static void x_add(int g, const i128 *x, const i128 *y, CT o, int sg) { int n = SZ(g); i128 b0 = x[1] + y[1], b1 = x[3] + y[3], e0 = x[0] + y[0], e1 = x[2] + y[2]; if (b0 >= LIM || b1 >= LIM || (u128)e0 >= ELIM || (u128)e1 >= ELIM) bad = 1;
  if (sg > 0) for (int i = 4; i < n; i++) o[i] = x[i] + y[i]; else for (int i = 4; i < n; i++) o[i] = x[i] - y[i]; o[0] = e0; o[1] = b0; o[2] = e1; o[3] = b1; }
static void x_neg(int g, const i128 *x, CT o) { int n = SZ(g); for (int i = 0; i < 4; i++) o[i] = x[i]; for (int i = 4; i < n; i++) o[i] = -x[i]; }
static inline void spl(const i128 *x, int n, i64 *l, i64 *h) { for (int i = 0; i < n; i++) { i64 a = (i64)((u64)x[i] << 4) >> 4; l[i] = a; h[i] = (i64)((x[i] - a) >> 60); } }
 
static void x_kept(int g, const i64 *xl, const i64 *xh, const i64 *yl, const i64 *yh, i128 *o) {
  const Bas *q = &B[g]; static i128 S0[NMX], S1[NMX], S2[NMX]; int nm = q->nm; memset(S0, 0, nm * 16); memset(S1, 0, nm * 16); memset(S2, 0, nm * 16);
  for (int k = 0; k < q->np; k++) { const RP *p = &q->p[k]; const i64 *yl2 = yl + p->s2, *yh2 = yh + p->s2; int n1 = p->l1 < p->lt ? p->l1 : p->lt;
    for (int i = 0; i < n1; i++) { i64 a = xl[p->s1 + i], b = xh[p->s1 + i]; if (!(a | b)) continue; int m = p->lt - i; if (m > p->l2) m = p->l2; i128 *s0 = S0 + p->st + i, *s1 = S1 + p->st + i, *s2 = S2 + p->st + i;
      if (b) for (int j = 0; j < m; j++) { i64 c = yl2[j], d = yh2[j]; s0[j] += (i128)a * c; s1[j] += (i128)a * d + (i128)b * c; s2[j] += (i128)b * d; }
      else for (int j = 0; j < m; j++) { i64 c = yl2[j], d = yh2[j]; s0[j] += (i128)a * c; s1[j] += (i128)a * d; } } }
  for (int i = 0; i < nm; i++) o[i] = (S2[i] << 56) + ((S1[i] + (S0[i] >> 60)) >> 4); }
static void x_nor(int g, const i128 *c, u128 *N, u128 *s) { const Bas *q = &B[g]; for (int d = 0; d <= g; d++) N[d] = 0; for (int i = 0; i < q->nm; i++) N[q->deg[i]] += (u128)iab(c[i]); u128 t = 0; for (int d = 0; d <= g; d++) t += N[d]; *s = t; }
static u320 x_hi(int g, const u128 *Nx, const u128 *Ny) { u320 s = 0; u128 t = 0; for (int i = 0; i < g; i++) {   t += Ny[g - i]; s += (u320)Nx[i + 1] * t; } return s; }
static void x_mul(int g, const i128 *x, const i128 *y, CT o, int err) {
  int nm = B[g].nm; static i64 L[6][NMX], H[6][NMX]; static i128 T[NMX], K1[NMX], K2[NMX], K3[NMX]; const i128 *a = x + 4, *b = x + 4 + nm, *c = y + 4, *d = y + 4 + nm;
  i128 s1 = x[1] + x[3], s2 = y[1] + y[3]; if (s1 >= LIM || s2 >= LIM) { bad = 1; return; } if ((u320)2 * (u128)s1 * (u128)s2 >= (u320)1 << 159) { bad = 1; return; }
  spl(c, nm, L[0], H[0]); for (int i = 0; i < nm; i++) T[i] = a[i] + b[i]; spl(T, nm, L[1], H[1]); x_kept(g, L[0], H[0], L[1], H[1], K1);
  spl(b, nm, L[2], H[2]); for (int i = 0; i < nm; i++) T[i] = c[i] + d[i]; spl(T, nm, L[3], H[3]); x_kept(g, L[2], H[2], L[3], H[3], K2);
  spl(a, nm, L[4], H[4]); for (int i = 0; i < nm; i++) T[i] = d[i] - c[i]; spl(T, nm, L[5], H[5]); x_kept(g, L[4], H[4], L[5], H[5], K3);
  i128 *r = o + 4, *m = o + 4 + nm; u128 b0 = 0, b1 = 0; u320 er = 0, ei = 0;
  if (err) { u128 Na[GM + 1], Nb[GM + 1], Nc[GM + 1], Nd[GM + 1], na, nb, nc, nd; x_nor(g, a, Na, &na); x_nor(g, b, Nb, &nb); x_nor(g, c, Nc, &nc); x_nor(g, d, Nd, &nd); u128 ae = x[0], be = x[2], ce = y[0], de = y[2];
    er = (u320)na * ce + (u320)nc * ae + (u320)nb * de + (u320)nd * be + (u320)ae * ce + (u320)be * de + x_hi(g, Na, Nc) + x_hi(g, Nb, Nd); ei = (u320)na * de + (u320)nd * ae + (u320)nb * ce + (u320)nc * be + (u320)ae * de + (u320)be * ce + x_hi(g, Na, Nd) + x_hi(g, Nb, Nc);
    er = ((er + (((u320)1 << 64) - 1)) >> 64) + 2 * nm; ei = ((ei + (((u320)1 << 64) - 1)) >> 64) + 2 * nm; if (er >= ELIM || ei >= ELIM) { bad = 1; return; } }
  for (int i = 0; i < nm; i++) { r[i] = K1[i] - K2[i]; m[i] = K1[i] + K3[i]; b0 += (u128)iab(r[i]); b1 += (u128)iab(m[i]); }
  o[0] = (i128)(u128)er; o[1] = b0; o[2] = (i128)(u128)ei; o[3] = b1; }
static void x_cst(int g, i64 kr, i64 ki, CT o) { zer(g, o); o[4] = (i128)kr << 64; o[4 + B[g].nm] = (i128)ki << 64; o[1] = iab(o[4]); o[3] = iab(o[4 + B[g].nm]); if (o[1] >= LIM || o[3] >= LIM) bad = 1; }
static void x_scl(const i128 *c, i128 e, i128 bd, i64 k, int nm, i128 *oc, i128 *oe, i128 *ob) { i64 q = k < 0 ? -k : k; if ((u320)(u128)bd * (u64)q >= (u320)(u128)LIM || (u320)(u128)e * (u64)q >= ELIM) { bad = 1; return; } for (int i = 0; i < nm; i++) oc[i] = c[i] * k; *oe = e * q; *ob = bd * q; }
static void x_kmul(int g, const i128 *x, i64 kr, i64 ki, CT o) { int nm = B[g].nm; const i128 *a = x + 4, *b = x + 4 + nm;
  if (ki == 0) { x_scl(a, x[0], x[1], kr, nm, o + 4, o, o + 1); x_scl(b, x[2], x[3], kr, nm, o + 4 + nm, o + 2, o + 3); return; }
  if (kr == 0) { static i128 T[NMX]; i128 e, d; x_scl(b, x[2], x[3], ki, nm, T, &e, &d); x_scl(a, x[0], x[1], ki, nm, o + 4 + nm, o + 2, o + 3); for (int i = 0; i < nm; i++) o[4 + i] = -T[i]; o[0] = e; o[1] = d; return; }
  bad = 1; }
static void x_cast(int gs, int gd, const i128 *x, CT o) { const Bas *s = &B[gs], *d = &B[gd]; zer(gd, o); i128 e0 = 0, e1 = 0;
  for (int c = 0; c <= gs; c++) for (int r = 0; r <= gs - c; r++) { int q = s->off[r][c], w = r + c > gd ? -1 : d->off[r][c]; for (int i = 0; i <= gs - r - c; i++) { i128 u = x[4 + q + i], v = x[4 + s->nm + q + i]; if (w >= 0 && i + r + c <= gd) { o[4 + w + i] = u; o[4 + d->nm + w + i] = v; } else { e0 += iab(u); e1 += iab(v); } } }
  o[0] = x[0] + e0; o[1] = x[1]; o[2] = x[2] + e1; o[3] = x[3]; if ((u128)o[0] >= ELIM || (u128)o[2] >= ELIM) bad = 1; }
static void x_san(int g, const i128 *x, CT o) { int nm = B[g].nm; i128 b0 = 0, b1 = 0; for (int i = 0; i < nm; i++) { o[4 + i] = x[4 + i]; o[4 + nm + i] = x[4 + nm + i]; b0 += iab(x[4 + i]); b1 += iab(x[4 + nm + i]); } o[0] = 0; o[1] = b0; o[2] = 0; o[3] = b1; if (b0 >= LIM || b1 >= LIM) bad = 1; }
static void x_par(int g, const i128 *pc, const i128 *h, CT env) { int s = SZ(g), u[3] = {0, 0, 0}; if (g >= 1) { u[0] = B[g].off[0][0] + 1; u[1] = B[g].off[1][0]; u[2] = B[g].off[0][1]; } for (int t = 0; t < 3; t++) { CT o = env + t * s; zer(g, o); o[4] = pc[t]; if (g >= 1) { o[4 + u[t]] = h[t]; o[1] = iab(pc[t]) + iab(h[t]); } else { o[0] = iab(h[t]); o[1] = iab(pc[t]); } } }
static i128 x_mag(int g, const i128 *c, i128 e) { int nm = B[g].nm; i128 s = e; for (int i = 0; i < nm; i++) s += iab(c[i]); return s; }

 
typedef struct { int n; const int *op, *a, *b; const i64 *kr, *ki; const int *out; } XP;
static void x_pow(int g, const i128 *A, int m, CT o, CT t, int err) { cpy(g, o, A); for (int i = 0; i < m; i++) { x_mul(g, o, A, t, err); cpy(g, o, t); } }  
static void x_vals(int g, const XP *P, const i128 *env, CT R, CT tmp, int err) { int s = SZ(g);
  for (int k = 0; k < P->n && !bad; k++) { CT r = R + (size_t)k * s; const i128 *x = R + (size_t)P->a[k] * s, *y = R + (size_t)P->b[k] * s;
    switch (P->op[k]) { case 0: cpy(g, r, env + (size_t)P->a[k] * s); break; case 1: x_cst(g, P->kr[k], P->ki[k], r); break; case 2: x_add(g, x, y, r, 1); break; case 3: x_add(g, x, y, r, -1); break; case 4: x_mul(g, x, y, r, err); break;
      case 5: x_neg(g, x, r); break; case 6: x_kmul(g, x, P->kr[k], P->ki[k], r); break; default: { x_pow(g, x, P->b[k] > 2 ? P->b[k] - 2 : 0, tmp, tmp + s, err); x_mul(g, tmp, x, r, err); } } } }
 
static void x_slopes(int g, const XP *P, int k0, int nu, const i128 *env, CT V, CT D, char *has, CT tmp, int err) { int s = SZ(g);
  for (int k = 0; k < P->n && !bad; k++) { CT r = V + (size_t)k * s; int ia = P->a[k], ib = P->b[k]; const i128 *x = V + (size_t)ia * s, *y = V + (size_t)ib * s; char *hk = has + (size_t)k * nu; memset(hk, 0, nu); CT dk = D + (size_t)k * nu * s; const i128 *da = D + (size_t)ia * nu * s, *db = D + (size_t)ib * nu * s; const char *ha = has + (size_t)ia * nu, *hb = has + (size_t)ib * nu;
    switch (P->op[k]) {
      case 0: cpy(g, r, env + (size_t)ia * s); if (ia >= k0 && ia - k0 < nu) { hk[ia - k0] = 1; x_cst(g, 1, 0, dk + (size_t)(ia - k0) * s); } break;
      case 1: x_cst(g, P->kr[k], P->ki[k], r); break;
      case 2: case 3: { int sg = P->op[k] == 2 ? 1 : -1; x_add(g, x, y, r, sg); for (int j = 0; j < nu; j++) { CT o = dk + (size_t)j * s; if (ha[j] && hb[j]) x_add(g, da + (size_t)j * s, db + (size_t)j * s, o, sg); else if (ha[j]) cpy(g, o, da + (size_t)j * s); else if (hb[j]) { if (sg > 0) cpy(g, o, db + (size_t)j * s); else x_neg(g, db + (size_t)j * s, o); } else continue; hk[j] = 1; } } break;
      case 4: x_mul(g, x, y, r, err); for (int j = 0; j < nu; j++) { CT o = dk + (size_t)j * s; if (ha[j] && hb[j]) { x_mul(g, x, db + (size_t)j * s, tmp, err); x_mul(g, da + (size_t)j * s, y, tmp + s, err); x_add(g, tmp, tmp + s, o, 1); } else if (hb[j]) x_mul(g, x, db + (size_t)j * s, o, err); else if (ha[j]) x_mul(g, da + (size_t)j * s, y, o, err); else continue; hk[j] = 1; } break;
      case 5: x_neg(g, x, r); for (int j = 0; j < nu; j++) if (ha[j]) { x_neg(g, da + (size_t)j * s, dk + (size_t)j * s); hk[j] = 1; } break;
      case 6: x_kmul(g, x, P->kr[k], P->ki[k], r); for (int j = 0; j < nu; j++) if (ha[j]) { x_kmul(g, da + (size_t)j * s, P->kr[k], P->ki[k], dk + (size_t)j * s); hk[j] = 1; } break;
      default: { CT q = tmp, mq = tmp + 2 * s; x_pow(g, x, ib > 2 ? ib - 2 : 0, q, tmp + s, err); x_mul(g, q, x, r, err); int any = 0; for (int j = 0; j < nu; j++) any |= ha[j]; if (any) x_kmul(g, q, ib, 0, mq); for (int j = 0; j < nu; j++) if (ha[j]) { x_mul(g, mq, da + (size_t)j * s, dk + (size_t)j * s, err); hk[j] = 1; } } } } }

static i128 *GX, *GY; static int gcd_, gyd_, gn_;  
 
int mk_newton(int n, int np, const int *op, const int *a, const int *b, const i64 *kr, const i64 *ki, const int *out, const i128 *pc, const i128 *h, const i128 *x0, const i128 *y0, int cd, int yd) {
  init(); bad = 0; XP P = {np, op, a, b, kr, ki, out}; int sc = SZ(cd), sy = SZ(yd); int gm = cd > yd ? cd : yd, sm = SZ(gm);
  size_t cap = 16 * ((size_t)np * sm + (size_t)np * n * sy + (size_t)np * sy + (size_t)(n + 3) * sm * 4 + (size_t)6 * n * n * sy + 8 * (size_t)sm + (size_t)n * sc + (size_t)n * n * sm) + (size_t)np * n + (1 << 20); if (!need(cap)) return 1;
  free(GX); free(GY); GX = malloc((size_t)n * sc * 16); GY = malloc((size_t)n * n * sy * 16); gcd_ = cd; gyd_ = yd; gn_ = n; if (!GX || !GY) return 1;
  CT X = mget_((size_t)n * sm * 16), XT = mget_((size_t)(n + 3) * sm * 16), R = mget_((size_t)np * sm * 16), tmp = mget_(4 * (size_t)sm * 16), acc = mget_((size_t)sm * 16), yc = mget_((size_t)n * n * SZ(0) * 16), t2 = mget_((size_t)sm * 16), t3 = mget_((size_t)sm * 16); if (!X || !XT || !R || !tmp || !acc || !yc || !t2 || !t3) return 1;
  int s0 = SZ(0); for (int i = 0; i < n; i++) { CT o = X + (size_t)i * s0; o[0] = o[2] = 0; o[4] = x0[2 * i]; o[5] = x0[2 * i + 1]; o[1] = iab(o[4]); o[3] = iab(o[5]); if (o[1] >= LIM || o[3] >= LIM) return 1; }
  for (int k = 0; k < n * n; k++) { CT o = yc + (size_t)k * s0; o[0] = o[2] = 0; o[4] = y0[2 * k]; o[5] = y0[2 * k + 1]; o[1] = iab(o[4]); o[3] = iab(o[5]); if (o[1] >= LIM || o[3] >= LIM) return 1; }
  for (int g = 1; g <= cd; g++) { int sp = SZ(g - 1), s = SZ(g); x_par(g, pc, h, XT); for (int i = 0; i < n; i++) x_cast(g - 1, g, X + (size_t)i * sp, XT + (size_t)(3 + i) * s); x_vals(g, &P, XT, R, tmp, 0); if (bad) return 1;
    for (int i = 0; i < n; i++) { zer(g, acc); for (int j = 0; j < n; j++) { x_cast(0, g, yc + (size_t)(i * n + j) * s0, t2); x_mul(g, t2, R + (size_t)out[j] * s, t3, 0); x_add(g, acc, t3, acc, 1); } x_add(g, XT + (size_t)(3 + i) * s, acc, X + (size_t)i * s, -1); } if (bad) return 1; }
  if (cd == 0) return 1;
  memcpy(GX, X, (size_t)n * sc * 16);
   
  CT ey = mget_((size_t)(n + 3) * sy * 16), V = mget_((size_t)np * sy * 16), D = mget_((size_t)np * n * sy * 16), Yq = mget_((size_t)n * n * sy * 16), Y1 = mget_((size_t)n * n * sy * 16), Jm = mget_((size_t)n * n * sy * 16), Z = mget_((size_t)n * n * sy * 16); char *has = mget_((size_t)np * n); if (!ey || !V || !D || !Yq || !Y1 || !Jm || !Z || !has) return 1;
  x_par(yd, pc, h, ey); for (int i = 0; i < n; i++) x_cast(cd, yd, X + (size_t)i * sc, ey + (size_t)(3 + i) * sy); x_slopes(yd, &P, 3, n, ey, V, D, has, tmp, 0); if (bad) return 1;
  memcpy(Yq, yc, (size_t)n * n * s0 * 16); int cur = 0, m = 0;
  for (int fuel = 8; fuel > 0 && m < yd; fuel--) { m = 2 * m + 1 < yd ? 2 * m + 1 : yd; int s = SZ(m), sq = SZ(cur);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (has[(size_t)out[i] * n + j]) x_cast(yd, m, D + ((size_t)out[i] * n + j) * sy, Jm + (size_t)(i * n + j) * s);
    for (int k = 0; k < n * n; k++) x_cast(cur, m, Yq + (size_t)k * sq, Y1 + (size_t)k * s);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { zer(m, acc); for (int l = 0; l < n; l++) if (has[(size_t)out[i] * n + l]) { x_mul(m, Jm + (size_t)(i * n + l) * s, Y1 + (size_t)(l * n + j) * s, t3, 0); x_add(m, acc, t3, acc, 1); } x_cst(m, i == j ? 2 : 0, 0, t2); x_add(m, t2, acc, Z + (size_t)(i * n + j) * s, -1); } if (bad) return 1;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { zer(m, acc); for (int l = 0; l < n; l++) { x_mul(m, Y1 + (size_t)(i * n + l) * s, Z + (size_t)(l * n + j) * s, t3, 0); x_add(m, acc, t3, acc, 1); } memcpy(Yq + (size_t)(i * n + j) * s, acc, s * 16); } if (bad) return 1;
    cur = m; }
  if (cur != yd) { if (yd == 0) memcpy(GY, yc, (size_t)n * n * s0 * 16); else return 1; } else memcpy(GY, Yq, (size_t)n * n * sy * 16);
  return bad; }
 
int mk_pack(int g, int w2, int w3, int wb, const i128 *c, unsigned char *o) { init(); int nin = g * w3 + 1; memset(o, 0, (size_t)nin * wb); for (int k = 0; k < nin; k++) o[(size_t)k * wb + wb - 1] = 0x80;
  for (int cc = 0; cc <= g; cc++) for (int r = 0; r <= g - cc; r++) for (int i = 0; i <= g - r - cc; i++) { i128 v = c[B[g].off[r][cc] + i]; unsigned char *q = o + (size_t)(w2 * r + w3 * cc + i) * wb; memcpy(q, &v, 16); unsigned char f = v < 0 ? 0xff : 0; for (int j = 16; j < wb; j++) q[j] = f; q[wb - 1] ^= 0x80; } return 0; }
 
int mk_getX(int i, int p, int w2, int w3, int wb, unsigned char *o, i128 *eb) { int s = SZ(gcd_); const i128 *x = GX + (size_t)i * s; eb[0] = x[2 * p]; eb[1] = x[2 * p + 1]; return mk_pack(gcd_, w2, w3, wb, x + 4 + (p ? B[gcd_].nm : 0), o); }
 
int mk_coreA(int n, int np, const int *op, const int *a, const int *b, const i64 *kr, const i64 *ki, const int *out, const i128 *pc, const i128 *h, int gR, i128 *A) {
  bad = 0; XP P = {np, op, a, b, kr, ki, out}; int s = SZ(gR), sc = SZ(gcd_), sy = SZ(gyd_); size_t cap = 16 * ((size_t)(np + n + 3 + 10) * s + (size_t)n * n * s + (size_t)sc + sy) + (1 << 20); if (!need(cap)) return 1;
  CT env = mget_((size_t)(n + 3) * s * 16), R = mget_((size_t)np * s * 16), tmp = mget_((size_t)4 * s * 16), t = mget_((size_t)(sc > sy ? sc : sy) * 16), y = mget_((size_t)s * 16), m = mget_((size_t)s * 16), acc = mget_((size_t)s * 16); if (!env || !R || !tmp || !t || !y || !m || !acc) return 1;
  x_par(gR, pc, h, env); for (int i = 0; i < n; i++) { x_san(gcd_, GX + (size_t)i * sc, t); x_cast(gcd_, gR, t, env + (size_t)(3 + i) * s); } x_vals(gR, &P, env, R, tmp, 1); if (bad) return 1;
  for (int i = 0; i < n; i++) { zer(gR, acc); for (int j = 0; j < n; j++) { x_san(gyd_, GY + (size_t)(i * n + j) * sy, t); x_cast(gyd_, gR, t, y); x_mul(gR, y, R + (size_t)out[j] * s, m, 1); x_add(gR, acc, m, acc, 1); } A[i] = x_mag(gR, acc + 4, acc[0]); A[n + i] = x_mag(gR, acc + 4 + B[gR].nm, acc[2]); }
  return bad; }
 
int mk_coreM(int n, int np, const int *op, const int *a, const int *b, const i64 *kr, const i64 *ki, const int *out, const i128 *pc, const i128 *h, const i128 *rR, const i128 *rI, int gM, i128 *M) {
  bad = 0; XP P = {np, op, a, b, kr, ki, out}; int s = SZ(gM), sc = SZ(gcd_), sy = SZ(gyd_); size_t cap = 16 * ((size_t)(np + n + 3 + 10) * s + (size_t)np * n * s + (size_t)n * n * s + (size_t)sc + sy) + (size_t)np * n + (1 << 20); if (!need(cap)) return 1;
  CT env = mget_((size_t)(n + 3) * s * 16), V = mget_((size_t)np * s * 16), D = mget_((size_t)np * n * s * 16), tmp = mget_((size_t)4 * s * 16), t = mget_((size_t)(sc > sy ? sc : sy) * 16), YM = mget_((size_t)n * n * s * 16), m = mget_((size_t)s * 16), acc = mget_((size_t)s * 16); char *has = mget_((size_t)np * n); if (!env || !V || !D || !tmp || !t || !YM || !m || !acc || !has) return 1;
  x_par(gM, pc, h, env); for (int i = 0; i < n; i++) { x_san(gcd_, GX + (size_t)i * sc, t); CT o = env + (size_t)(3 + i) * s; x_cast(gcd_, gM, t, o); o[0] += rR[i]; o[2] += rI[i]; if ((u128)o[0] >= ELIM || (u128)o[2] >= ELIM) return 1; }
  x_slopes(gM, &P, 3, n, env, V, D, has, tmp, 1); if (bad) return 1; for (int k = 0; k < n * n; k++) { x_san(gyd_, GY + (size_t)k * sy, t); x_cast(gyd_, gM, t, YM + (size_t)k * s); }
  for (int i = 0; i < n; i++) for (int l = 0; l < n; l++) { x_cst(gM, i == l, 0, acc); for (int j = 0; j < n; j++) if (has[(size_t)out[j] * n + l]) { x_mul(gM, YM + (size_t)(i * n + j) * s, D + ((size_t)out[j] * n + l) * s, m, 1); x_add(gM, acc, m, acc, -1); } M[2 * (i * n + l)] = x_mag(gM, acc + 4, acc[0]); M[2 * (i * n + l) + 1] = x_mag(gM, acc + 4 + B[gM].nm, acc[2]); }
  return bad; }
