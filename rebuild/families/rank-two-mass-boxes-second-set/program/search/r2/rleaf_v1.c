#ifndef RF_LEAF_V2
#define RF_LEAF_V2
#ifdef RF_STANDALONE
#include <stdio.h>
#include "bulkcore_v1.c"
#include "nl_v2.c"
#endif
#include "rf_prog_v1.h"

#define RF_CW 16
#define RF_NW (RF_CW * 4)
static prog RFP[2] = {{7, RFP_N0, 0, 0, 3, (op *)RFP_O0, NULL, {0, 0, 0, 0}, (big *)RFP_K0, 0, NULL},
                      {7, RFP_N1, 0, 0, 3, (op *)RFP_O1, NULL, {0, 0, 0, 0}, (big *)RFP_K1, 0, NULL}};
static __thread reg RFR[192];
static inline void rf_init(void) { if (!ONE.k) { cst_(&ONE, 1, 0, 0); cst_(&TWO, 2, 0, 0); } }
static inline int rf_sgn(int cl, int k) { return k == 0 ? 1 : 1 - 2 * ((cl >> (5 - k)) & 1); }

static inline ubig rf_zg(big x) { return x >= 0 ? (ubig)x * 2 : (ubig)(-x) * 2 - 1; }
static inline big rf_zz(ubig n) { return (n & 1) == 0 ? (big)(n >> 1) : -(big)(n >> 1) - 1; }
static int rf_ks_on = 0;
void rf_set_kshift(int on) { rf_ks_on = on != 0; }
static inline int rf_fit48(big x) { return x >= -((big)1 << 47) && x < ((big)1 << 47); }
static void rf_kfit(big *kap) {
  if (rf_fit48(kap[0]) && rf_fit48(kap[1])) return;
  for (int s = 1; s < 64; s++) { big h = (big)1 << (s - 1), a = (kap[0] + h) >> s, b = (kap[1] + h) >> s;
    if (rf_fit48(a) && rf_fit48(b)) { kap[0] = a * ((big)1 << s); kap[1] = b * ((big)1 << s); return; } } }
static void bw_set(u64 *w, int pos, ubig v, int n) {
  for (int i = 0; i < n; ) { int wi = (pos + i) >> 6, o = (pos + i) & 63, k = 64 - o; if (k > n - i) k = n - i; if (wi >= RF_NW) return;
    u64 part = (u64)(v >> i) & (k == 64 ? ~(u64)0 : (((u64)1 << k) - 1)); w[wi] |= part << o; i += k; } }
static ubig bw_get(const u64 *w, int pos, int n) {
  ubig v = 0; for (int i = 0; i < n; ) { int wi = (pos + i) >> 6, o = (pos + i) & 63, k = 64 - o; if (k > n - i) k = n - i; if (wi >= RF_NW) break;
    u64 part = (w[wi] >> o) & (k == 64 ? ~(u64)0 : (((u64)1 << k) - 1)); v |= (ubig)part << i; i += k; } return v; }
static void bw_copy(u64 *d, int dp, const u64 *s, int sp, int n) { for (int i = 0; i < n; i += 64) { int k = n - i < 64 ? n - i : 64; bw_set(d, dp + i, bw_get(s, sp + i, k), k); } }
static int bw_len(const u64 *w) { for (int i = RF_NW - 1; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]); return 0; }
static int rf_tz(big x) { if (x == 0) return 999; ubig u = (ubig)x; u64 q[4]; memcpy(q, &u, 32); for (int i = 0; i < 4; i++) if (q[i]) return 64 * i + __builtin_ctzll(q[i]); return 999; }

static double rf_marg(const reg *x) { if (x->g >= GX) return 0; i128 a = x->d[5], b = x->d[11]; u128 s = (u128)(a * a) + (u128)(b * b); u128 h = (u128)x->S + x->r; return sqrt((double)s) / (h > 1 ? (double)h : 1.0); }
static int rf_axis(const reg *x) { if (x->g >= GX) return 3; int a = 0; double m = -1; for (int j = 0; j < 5; j++) { double q = hypot((double)x->d[j], (double)x->d[j + 6]); if (q > m) { m = q; a = j; } } return a; }

static void rf_bk7(const u128 *lo, const u128 *hi, big *U) {
  const big F4 = (big)1 << 98; memset(U, 0, 25 * sizeof(big)); U[0] = -97;
  for (int i = 0; i < 3; i++) { U[1 + i] = (big)lo[i] + (big)hi[i]; U[4 + i] = (big)hi[i] - (big)lo[i]; }
  for (int s = 0; s < 2; s++) { big a = (big)hi[3 + 2 * s] - (big)lo[3 + 2 * s], b = (big)hi[4 + 2 * s] - (big)lo[4 + 2 * s];
    U[7 + 9 * s] = (big)lo[3 + 2 * s] + (big)hi[3 + 2 * s] - F4; U[8 + 9 * s] = (big)lo[4 + 2 * s] + (big)hi[4 + 2 * s] - F4; U[15 + 9 * s] = a > b ? a : b; } }

static void rf_cv(int ch, int iv, const reg *w, const reg *v, reg *X2, reg *X3) {
  if (ch == 0) { *X2 = *w; if (iv) inv_(X3, v); else *X3 = *v; return; }
  reg iw, t; inv_(&iw, w);
  if (ch == 1) { if (iv) { inv_(&t, v); mul(X3, w, &t); } else mul(X3, v, &iw); *X2 = iw; }
  else { mul(X2, v, &iw); if (iv) *X3 = *w; else *X3 = iw; } }
static int rf_nmU(const reg *X, ubig *n) {
  if (X->g >= GX) return 0; long sh = (long)X->k + 60 - KB; ubig g = (ubig)X->g;
  if (sh >= 0) { if (sh + bl(X->g) > 250) return 0; *n = (g << sh) + 1; } else *n = (sh <= -200 ? (ubig)0 : g >> -sh) + 1; return 1; }
static int rf_le_sh(ubig n, long a, big r, long b) {
  ubig R = (ubig)r; int ln = blb(n), lr = blb(R);
  if (a > 0) { if (ln + a > 255) return 0; return (n << a) <= R; }
  if (b > 0) { if (lr + b > 255) return 1; return n <= (R << b); }
  return n <= R; }
static int rf_inQ(const reg *X, big cx, big cy, big r, long E) {
  if (r < 0) return 0; reg c, d; cst_(&c, cx, cy, E); add_(&d, X, &c, -1); ubig n; if (!rf_nmU(&d, &n)) return 0;
  long a = -60 - E, b = E + 60; return rf_le_sh(n, a > 0 ? a : 0, r, b > 0 ? b : 0); }

static void rf_runref(int iv, int cl, const big *T, const big *T1, const big *kap) {
  big par[NPAR]; memset(par, 0, sizeof par); for (int i = 0; i < 6; i++) par[P_S01 + i] = rf_sgn(cl, i);
  par[P_R2] = T1[15]; par[P_R3] = T1[24]; par[P_ER] = T1[0]; par[P_KR] = kap[0]; par[P_KI] = kap[1]; forms7(RFR, T, T1); run_(RFP + iv, RFR, par); }
static inline const int (*rf_tests(int iv))[3] { return iv ? RFP_T1 : RFP_T0; }
static inline int rf_nt(int iv) { return iv ? RFP_NT1 : RFP_NT0; }
static inline const int *rf_named(int iv) { return iv ? RFP_G1 : RFP_G0; }
static int rf_check7(int iv, int cl, const big *T, const big *T1, int m2, int m3, const big *kap) {
  rf_runref(iv, cl, T, T1, kap); const int (*t)[3] = rf_tests(iv); int nz = rf_nt(iv) - 3; const int *g = rf_named(iv);
  for (int i = 0; i < nz; i++) if (!test_(RFR + t[i][1], t[i][2])) return 0;
  if ((m2 || m3) && !test_(RFR + g[3], 0)) return 0; if (m2 && !test_(RFR + g[4], 0)) return 0; if (m3 && !test_(RFR + g[5], 0)) return 0; return 1; }
static int rf_refF(int iv, int cl, const big *T, const big *T1, const big *kap) {
  if (!(T1[0] <= T[0] && T1[15] >= 0 && T1[24] >= 0)) return 0; int sh = (int)(T[0] - T1[0]); if (sh > 200) return 0;
  int same2 = 1, same3 = 1; for (int k = 7; k < 16; k++) if (T1[k] != T[k] << sh) same2 = 0; for (int k = 16; k < 25; k++) if (T1[k] != T[k] << sh) same3 = 0;
  int s2 = iv ? RFP_SKIP2_1 : RFP_SKIP2_0, s3 = iv ? RFP_SKIP3_1 : RFP_SKIP3_0; rf_runref(iv, cl, T, T1, kap); const int (*t)[3] = rf_tests(iv);
  for (int i = 0; i < rf_nt(iv); i++) { int q = t[i][0]; if ((q == s2 && same2) || (q == s3 && same3)) continue; if (!test_(RFR + t[i][1], t[i][2])) return 0; } return 1; }

static int rf_model(int cl, int iv, const big *T, cd *wc, cd *vc) {
  int s[6]; for (int i = 0; i < 6; i++) s[i] = rf_sgn(cl, i);
  double sc = p2((int)T[0]), c[3], h[3]; for (int i = 0; i < 3; i++) { c[i] = (double)T[1 + i] * sc; h[i] = (double)T[4 + i] * sc; }
  cd w0 = C((double)T[7] * sc, (double)T[8] * sc), v0 = C((double)T[16] * sc, (double)T[17] * sc), o[2], sl[3][4]; if (cz(v0)) return 0;
  if (!newton(c, s, w0, iv ? rdivc(1, v0) : v0, o)) return 0; cd w1 = o[0], y1 = o[1]; if (iv && cz(y1)) return 0; cd v1 = iv ? rdivc(1, y1) : y1;
  if (cabs_(csub(w1, w0)) > (double)(3 * T[15]) * sc || cabs_(csub(v1, v0)) > (double)(3 * T[24]) * sc) return 0;
  for (int i = 0; i < 3; i++) { double p[3] = {c[0], c[1], c[2]}; cd a[2], b[2]; p[i] = c[i] + h[i]; if (!newton(p, s, w1, y1, a)) return 0; p[i] = c[i] - h[i]; if (!newton(p, s, w1, y1, b)) return 0;
    if (iv) { if (cz(a[1]) || cz(b[1])) return 0; a[1] = rdivc(1, a[1]); b[1] = rdivc(1, b[1]); }
    for (int j = 0; j < 2; j++) { cd x = csub(a[j], b[j]), y = cadd(a[j], b[j]); sl[i][j] = C(x.re / 2, x.im / 2); sl[i][2 + j] = csub(C(y.re / 2, y.im / 2), j ? v1 : w1); } }
  for (int j = 0; j < 2; j++) { cs_ x = {0, 0}, y = {0, 0}; for (int i = 0; i < 3; i++) { csa(&x, sl[i][2 + j].re); csa(&y, sl[i][2 + j].im); } cd b = j ? v1 : w1; (j ? vc : wc)[0] = C(b.re + csv(x) / 2, b.im + csv(y) / 2); }
  for (int i = 0; i < 3; i++) for (int j = 0; j < 2; j++) wc[1 + i + 3 * j] = sl[i][j];
  return 1; }
static int rf_radii(int iv, int cl, const big *T, const big *T1, double q, big *kap, big *r, int *ax) {
  big k0[2] = {(big)1 << 40, 0}; if (!rf_check7(iv, cl, T, T1, 0, 0, k0)) return 0; const int *g = rf_named(iv);
  if (RFR[g[1]].g >= GX || RFR[g[2]].g >= GX || RFR[g[0]].g >= GX) return 0;
  dg t = digs(RFR + g[0]); cs_ s = {0, 0}; for (int j = 0; j < 5; j++) csa(&s, cabs_(t.L[j])); double ad = cabs_(t.c), lo = ad - csv(s) - t.r;
  if (!(lo >= 0.02 * ad) || ad == 0) { *ax = rf_axis(RFR + g[0]); return 0; }
  cd kz = C(t.c.re / ad / lo * 1.001, -t.c.im / ad / lo * 1.001); if (!hint(kz.re * 0x1p40, kap) || !hint(kz.im * 0x1p40, kap + 1)) return 0; double ak = cabs_(kz);
  double x = trunc(upd(RFR + g[1]) * ak * q * 1.01), y = trunc(upd(RFR + g[2]) * ak * q * 1.01); if (!(x < 1e70) || !(y < 1e70)) return 0; r[0] = (big)x + 4; r[1] = (big)y + 4; return 1; }
static int rf_small(int iv, int cl, const big *T, big *T1, big *kap, int *ax) {
  cd W[7], V[7]; if (!rf_model(cl, iv, T, W, V)) { *ax = T[15] >= T[24] ? 3 : 4; return 0; }
  for (int i = 1; i < 7; i++) V[i] = W[i];
  double q = p2(-(int)T[0]); for (int i = 0; i < 7; i++) T1[i] = T[i];
  for (int j = 0; j < 2; j++) { big *t = T1 + 7 + 9 * j; cd ce = j ? V[0] : W[0]; if (!hint(ce.re * q, t) || !hint(ce.im * q, t + 1)) return 0;
    for (int i = 0; i < 3; i++) { cd z = V[1 + i + 3 * j]; if (!hint(z.re * q, t + 2 + i) || !hint(z.im * q, t + 5 + i)) return 0; } t[8] = T[15 + 9 * j]; }
  big r[2]; *ax = 3; if (!rf_radii(iv, cl, T, T1, q, kap, r, ax)) return 0; int m2 = r[0] < T[15], m3 = r[1] < T[24];
  if (!m2) { for (int i = 7; i < 16; i++) T1[i] = T[i]; if (!rf_radii(iv, cl, T, T1, q, kap, r, ax)) return 0; m3 = r[1] < T[24]; }
  if (m2) T1[15] = r[0]; if (m3) T1[24] = r[1]; else for (int i = 16; i < 25; i++) T1[i] = T[i]; if (!m2 && !m3) { *ax = T[15] >= T[24] ? 3 : 4; return 0; }
  const int *g = rf_named(iv);
  for (int it = 0; it < 8; it++) { if (rf_ks_on) rf_kfit(kap); if (rf_check7(iv, cl, T, T1, m2, m3, kap)) return 1; if (!test_(RFR + g[3], 0)) { kap[0] = fl21(kap[0]); kap[1] = fl21(kap[1]); }
    if (m2 && !test_(RFR + g[4], 0)) T1[15] = T1[15] * 6 / 5 + 1; if (m3 && !test_(RFR + g[5], 0)) T1[24] = T1[24] * 6 / 5 + 1; }
  *ax = rf_axis(RFR + g[3]); return 0; }
typedef struct { big T[25], T1[25], kap[2]; int sm, t; } rfblk;
static int rf_refined(int cl, int ch, const big *U, int iv, rfblk *B, int *ax) {
  int mt = 999; for (int k = 1; k < 7; k++) { int z = rf_tz(U[k]); if (z < mt) mt = z; } int top = (int)(-40 - U[0]), t = mt < top ? mt : top; if (t > 255) t = 255; if (t < 0) t = 0;
  long E = (long)U[0] + t; big *T = B->T; memset(T, 0, 25 * sizeof(big)); T[0] = E; for (int k = 1; k < 7; k++) T[k] = U[k] >> t; B->t = t; B->sm = 0;
  int sm = ch == 0 && !iv; if (sm) { big m = ((big)1 << t) - 1; for (int k = 7; k < 25; k++) if (U[k] & m) sm = 0; for (int k = 9; k < 15; k++) if (U[k] || U[k + 9]) sm = 0; }
  if (sm) { for (int k = 7; k < 25; k++) T[k] = U[k] >> t; B->sm = 1; }
  else { reg in[5], X[2]; forms(in, U); rf_cv(ch, iv, in + 3, in + 4, X, X + 1);
    for (int s = 0; s < 2; s++) { const reg *x = X + s; if (x->g >= GX) { *ax = 3 + s; return 0; } dg z = digs(x); double f = p2((int)-E); big cx, cy; if (!hint(z.c.re * f, &cx) || !hint(z.c.im * f, &cy)) return 0;
      reg c, d; cst_(&c, cx, cy, E); add_(&d, x, &c, -1); ubig n; if (!rf_nmU(&d, &n)) { *ax = 3 + s; return 0; }
      long a = -60 - E, b = E + 60; if (a < 0) a = 0; if (b < 0) b = 0; if (blb(n) + a > 250) return 0; ubig A = n << a, rr = b ? ((A + (((ubig)1 << b) - 1)) >> b) : A;
      if (blb(rr) > 200) return 0; T[7 + 9 * s] = cx; T[8 + 9 * s] = cy; T[15 + 9 * s] = (big)rr; } }
  return rf_small(iv, cl, T, B->T1, B->kap, ax); }

static void rf_uT(const reg *U, reg *T, reg *G, reg *Cc) {
  reg cj, t, N; re_(T, U); conj_(&cj, U); mul(&t, U, &cj); re_(&t, &t); inv_(&N, &t); mul(&t, &N, &N); mul(G, T, &t); if (Cc) { mul(&t, T, G); dbl_(&t, &t); add_(Cc, &t, &N, -1); } }
static double rf_mink(int cl, const reg *m, const reg *me, const reg *e, const reg *Z2, const reg *Z3, int *pass, int *ax) {
  int b[5]; for (int k = 0; k < 5; k++) b[k] = cl >> k & 1; reg T2, g02, c02, T3, g03, c03, x, g12, c12, g13, c13, g23, t, u, a, P, Q, M22, M23, M32, M33, D;
  rf_uT(Z2, &T2, &g02, &c02); rf_uT(Z3, &T3, &g03, &c03); add_(&t, Z2, e, -1); rf_uT(&t, &x, &g12, &c12); add_(&t, Z3, e, -1); rf_uT(&t, &x, &g13, &c13); add_(&t, Z2, Z3, -1); rf_uT(&t, &x, &g23, NULL);
  sgf_(&g02, b[4], &g02); sgf_(&c02, b[4], &c02); sgf_(&g03, b[3], &g03); sgf_(&c03, b[3], &c03); sgf_(&g12, b[2], &g12); sgf_(&c12, b[2], &c12); sgf_(&g13, b[1], &g13); sgf_(&c13, b[1], &c13); sgf_(&g23, b[0], &g23);
  add_(&t, &c12, &c02, -1); mul(&t, m + 2, &t); add_(&u, &c13, &c03, -1); add_(&t, &t, &u, 1); add_(&a, &t, me, -1);
  add_(&t, &g12, &g02, -1); mul(&P, m + 2, &t); add_(&Q, &g13, &g03, -1);
  add_(&t, m, m + 2, 1); mul(&t, &t, &g02); mul(&u, m + 1, &g12); add_(&t, &t, &u, 1); add_(&t, &t, &g23, -1); mul(&t, e, &t); mul(&u, &T2, &P); add_(&t, &t, &u, 1); dbl_(&t, &t); add_(&M22, &t, &a, -1);
  add_(&t, &g23, &g03, 1); mul(&t, e, &t); mul(&u, &T2, &Q); add_(&t, &t, &u, 1); dbl_(&M23, &t);
  add_(&t, &g23, &g02, 1); mul(&t, m + 2, &t); mul(&t, e, &t); mul(&u, &T3, &P); add_(&t, &t, &u, 1); dbl_(&M32, &t);
  add_(&t, m, &ONE, 1); mul(&t, &t, &g03); mul(&u, m + 1, &g13); add_(&t, &t, &u, 1); mul(&u, m + 2, &g23); add_(&t, &t, &u, -1); mul(&t, e, &t); mul(&u, &T3, &Q); add_(&t, &t, &u, 1); dbl_(&t, &t); add_(&M33, &t, &a, -1);
  mul(&t, &M22, &M33); mul(&u, &M23, &M32); add_(&D, &t, &u, -1); *pass = test_(&D, 2); if (ax) *ax = rf_axis(&D); return rf_marg(&D); }
static void rf_nq(reg *z, const reg *i) { reg c; conj_(&c, i); mul(z, i, &c); re_(z, z); }
static void rf_dd(reg *z, const reg *Z, const reg *U, const reg *T, const reg *N, const reg *N1, const reg *e) {
  reg n, n1, nn, t, u; rf_nq(&n, Z); rf_nq(&n1, U); mul(&nn, N, N1); dbl_(&t, T); add_(&t, &t, e, -1); mul(&t, T, &t); add_(&u, &n, &n1, 1); mul(&t, &t, &u); mul(&u, &n, &n); add_(&t, &t, &u, -1); mul(&u, &nn, &nn); mul(z, &t, &u); }
static double rf_minkd(int cl, const reg *m, const reg *me1, const reg *e, const reg *Z2, const reg *Z3, int *pass, int *ax) {
  int b[5]; for (int k = 0; k < 5; k++) b[k] = cl >> k & 1; int sa2 = b[4] == b[2], sa3 = b[3] == b[1]; *pass = 0; if (ax) *ax = 3; if (sa2 == sa3) return 0;
  reg U12, U13, i02, i12, i03, i13, i23, N02, N12, N03, N13, N23, T2, T3, g02, g12, g03, g13, g23, c02, c12, c03, c13, c23, X, Y, t, u, d23, D;
  add_(&U12, Z2, e, -1); add_(&U13, Z3, e, -1); inv_(&i02, Z2); inv_(&i12, &U12); inv_(&i03, Z3); inv_(&i13, &U13); add_(&d23, Z2, Z3, -1); inv_(&i23, &d23);
  rf_nq(&N02, &i02); rf_nq(&N12, &i12); rf_nq(&N03, &i03); rf_nq(&N13, &i13); rf_nq(&N23, &i23); re_(&T2, Z2); re_(&T3, Z3);
#define RF_G(z, U_, N_) do { reg r_, s_; re_(&r_, U_); mul(&s_, N_, N_); mul(z, &r_, &s_); } while (0)
  RF_G(&g02, Z2, &N02); sgf_(&g02, b[4], &g02); RF_G(&g12, &U12, &N12); sgf_(&g12, b[2], &g12); RF_G(&g03, Z3, &N03); sgf_(&g03, b[3], &g03); RF_G(&g13, &U13, &N13); sgf_(&g13, b[1], &g13); RF_G(&g23, &d23, &N23); sgf_(&g23, b[0], &g23);
#undef RF_G
  mul(&c02, &i02, &i02); sgf_(&c02, b[4], &c02); mul(&c12, &i12, &i12); sgf_(&c12, b[2], &c12); mul(&c03, &i03, &i03); sgf_(&c03, b[3], &c03); mul(&c13, &i13, &i13); sgf_(&c13, b[1], &c13); mul(&c23, &i23, &i23); sgf_(&c23, b[0], &c23);
  add_(&t, m, m + 2, 1); mul(&t, &t, &g02); mul(&u, m + 1, &g12); add_(&t, &t, &u, 1); add_(&X, &t, &g23, -1);
  add_(&t, m, &ONE, 1); mul(&t, &t, &g03); mul(&u, m + 1, &g13); add_(&t, &t, &u, 1); mul(&u, m + 2, &g23); add_(&Y, &t, &u, -1);
  if (sa2) {
    reg p, al, N22, N32, Q, M23, M33;
    rf_dd(&t, Z2, &U12, &T2, &N02, &N12, e); sgf_(&t, b[4], &t); mul(&p, m + 2, &t);
    add_(&t, m, m + 2, 1); mul(&t, &t, &c02); mul(&u, m + 1, &c12); add_(&t, &t, &u, 1); add_(&t, &c23, &t, -1); add_(&t, &t, &c03, -1); add_(&t, &t, me1, -1); mul(&t, &t, &i02); re_(&al, &t);
    mul(&t, &T2, &p); add_(&t, &X, &t, 1); dbl_(&t, &t); add_(&N22, &t, &al, -1);
    add_(&t, &g23, &g02, 1); mul(&t, m + 2, &t); mul(&u, &T3, &p); add_(&t, &t, &u, 1); dbl_(&N32, &t);
    add_(&Q, &g13, &g03, -1); add_(&t, &g23, &g03, 1); mul(&t, e, &t); mul(&u, &T2, &Q); add_(&t, &t, &u, 1); dbl_(&M23, &t);
    mul(&t, e, &Y); mul(&u, &T3, &Q); add_(&t, &t, &u, 1); dbl_(&t, &t); mul(&u, e, &al); add_(&M33, &t, &u, -1);
    mul(&t, &N22, &M33); mul(&u, &M23, &N32); add_(&D, &t, &u, -1); }
  else {
    reg q, al, N33, N23b, P, M22, M32;
    rf_dd(&t, Z3, &U13, &T3, &N03, &N13, e); sgf_(&q, b[3], &t);
    add_(&t, m, &ONE, 1); mul(&t, &t, &c03); mul(&u, m + 1, &c13); add_(&t, &t, &u, 1); mul(&u, m + 2, &c23); add_(&t, &t, &u, 1); mul(&u, m + 2, &c02); add_(&t, &t, &u, 1); add_(&t, &t, me1, 1); neg_(&t, &t); mul(&t, &t, &i03); re_(&al, &t);
    mul(&t, &T3, &q); add_(&t, &Y, &t, 1); dbl_(&t, &t); add_(&N33, &t, &al, -1);
    add_(&t, &g23, &g03, 1); mul(&u, &T2, &q); add_(&t, &t, &u, 1); dbl_(&N23b, &t);
    add_(&t, &g12, &g02, -1); mul(&P, m + 2, &t); mul(&t, e, &X); mul(&u, &T2, &P); add_(&t, &t, &u, 1); dbl_(&t, &t); mul(&u, e, &al); add_(&M22, &t, &u, -1);
    add_(&t, &g23, &g02, 1); mul(&t, m + 2, &t); mul(&t, e, &t); mul(&u, &T3, &P); add_(&t, &t, &u, 1); dbl_(&M32, &t);
    mul(&t, &M22, &N33); mul(&u, &N23b, &M32); add_(&D, &t, &u, -1); }
  *pass = test_(&D, 2); if (ax) *ax = rf_axis(&D); return rf_marg(&D); }

static const int RF_PRS[28][2] = {{0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},{1,6},{1,7},{2,3},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}};
static int rf_roots(const reg *in, const nlg *G, const big *li, int le, reg *c3, reg *y, reg *P, double *mg, int *ax) {
  reg w[4], Lc, s, t; for (int k = 0; k < 4; k++) { cst_(&Lc, li[2 * k], li[2 * k + 1], le); mul(&t, &Lc, &Lc); mul(&t, &t, G->q + k); side_(&s, &t);
    if (!test_(&s, 0)) { if (mg) *mg = .02 * rf_marg(&t); if (ax) *ax = rf_axis(&t); return 0; } csqrt_(&s, &t); inv_(&t, &s); mul(w + k, &Lc, &t); }
  for (int k = 0; k < 4; k++) { mul(&t, w + k, w + k); mul(c3 + k, &t, w + k); } for (int k = 0; k < 3; k++) mul(y + k, in + k, w + k); y[3] = w[3];
  reg a, b, c, d; add_(&a, y, y + 1, 1); add_(&b, y, y + 1, -1); add_(&c, y + 2, y + 3, 1); add_(&d, y + 2, y + 3, -1);
  add_(P, &a, &c, 1); add_(P + 1, &a, &d, 1); add_(P + 2, &a, &d, -1); add_(P + 3, &a, &c, -1); add_(P + 4, &b, &c, 1); add_(P + 5, &b, &d, 1); add_(P + 6, &b, &d, -1); add_(P + 7, &b, &c, -1); return 1; }
static void rf_t1(reg *z, const reg *P, int i, int j) { reg cj, t; conj_(&cj, P + j); mul(&t, P + i, &cj); re_(z, &t); }
static int rf_F(const reg *in, const nlg *G, int e1, i64 R1[4][4][2], int e2, i64 R2[4][4][2], reg *F) {
  reg H1[4][4], H2[4][4], X[3][3], Y[3][3], D[3][3], t; if (!nl_mats(in, G, H1, H2) || !nl_pre(e1, R1, H1, X) || !nl_pre(e2, R2, H2, Y)) return 0;
  for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { add_(&t, &X[a][b], &Y[a][b], -1); mul(&D[a][b], in + a, &t); }
  F[0] = D[0][0]; add_(F + 1, &D[0][1], &D[1][0], 1); add_(F + 2, &D[0][2], &D[2][0], 1); F[3] = D[1][1]; add_(F + 4, &D[1][2], &D[2][1], 1); F[5] = D[2][2]; return 1; }
static int rf_bsolve(int cl, const reg *in, u64 *w, double *mg, int *ax) {
  int done = 0, le = 0, W = 0; big li[8]; reg c3[4], y[4], P[8]; uint32_t mask = 0; *mg = 0; *ax = 3;
  for (int kind = 0; kind < 2; kind++) {
    nlg G; nl_geo(cl, kind, in, &G);
    if (!done) {
      cd lf[4]; double mx = 0; for (int k = 0; k < 4; k++) { if (G.q[k].g >= GX) return 0; double q = p2(G.q[k].k - KB); cd z = C((double)G.q[k].d[5] * q, (double)G.q[k].d[11] * q); if (cz(z)) return 0; lf[k] = rdivc(1, csqrtd(z)); if (fabs(lf[k].re) > mx) mx = fabs(lf[k].re); if (fabs(lf[k].im) > mx) mx = fabs(lf[k].im); }
      if (!isfinite(mx) || mx <= 0) return 0; int x; frexp(mx, &x); le = x - 24 + 1; if (le > 0) le = 0;
      for (int k = 0; k < 4; k++) { double a = rint(ldexp(lf[k].re, -le)), b = rint(ldexp(lf[k].im, -le)); if (!(fabs(a) < 1e30) || !(fabs(b) < 1e30)) return 0; li[2 * k] = (big)a; li[2 * k + 1] = (big)b; }
      if (!rf_roots(in, &G, li, le, c3, y, P, mg, ax)) return 0;
      for (int p = 0; p < 28; p++) { reg s; rf_t1(&s, P, RF_PRS[p][0], RF_PRS[p][1]); if (rf_marg(&s) > 1 && test_(&s, 2)) mask |= 1u << p; }
      done = 1; for (int k = 0; k < 8; k++) { int n = blb(rf_zg(li[k])); if (n > W) W = n; }
      memset(w, 0, RF_NW * 8); bw_set(w, 8, mask, 32); bw_set(w, 40, (ubig)(-le), 16); bw_set(w, 56, (ubig)W, 8); for (int k = 0; k < 8; k++) bw_set(w, 64 + k * W, rf_zg(li[k]), W);
      if (mask == (1u << 28) - 1) { *mg = 9e9; return 64 + 8 * W; } }
    reg H1[4][4], H2[4][4], F[6], s; cd I1[4][4], I2[4][4]; i64 R1[4][4][2], R2[4][4][2]; int e1, e2;
    if (!nl_mats(in, &G, H1, H2) || !nl_inv4(H1, I1) || !nl_inv4(H2, I2) || !nl_quant(I1, 18, R1, &e1) || !nl_quant(I2, 18, R2, &e2) || !rf_F(in, &G, e1, R1, e2, R2, F)) continue;
    double g = 9e9; int ok = 1, wb = 3; for (int p = 0; p < 28; p++) if (!(mask >> p & 1)) { nl_gt(&s, F, c3, y, RF_PRS[p][0], RF_PRS[p][1]); double m = rf_marg(&s); if (m < g) { g = m; wb = rf_axis(&s); } ok &= m > 1 && test_(&s, 2); }
    if (g > *mg) { *mg = g; *ax = wb; }
    if (ok) { int wr = 0; for (int r = 0; r < 2; r++) for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int c = 0; c < 2; c++) { int n = blb(rf_zg((r ? R2 : R1)[i][j][c])); if (n > wr) wr = n; }
      int o = 64 + 8 * W; bw_set(w, 0, (ubig)kind, 8); bw_set(w, o, (ubig)wr, 8); bw_set(w, o + 8, (ubig)e1, 8); bw_set(w, o + 16, (ubig)e2, 8); int k = 0;
      for (int r = 0; r < 2; r++) for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int c = 0; c < 2; c++, k++) bw_set(w, o + 24 + k * wr, rf_zg((r ? R2 : R1)[i][j][c]), wr);
      return o + 24 + 64 * wr; } }
  return 0; }
static int rf_bcheck(int cl, const reg *in, const u64 *w, int p0) {
  int flag = (int)bw_get(w, p0, 8), W = (int)bw_get(w, p0 + 56, 8), e = -(int)bw_get(w, p0 + 40, 16); uint32_t mask = (uint32_t)bw_get(w, p0 + 8, 32); big li[8];
  for (int k = 0; k < 8; k++) li[k] = rf_zz(bw_get(w, p0 + 64 + k * W, W));
  nlg G; nl_geo(cl, flag & 1, in, &G); reg c3[4], y[4], P[8], F[6], s; if (!rf_roots(in, &G, li, e, c3, y, P, NULL, NULL)) return 0; int haveF = 0;
  for (int p = 0; p < 28; p++) {
    if (mask >> p & 1) { rf_t1(&s, P, RF_PRS[p][0], RF_PRS[p][1]); if (!test_(&s, 2)) return 0; continue; }
    if (!haveF) { int q0 = p0 + 64 + 8 * W, wr = (int)bw_get(w, q0, 8), e1 = (int)bw_get(w, q0 + 8, 8), e2 = (int)bw_get(w, q0 + 16, 8); if (wr > 62) return 0; i64 R[2][4][4][2]; int k = 0;
      for (int r = 0; r < 2; r++) for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int c = 0; c < 2; c++, k++) R[r][i][j][c] = (i64)rf_zz(bw_get(w, q0 + 24 + k * wr, wr));
      if (!rf_F(in, &G, e1, R[0], e2, R[1], F)) return 0; haveF = 1; }
    nl_gt(&s, F, c3, y, RF_PRS[p][0], RF_PRS[p][1]); if (!test_(&s, 2)) return 0; }
  return 1; }

static void rf_k3in(const big *T1, int iv, reg *in) { forms(in, T1); if (iv) { reg t; inv_(&t, in + 4); in[4] = t; } }
static int rf_k3(int cl, int kd, const big *T1, int iv, const u64 *w, int p0) {
  reg in[5], s; rf_k3in(T1, iv, in); int pass = 0;
  if (kd == 0) { add_(&s, in, in + 1, 1); rf_mink(cl, in, &s, &ONE, in + 3, in + 4, &pass, NULL); return pass; }
  if (kd == 1) { rf_minkd(cl, in, in + 1, &ONE, in + 3, in + 4, &pass, NULL); return pass; }
  if (kd == 2) return rf_bcheck(cl, in, w, p0);
  return 0; }

static int rf_pack(const rfblk *B, int iv, const u64 *c2, int c2n, u64 *w) {
  big n[24]; n[0] = B->T[7]; n[1] = B->T[8]; n[2] = B->T[15]; n[3] = B->T[16]; n[4] = B->T[17]; n[5] = B->T[24]; for (int i = 0; i < 18; i++) n[6 + i] = B->T1[7 + i];
  int W = 1; for (int i = 0; i < 24; i++) { if (n[i] > ((big)1 << 250) || n[i] < -((big)1 << 250)) return 0; int b = blb(rf_zg(n[i])); if (b > W) W = b; }
  int s = -1; for (int q = 0; q < (rf_ks_on ? 64 : 1) && s < 0; q++) if (rf_tz(B->kap[0]) >= q && rf_tz(B->kap[1]) >= q && rf_fit48(B->kap[0] >> q) && rf_fit48(B->kap[1] >> q)) s = q;
  if (W > 255 || s < 0 || 120 + 24 * W + c2n > RF_NW * 64) return 0;
  memset(w, 0, RF_NW * 8); bw_set(w, 0, (ubig)W, 8); bw_set(w, 8, (ubig)B->t, 8); bw_set(w, 16, (ubig)iv, 1); bw_set(w, 17, (ubig)B->sm, 1); bw_set(w, 18, (ubig)s, 6);
  bw_set(w, 24, rf_zg(B->kap[0] >> s), 48); bw_set(w, 72, rf_zg(B->kap[1] >> s), 48);
  for (int i = 0; i < 24; i++) bw_set(w, 120 + i * W, rf_zg(n[i]), W); if (c2n) bw_copy(w, 120 + 24 * W, c2, 0, c2n); return 1; }
static ubig rf_ab(big x) { return x < 0 ? (ubig)(-x) : (ubig)x; }
static int rf_gp(big c1, big c, big a0, big a1, big a2, big R, big r) { return rf_ab(a0) + rf_ab(a1) + rf_ab(a2) + rf_ab(R) + rf_ab(r) < rf_ab(c1 - c); }
static int rf_miss(const big *T, const big *T1) { return rf_gp(T1[7], T[7], T1[9], T1[10], T1[11], T1[15], T[15]) || rf_gp(T1[8], T[8], T1[12], T1[13], T1[14], T1[15], T[15]) || rf_gp(T1[16], T[16], T1[18], T1[19], T1[20], T1[24], T[24]) || rf_gp(T1[17], T[17], T1[21], T1[22], T1[23], T1[24], T[24]); }
static int RFX = 1; static __thread int RFMISS = 0;
static int rf_judge(int cl, int ch, int kd, const u64 *w, const big *U) {
  if (kd < 4 || kd > 6) return 0; int W = (int)bw_get(w, 0, 8), t = (int)bw_get(w, 8, 8), iv = (int)bw_get(w, 16, 1), sm = (int)bw_get(w, 17, 1); big n[24], kap[2], T[25], T1[25];
  if (W > 200) return 0;
  if (W == 0) for (int i = 0; i < 24; i++) n[i] = 0; else for (int i = 0; i < 24; i++) n[i] = rf_zz(bw_get(w, 120 + i * W, W));
  int ks = (int)bw_get(w, 18, 6); kap[0] = rf_zz(bw_get(w, 24, 48)) * ((big)1 << ks); kap[1] = rf_zz(bw_get(w, 72, 48)) * ((big)1 << ks);
  for (int k = 1; k < 7; k++) if (U[k] < 0 || (U[k] >> t) << t != U[k]) return 0;
  memset(T, 0, sizeof T); T[0] = U[0] + t; for (int k = 1; k < 7; k++) T[k] = U[k] >> t; memcpy(T1, T, sizeof T);
  T[7] = n[0]; T[8] = n[1]; T[15] = n[2]; T[16] = n[3]; T[17] = n[4]; T[24] = n[5]; for (int i = 0; i < 18; i++) T1[7 + i] = n[6 + i]; long E = (long)T[0];
  if (sm) { if (ch || iv) return 0; static const int K6[6] = {7, 8, 15, 16, 17, 24}; for (int i = 0; i < 6; i++) { big x = T[K6[i]]; if (x > ((big)1 << 200) || x < -((big)1 << 200) || x * ((big)1 << t) != U[K6[i]]) return 0; }
    for (int k = 9; k < 15; k++) if (U[k] || U[k + 9]) return 0; }
  else { reg in[5], X[2]; forms(in, U); rf_cv(ch, iv, in + 3, in + 4, X, X + 1); if (!rf_inQ(X, T[7], T[8], T[15], E) || !rf_inQ(X + 1, T[16], T[17], T[24], E)) return 0; }
  if (!rf_refF(iv, cl, T, T1, kap)) return 0; if (RFX && rf_miss(T, T1)) { RFMISS = 1; return 1; } return rf_k3(cl, kd - 4, T1, iv, w, 120 + 24 * W); }
static void rf_tolimbs(const u64 *w, big *C) { memcpy(C, w, RF_NW * 8); }
static void rf_fromlimbs(const big *C, u64 *w) { memcpy(w, C, RF_NW * 8); }

int rf_try(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, int *kd, double *mg, int *ax, big *C) {
  ensure(); rf_init(); *kd = 0; *mg = 0; *ax = 3; for (int i = 0; i < 3; i++) if (!(lo[i] < hi[i])) return 0;
  big U[25]; rf_bk7(lo, hi, U); double best = -1; int bax = 3; static __thread u64 w[RF_NW], c2[RF_NW];
  for (int iv = 0; iv < 2; iv++) {
    rfblk B; int a = 3; if (!rf_refined(cl, ch, U, iv, &B, &a)) { if (best < 0) { best = 0; bax = a; } continue; }
    RFMISS = 0; if (RFX && rf_miss(B.T, B.T1) && rf_pack(&B, iv, c2, 0, w) && rf_judge(cl, ch, 4, w, U)) { *kd = 4; *mg = 9; *ax = 3; rf_tolimbs(w, C); return 2; }
    reg in[5], s; rf_k3in(B.T1, iv, in);
    for (int k = 0; k < 3; k++) {
      int pass = 0, c2n = 0, xa = 3; double m = 0;
      if (k == 0) { add_(&s, in, in + 1, 1); m = rf_mink(cl, in, &s, &ONE, in + 3, in + 4, &pass, &xa); }
      else if (k == 1) m = rf_minkd(cl, in, in + 1, &ONE, in + 3, in + 4, &pass, &xa);
      else { c2n = rf_bsolve(cl, in, c2, &m, &xa); pass = c2n > 0; }
      if (m > best) { best = m; bax = xa; }
      if (!pass || !rf_pack(&B, iv, c2, c2n, w)) continue;
      if (rf_judge(cl, ch, 4 + k, w, U)) { *kd = 4 + k; *mg = m > 1 ? m : 1; *ax = xa; rf_tolimbs(w, C); return 1; } } }
  *mg = best > 0 ? best : 0; *ax = bax; return 0; }
int rf_check(int cl, int ch, int kd, const big *C, const unsigned __int128 *lo, const unsigned __int128 *hi) {
  ensure(); rf_init(); for (int i = 0; i < 3; i++) if (!(lo[i] < hi[i])) return 0; big U[25]; rf_bk7(lo, hi, U); static __thread u64 w[RF_NW]; rf_fromlimbs(C, w); return rf_judge(cl, ch, kd, w, U); }
int rf_try64(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, int *kd, double *mg, int *ax, big *C) {
  unsigned __int128 a[7], b[7]; for (int i = 0; i < 7; i++) { a[i] = lo[i] << 32; b[i] = hi[i] << 32; } return rf_try(cl, ch, a, b, kd, mg, ax, C); }
int rf_check64(int cl, int ch, int kd, const big *C, const unsigned __int128 *lo, const unsigned __int128 *hi) {
  unsigned __int128 a[7], b[7]; for (int i = 0; i < 7; i++) { a[i] = lo[i] << 32; b[i] = hi[i] << 32; } return rf_check(cl, ch, kd, C, a, b); }
int rf_hex(const big *C, char *out, int n) {
  u64 w[RF_NW]; rf_fromlimbs(C, w); int nb = bw_len(w), nd = nb ? (nb + 3) / 4 : 1; if (n < nd + 3) { if (n > 0) out[0] = 0; return -1; }
  out[0] = '0'; out[1] = 'x'; for (int i = 0; i < nd; i++) { int d = nd - 1 - i, v = (int)((w[d >> 4] >> ((d & 15) * 4)) & 15); out[2 + i] = "0123456789abcdef"[v]; } out[2 + nd] = 0; return nb; }
int rf_parse(const char *s, big *C) {
  u64 w[RF_NW]; memset(w, 0, sizeof w); if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2; int n = (int)strlen(s); if (4 * n > RF_NW * 64) return 0;
  for (int i = 0; i < n; i++) { int c = s[n - 1 - i], v = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : -1; if (v < 0) return 0; w[i >> 4] |= (u64)v << ((i & 15) * 4); }
  rf_tolimbs(w, C); return 1; }
#endif
