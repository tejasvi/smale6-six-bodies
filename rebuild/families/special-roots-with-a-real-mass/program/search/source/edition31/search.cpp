#ifndef NDR
#define NDR NDR   // number of directions of the half plane tests (2026-12-24: 384 closes sides that stay open at every box size); column ND= in the rows
// 2026-12-24 (rtk15): the sign number as in U0AN.G.sgV: r2 a2 | r3 a3 | a2 / a3 (r2, r3 are no weights in the corner charts)
// 2026-12-24 (rtk13): option rsv (the earlier reserve): every lower bound of a term minus rsv x its size, so that a sign test near 0 also holds with the kernel's enclosures
#endif
#include <array>
#include <vector>
#include <string>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <atomic>
// 2026-12-23: patch_unit_v3.py (option per = 0, 1, 2, see there). COUNTING ONLY.
// engine.cpp (2026-12-23): search for hD's kill node: boxes, axes, formula flags, root hints, segments.
// engine CHARTS SIDES OUT [key=value ..]     (threads by OMP_NUM_THREADS)
static thread_local double MGH = 1; static double MGN = 1, MGQ = 1, MGDZ = 1;      // MGDZ (option mgd): margin of the mass boxes alone
#include <memory>
#ifndef NDR
#define NDR 48
#endif
#include "node_prog.h"
#include "prog2k.h"
#include "prog3k.h"
#include <complex>
#include <map>
#include <unordered_map>
#include "uk_env.h"
#include <fstream>
#include <sstream>
#include <iostream>
#include <chrono>
#ifdef _OPENMP
#include <omp.h>
#endif
typedef std::complex<double> cd;
thread_local Box *BB; thread_local FILE *DBG = nullptr; thread_local int RCP = 0;
static const D S80 = 1208925819614629174706176.0;
struct Opt { int cen = 2; D cap2 = 3; int gv = 0, mrk = 0, rd = 0, sq = 0, trs = 0, rk = 0, rkd = 4, kwn = 1, xiv = 0, xsh = 0, xsv = 0; D xsm = 1. / 64, xan = 0, xvw = 1, ycl = 2; int xcp = 0; D sqe = 2e-4, mgl = 1.25, mgh = 1.25, mgf = 1.25, mgw = 1.5; D lvp = 0; D rsv = 0; int uni = 0, uk = 0; D ukm = .95; int mir = 1, r4 = 1, nit = 12, per = 0; int tube = 3, m8 = 1, own8 = 1, fea = 500, bud = 400, dep = 16, rcp = 0, verb = 0, dirs = NDR; D cap = 1.4, mar = 1e-6; int tree = 1; int prog = 1; int eps = 1; int nd = 12; int mass = 1; int fw = 0; int shift = 1; int ph1 = 1; int sc = 1; int slo = 0; int dir = 0; int drop = 0; int rmin = 3; int siz = 0; int hv = 0; int aff = 0; D crat = .5; int cmax = 3; int ali = 0; D alm = 3; D prP = .4; int inr = 0; int rdep = 12; int tri = 1; D frt = 1; D hvy = 0; int rfd = 3; D hvp = 0; int efb = 1; D ocr = 0; D prz = .15; int sw = 0, yown = 0, pp = 0, pdep = 6, pbud = 40000; D prt = .23, prm = .08, prp = .8; int geo = 1; int part = 1; int crit = 1; int mlf = 1; int cutl = 1; int tau1 = 1; int e2 = 1; int zr = 1; int spv = 1; int y1f = 1; int bal = 6; int r5f = 1; int uel = 1; int laf = 1; int rl = 0; int cc = 1;  D top = .85; int fcm = 1, fmm = 1; } O;
struct Nd { char o; int a, b; D x, y; };
struct Dag { std::vector<Nd> n; std::vector<int> out; };
struct Chart { std::string tag; const uk::Chart *ukp = nullptr; int ukr = 0; bool z3 = false; bool half = false; int cls, eU, A0, nA, wo, kp, E0, nE, S0, S1, nS, D1, D2, D3; Dag P, F; };
struct Cert { int nu, m; D pc[3], hh[3], P[11][2][35], er[11][2]; };
struct Side { const Cert *q = nullptr; std::string kt, tag; int s, leaf; const Chart *c; D pc[3], h[3], cR[6], cI[6], rR[6], rI[6], V[12][3], lo[3], hi[3]; };

// ---------- order-3 polynomials, normalized coordinates, complex coefficients, one remainder
static int N3 = 0, DG[20], M3a[84], M3b[84], M3c[84], nM3 = 0; static int IX3[4][4][4];
static void init3() {
  std::vector<std::array<int, 3>> m; for (int d = 0; d <= 3; d++) for (int a = 0; a <= d; a++) for (int b = 0; a + b <= d; b++) m.push_back({d - a - b, b, a});
  // order: degree, then as (0), (x y z), (xx xy xz yy yz zz), cubic
  std::vector<std::vector<int>> L; for (int d = 0; d <= 3; d++) { if (d == 0) L.push_back({}); if (d == 1) for (int a = 0; a < 3; a++) L.push_back({a}); if (d == 2) for (int a = 0; a < 3; a++) for (int b = a; b < 3; b++) L.push_back({a, b}); if (d == 3) for (int a = 0; a < 3; a++) for (int b = a; b < 3; b++) for (int c = b; c < 3; c++) L.push_back({a, b, c}); }
  auto key = [](const std::vector<int> &v) { int e[3] = {0, 0, 0}; for (int x : v) e[x]++; return std::array<int, 3>{e[0], e[1], e[2]}; };
  memset(IX3, -1, sizeof IX3); N3 = L.size(); for (int i = 0; i < N3; i++) { auto k = key(L[i]); IX3[k[0]][k[1]][k[2]] = i; DG[i] = L[i].size(); }
  for (int i = 0; i < N3; i++) for (int j = 0; j < N3; j++) if (DG[i] + DG[j] <= 3) { auto a = key(L[i]), b = key(L[j]); M3a[nM3] = i; M3b[nM3] = j; M3c[nM3] = IX3[a[0] + b[0]][a[1] + b[1]][a[2] + b[2]]; nM3++; }
}
struct T3 { D x[20], y[20], e; };
static inline T3 tcst(D a, D b) { T3 r; memset(&r, 0, sizeof r); r.x[0] = a; r.y[0] = b; return r; }
static inline void tps(const T3 &a, D *p) { p[0] = p[1] = p[2] = p[3] = 0; for (int i = 0; i < 20; i++) p[DG[i]] += hypot(a.x[i], a.y[i]); }
static T3 tmul(const T3 &a, const T3 &b) {
  T3 r; D rx[20] = {0}, ry[20] = {0};
  for (int k = 0; k < nM3; k++) { int i = M3a[k], j = M3b[k], c = M3c[k]; rx[c] += a.x[i] * b.x[j] - a.y[i] * b.y[j]; ry[c] += a.x[i] * b.y[j] + a.y[i] * b.x[j]; }
  memcpy(r.x, rx, sizeof rx); memcpy(r.y, ry, sizeof ry);
  D p[4], q[4]; tps(a, p); tps(b, q); D sp = p[0] + p[1] + p[2] + p[3], sq = q[0] + q[1] + q[2] + q[3];
  r.e = p[1] * q[3] + p[2] * (q[2] + q[3]) + p[3] * (q[1] + q[2] + q[3]) + sp * b.e + sq * a.e + a.e * b.e + 1e-15 * sp * sq; return r;
}
static T3 tadd(const T3 &a, const T3 &b, D s = 1) { T3 r; for (int i = 0; i < 20; i++) { r.x[i] = a.x[i] + s * b.x[i]; r.y[i] = a.y[i] + s * b.y[i]; } r.e = a.e + b.e; return r; }
static void teval(const Dag &d, const T3 *env, std::vector<T3> &v) {
  v.resize(d.n.size()); for (size_t i = 0; i < d.n.size(); i++) { const Nd &n = d.n[i]; switch (n.o) {
    case 'c': v[i] = tcst(n.x, n.y); break; case 'v': v[i] = env[n.a]; break; case 'a': v[i] = tadd(v[n.a], v[n.b]); break; case 's': v[i] = tadd(v[n.a], v[n.b], -1); break;
    case 'n': v[i] = tadd(tcst(0, 0), v[n.a], -1); break; default: v[i] = tmul(v[n.a], v[n.b]); } }
}
static void geval(const Dag &d, const G *env, std::vector<G> &v) {
  v.resize(d.n.size()); for (size_t i = 0; i < d.n.size(); i++) { const Nd &n = d.n[i]; switch (n.o) {
    case 'c': v[i] = gcst(n.x, n.y); break; case 'v': v[i] = env[n.a]; break; case 'a': v[i] = gadd(v[n.a], v[n.b]); break; case 's': v[i] = gsub(v[n.a], v[n.b]); break;
    case 'n': v[i] = gneg(v[n.a]); break; default: v[i] = gmul(v[n.a], v[n.b]); } }
}
// value and the six derivatives at a point
static void ceval(const Dag &d, const cd *z, cd F[6], cd J[6][6]) {
  static thread_local std::vector<std::array<cd, 7>> v; v.resize(d.n.size());
  for (size_t i = 0; i < d.n.size(); i++) { const Nd &n = d.n[i]; auto &r = v[i]; switch (n.o) {
    case 'c': r.fill(0); r[0] = cd(n.x, n.y); break; case 'v': r.fill(0); r[0] = z[n.a]; if (n.a >= 3) r[n.a - 2] = 1; break;
    case 'a': for (int k = 0; k < 7; k++) r[k] = v[n.a][k] + v[n.b][k]; break; case 's': for (int k = 0; k < 7; k++) r[k] = v[n.a][k] - v[n.b][k]; break; case 'n': for (int k = 0; k < 7; k++) r[k] = -v[n.a][k]; break;
    default: { cd a = v[n.a][0], b = v[n.b][0]; std::array<cd, 7> t; t[0] = a * b; for (int k = 1; k < 7; k++) t[k] = a * v[n.b][k] + b * v[n.a][k]; r = t; } } }
  for (int i = 0; i < 6; i++) { F[i] = v[d.out[i]][0]; for (int k = 0; k < 6; k++) J[i][k] = v[d.out[i]][k + 1]; }
}
template <class T> static bool solve6(T A[6][6], T B[6][6], int m) {                    // A X = B (m columns), result in B
  for (int c = 0; c < 6; c++) { int p = c; for (int i = c + 1; i < 6; i++) if (std::abs(A[i][c]) > std::abs(A[p][c])) p = i; if (!(std::abs(A[p][c]) > 1e-300)) return false;
    if (p != c) for (int k = 0; k < 6; k++) { std::swap(A[p][k], A[c][k]); } if (p != c) for (int k = 0; k < m; k++) std::swap(B[p][k], B[c][k]);
    for (int i = 0; i < 6; i++) if (i != c) { T f = A[i][c] / A[c][c]; if (f == T(0)) continue; for (int k = c; k < 6; k++) A[i][k] -= f * A[c][k]; for (int k = 0; k < m; k++) B[i][k] -= f * B[c][k]; } }
  for (int i = 0; i < 6; i++) for (int k = 0; k < m; k++) B[i][k] /= A[i][i]; return true;
}
// ---------- per leaf
struct T7;
struct LeafS { D c[3], h[3], g[6]; cd z0[6], Y[6][6]; T3 co[6]; D M[6][6], R[6][6]; bool nw, mok; D rm; const T7 *t7 = nullptr; cd lin[6][3], cen[6]; };   // co: Taylor polynomials of degree 2 around c, normalized by h;  R = M (1 - M)^-1
// ---------- slope matrix M = |1 - Y F'| over the leaf's own tube on ANY part [lo, hi] of the leaf (same formulas as before, there: the whole leaf only), R = M (1 - M)^-1; true when R exists and is >= 0
#include "slopes9.inc"
#include "slopes8.inc"
static bool slopes(const Side &S, const LeafS &L, const D *lo, const D *hi, D MM[6][6], D RR[6][6]) {
  if (O.slo == 2) return slopes8(S, L, lo, hi, MM, RR); if (O.slo) return slopes9(S, L, lo, hi, MM, RR);
  const Dag &F = S.c->F; Box *old = BB; Box B; box_init(B, lo, hi, S.c->eU); if (S.c->A0 == -99 && S.c->E0 == 1) B.Up[1] = gmul(gpar(0), gpar(1)); if (S.c->A0 == -98) { B.Up[1] = gcst(1); B.Rp[1] = gcst(1); } size_t n = F.n.size(); static thread_local std::vector<std::array<G, 7>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0);
  D c[3], h[3]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; }
  for (size_t i = 0; i < n; i++) { const Nd &q = F.n[i]; auto &r = w[i]; for (int k = 1; k < 7; k++) r[k] = gcst(0);
    if (q.o == 'c') r[0] = gcst(q.x, q.y); else if (q.o == 'v') { if (q.a < 3) r[0] = gpar(q.a); else { int j = q.a - 3; cd z = L.cen[j]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (c[t] - L.c[t]); G g = gcst(z.real(), z.imag()); g.re = false; for (int t = 0; t < 3; t++) { g.x[1 + t] = L.lin[j][t].real() * h[t]; g.y[1 + t] = L.lin[j][t].imag() * h[t]; } g.e = S.rR[j]; g.f = S.rI[j]; r[0] = g; r[1 + j] = gcst(1); occ[i] = 1 << j; } }
    else if (q.o == 'n') { occ[i] = occ[q.a]; for (int k = 0; k < 7; k++) r[k] = gneg(w[q.a][k]); }
    else if (q.o == 'a' || q.o == 's') { occ[i] = occ[q.a] | occ[q.b]; for (int k = 0; k < 7; k++) r[k] = q.o == 'a' ? gadd(w[q.a][k], w[q.b][k]) : gsub(w[q.a][k], w[q.b][k]); }
    else { occ[i] = occ[q.a] | occ[q.b]; r[0] = gmul(w[q.a][0], w[q.b][0]); for (int k = 1; k < 7; k++) if (occ[i] >> (k - 1) & 1) r[k] = gadd(gmul(w[q.a][k], w[q.b][0]), gmul(w[q.a][0], w[q.b][k])); } }
  D A[6][6]; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { G s = gcst(a == b ? 1 : 0); for (int i = 0; i < 6; i++) s = gsub(s, gmul(w[F.out[i]][1 + b], gcst(L.Y[a][i].real(), L.Y[a][i].imag()))); MM[a][b] = gab(s) + gdev(s); }
  BB = old; D X2[6][6]; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { A[i][k] = (i == k) - MM[k][i]; X2[i][k] = MM[k][i]; }       // R (1 - M) = M, transposed
  bool ok = solve6(A, X2, 6); for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { D v = X2[i][k]; if (v < 0 && v * L.g[i] > -1e-10 * L.g[k]) v = 0; RR[k][i] = v; if (!(v >= 0)) ok = false; }   // entries like -1e-20 are rounding, true value 0
  return ok;
}
static D rmax(const LeafS &L, const D RR[6][6]) { D m = 0; for (int a = 0; a < 6; a++) { D s = 0; for (int b = 0; b < 6; b++) s += RR[a][b] * L.g[b]; m = std::max(m, s / L.g[a]); } return m; }
static void leaf_init(const Side &S, LeafS &L) {
  for (int t = 0; t < 3; t++) { L.c[t] = (S.lo[t] + S.hi[t]) / 2; L.h[t] = (S.hi[t] - S.lo[t]) / 2; }
  for (int j = 0; j < 6; j++) { L.g[j] = hypot(S.rR[j], S.rI[j]); cd z(S.cR[j], S.cI[j]); for (int t = 0; t < 3; t++) { L.lin[j][t] = cd(S.V[j][t], S.V[6 + j][t]); z += L.lin[j][t] * (L.c[t] - S.pc[t]); } L.cen[j] = L.z0[j] = z; }
  const Dag &F = S.c->F; cd e[9], f[6], J[6][6], X[6][6]; for (int t = 0; t < 3; t++) e[t] = L.c[t]; L.nw = false;
  for (int it = 0; it < 12; it++) { for (int j = 0; j < 6; j++) e[3 + j] = L.z0[j]; ceval(F, e, f, J); for (int i = 0; i < 6; i++) X[i][0] = f[i]; if (!solve6(J, X, 1)) return; D m = 0; for (int j = 0; j < 6; j++) { L.z0[j] -= X[j][0]; m = std::max(m, std::abs(X[j][0]) / (1 + std::abs(L.z0[j]))); } if (m < 1e-14) break; }
  for (int j = 0; j < 6; j++) { if (!(std::abs(L.z0[j] - L.cen[j]) < 4 * L.g[j] + 1e-9)) return; e[3 + j] = L.z0[j]; }
  ceval(F, e, f, J); for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) X[i][k] = i == k; if (!solve6(J, X, 6)) return; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) L.Y[i][k] = X[i][k];
  T3 env[9]; for (int t = 0; t < 3; t++) { env[t] = tcst(L.c[t], 0); env[t].x[1 + t] = L.h[t]; } for (int j = 0; j < 6; j++) env[3 + j] = tcst(L.z0[j].real(), L.z0[j].imag());
  static thread_local std::vector<T3> v; for (int it = 0; it < 3; it++) { teval(F, env, v); for (int a = 0; a < 6; a++) for (int i = 0; i < 6; i++) { const T3 &r = v[F.out[i]]; cd y = L.Y[a][i]; for (int k = 0; k < 20; k++) { cd z = y * cd(r.x[k], r.y[k]); env[3 + a].x[k] -= z.real(); env[3 + a].y[k] -= z.imag(); } } }
  for (int j = 0; j < 6; j++) { L.co[j] = env[3 + j]; for (int k = 10; k < 20; k++) L.co[j].x[k] = L.co[j].y[k] = 0; L.co[j].e = 0; } L.nw = true;
  L.mok = slopes(S, L, S.lo, S.hi, L.M, L.R); L.rm = L.mok ? rmax(L, L.R) : 1e300; }
// tubes of the six unknowns on a small box
// ---------- tube7.inc (2026-12-23): THE KERNEL'S CERTIFIED TUBES (C14HD.TreeV2 / Ord3V3; error rules as in the earlier pk2_v1.py, pk3_v1.py; its text maker emit_kd_v1.py), option tube=7
// Per leaf: the matrix Y of the record (file YFILE), six cubics Z (least squares on 6^3 Chebyshev points of the leaf box, centre pc of the record, rounded to 48 bits a coefficient with one shift per degree),
// slope table M = |1 - Y S| over the leaf's own tube.  Per certified box: residual f = |Y F(Z)| in order 3 (real and imaginary parts apart), radii X = (1 - M)^-1 f.  Enclosure on a small box: Z moved to its centre, radius X + sup of the cubic part.
// Every bound here is at least as large as the kernel's (products: sum of |coefficients| instead of like terms joined first; margins 1 percent), so a tree found here should pass there.
struct C3 { D x[20], y[20], e, f; };
static int E37[20][3]; static D PI7[20][216], ND7[216][3]; static const D BIN7[4][4] = {{1, 0, 0, 0}, {1, 1, 0, 0}, {1, 2, 1, 0}, {1, 3, 3, 1}};
static void init7() {
  for (int a = 0; a < 4; a++) for (int b = 0; a + b < 4; b++) for (int c = 0; a + b + c < 4; c++) { int i = IX3[a][b][c]; E37[i][0] = a; E37[i][1] = b; E37[i][2] = c; }
  int n = 0; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) for (int c = 0; c < 6; c++, n++) { ND7[n][0] = cos(M_PI * (a + .5) / 6); ND7[n][1] = cos(M_PI * (b + .5) / 6); ND7[n][2] = cos(M_PI * (c + .5) / 6); }
  static D A[216][20], N[20][20], B[20][216]; for (int p = 0; p < 216; p++) for (int i = 0; i < 20; i++) A[p][i] = std::pow(ND7[p][0], E37[i][0]) * std::pow(ND7[p][1], E37[i][1]) * std::pow(ND7[p][2], E37[i][2]);
  for (int i = 0; i < 20; i++) { for (int j = 0; j < 20; j++) { N[i][j] = 0; for (int p = 0; p < 216; p++) N[i][j] += A[p][i] * A[p][j]; } for (int p = 0; p < 216; p++) B[i][p] = A[p][i]; }
  for (int c = 0; c < 20; c++) { int p = c; for (int i = c + 1; i < 20; i++) if (fabs(N[i][c]) > fabs(N[p][c])) p = i; for (int k = 0; k < 20; k++) std::swap(N[p][k], N[c][k]); for (int k = 0; k < 216; k++) std::swap(B[p][k], B[c][k]);
    for (int i = 0; i < 20; i++) if (i != c) { D f = N[i][c] / N[c][c]; if (f == 0) continue; for (int k = 0; k < 20; k++) N[i][k] -= f * N[c][k]; for (int k = 0; k < 216; k++) B[i][k] -= f * B[c][k]; } }
  for (int i = 0; i < 20; i++) for (int k = 0; k < 216; k++) PI7[i][k] = B[i][k] / N[i][i];
}
// p(xi) with xi_t = al_t + be_t r_t: coefficients in r
static void shf7(const D *c, const D *al, const D *be, D *o) {
  D P[3][4][4]; for (int t = 0; t < 3; t++) { D pa[4] = {1, al[t], al[t] * al[t], al[t] * al[t] * al[t]}, pb[4] = {1, be[t], be[t] * be[t], be[t] * be[t] * be[t]}; for (int e = 0; e < 4; e++) for (int k = 0; k <= e; k++) P[t][e][k] = BIN7[e][k] * pa[e - k] * pb[k]; }
  for (int i = 0; i < 20; i++) o[i] = 0;
  for (int i = 0; i < 20; i++) { const int *e = E37[i]; D v = c[i]; if (v == 0) continue; for (int a = 0; a <= e[0]; a++) for (int b = 0; b <= e[1]; b++) for (int d = 0; d <= e[2]; d++) o[IX3[a][b][d]] += v * P[0][e[0]][a] * P[1][e[1]][b] * P[2][e[2]][d]; }
}
static inline void ps7(const D *a, D *p) { p[0] = fabs(a[0]); p[1] = fabs(a[1]) + fabs(a[2]) + fabs(a[3]); p[2] = p[3] = 0; for (int i = 4; i < 10; i++) p[2] += fabs(a[i]); for (int i = 10; i < 20; i++) p[3] += fabs(a[i]); }
static inline D rm7(const D *p, const D *q) { return p[1] * q[3] + p[2] * (q[2] + q[3]) + p[3] * (q[1] + q[2] + q[3]); }
static inline C3 c3c(D a, D b) { C3 r; memset(&r, 0, sizeof r); r.x[0] = a; r.y[0] = b; return r; }
static C3 c3mul(const C3 &a, const C3 &b) {
  C3 r; D rx[20] = {0}, ry[20] = {0}; for (int k = 0; k < nM3; k++) { int i = M3a[k], j = M3b[k], c = M3c[k]; rx[c] += a.x[i] * b.x[j] - a.y[i] * b.y[j]; ry[c] += a.x[i] * b.y[j] + a.y[i] * b.x[j]; } memcpy(r.x, rx, sizeof rx); memcpy(r.y, ry, sizeof ry);
  D ax[4], ay[4], bx[4], by[4]; ps7(a.x, ax); ps7(a.y, ay); ps7(b.x, bx); ps7(b.y, by); D Ax = ax[0] + ax[1] + ax[2] + ax[3], Ay = ay[0] + ay[1] + ay[2] + ay[3], Bx = bx[0] + bx[1] + bx[2] + bx[3], By = by[0] + by[1] + by[2] + by[3];
  r.e = rm7(ax, bx) + rm7(ay, by) + Ax * b.e + Bx * a.e + a.e * b.e + Ay * b.f + By * a.f + a.f * b.f + 1e-15 * (Ax * Bx + Ay * By);
  r.f = rm7(ax, by) + rm7(ay, bx) + Ax * b.f + By * a.e + a.e * b.f + Ay * b.e + Bx * a.f + a.f * b.e + 1e-15 * (Ax * By + Ay * Bx); return r;
}
static void c3eval(const Dag &d, const C3 *env, std::vector<C3> &v) {
  v.resize(d.n.size()); for (size_t i = 0; i < d.n.size(); i++) { const Nd &n = d.n[i]; C3 &r = v[i]; switch (n.o) {
    case 'c': r = c3c(n.x, n.y); break; case 'v': r = env[n.a]; break;
    case 'a': for (int k = 0; k < 20; k++) { r.x[k] = v[n.a].x[k] + v[n.b].x[k]; r.y[k] = v[n.a].y[k] + v[n.b].y[k]; } r.e = v[n.a].e + v[n.b].e; r.f = v[n.a].f + v[n.b].f; break;
    case 's': for (int k = 0; k < 20; k++) { r.x[k] = v[n.a].x[k] - v[n.b].x[k]; r.y[k] = v[n.a].y[k] - v[n.b].y[k]; } r.e = v[n.a].e + v[n.b].e; r.f = v[n.a].f + v[n.b].f; break;
    case 'n': for (int k = 0; k < 20; k++) { r.x[k] = -v[n.a].x[k]; r.y[k] = -v[n.a].y[k]; } r.e = v[n.a].e; r.f = v[n.a].f; break; default: { C3 t = c3mul(v[n.a], v[n.b]); r = t; } } }
}
struct T7 { bool ok = false, mok = false; char why[16]; cd Y[6][6]; D cx[6][20], cy[6][20]; int sh[4]; long long n[240]; D M[6][6], N[6][6], g[6], rho = 0; long long Mi[6][6]; long long Yi[72]; };
static std::unordered_map<std::string, std::array<D, 72>> YM;
static bool sol6r(const D M[6][6], D N[6][6]) { D A[6][6], B[6][6]; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { A[i][k] = (i == k) - M[i][k]; B[i][k] = i == k; } if (!solve6(A, B, 6)) return false; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { N[i][k] = B[i][k]; if (!(N[i][k] >= -1e-12)) return false; } return true; }
static void leaf7(const Side &S, const LeafS &L, T7 &T) {
  T.ok = T.mok = false; T.why[0] = 0; auto no = [&](const char *w) { snprintf(T.why, sizeof T.why, "%s", w); }; if (O.yown) { if (!L.nw) { no("no Newton"); return; } const D u32 = 281474976710656.; for (int a = 0; a < 6; a++) for (int i = 0; i < 6; i++) { cd y_ = L.Y[a][i]; const double ay_ = std::abs(y_); if (!(ay_ < 3e4)) { if (!(ay_ < 3e4 * O.ycl)) { no("big Y"); return; } y_ *= 3.2e4 / std::max(ay_, 3.2e4); }      /* fold30: an entry a little above the range of the kernel (2^15) is cut to it; the contraction is tested with the cut matrix */ long long p = llround(y_.real() * u32), q = llround(y_.imag() * u32); T.Yi[6 * a + i] = p; T.Yi[36 + 6 * a + i] = q; T.Y[a][i] = cd(p / u32, q / u32); } }
  else { auto it = YM.find(S.kt + " " + std::to_string(S.leaf)); if (it == YM.end()) { no("no Y"); return; } for (int a = 0; a < 6; a++) for (int i = 0; i < 6; i++) T.Y[a][i] = cd(it->second[12 * a + 2 * i], it->second[12 * a + 2 * i + 1]); }
  for (int j = 0; j < 6; j++) T.g[j] = hypot(S.rR[j], S.rI[j]); for (int t = 0; t < 3; t++) if (!(L.h[t] > 0)) { no("flat"); return; }
  // cubics
  static thread_local cd V[6][216]; const Dag &F = S.c->F; for (int p = 0; p < 216; p++) { cd e[9], f[6], J[6][6], X[6][1]; D q[3]; for (int t = 0; t < 3; t++) { q[t] = L.c[t] + L.h[t] * ND7[p][t]; e[t] = q[t]; } for (int j = 0; j < 6; j++) { cd z(S.cR[j], S.cI[j]); for (int t = 0; t < 3; t++) z += L.lin[j][t] * (q[t] - S.pc[t]); e[3 + j] = z; }
    bool ok = false; D pm_ = 1e300; for (int k = 0; k < 14; k++) { ceval(F, e, f, J); cd B[6][6]; for (int i = 0; i < 6; i++) B[i][0] = f[i]; if (!solve6(J, B, 1)) break; D m = 0; for (int j = 0; j < 6; j++) { e[3 + j] -= B[j][0]; m = std::max(m, std::abs(B[j][0]) / (1e-300 + T.g[j])); } if (m < 1e-9 || (m < 1e-4 && m > .25 * pm_)) { ok = true; break; } pm_ = m; if (!std::isfinite(m)) break; } (void)X; if (!ok) { no("newton"); return; } for (int j = 0; j < 6; j++) V[j][p] = e[3 + j]; }
  D mx[4] = {1e-30, 1e-30, 1e-30, 1e-30}, al[3], be[3]; for (int t = 0; t < 3; t++) { al[t] = -(L.c[t] - S.pc[t]) / L.h[t]; be[t] = 1 / L.h[t]; }
  for (int j = 0; j < 6; j++) { D a[20] = {0}, b[20] = {0}; for (int i = 0; i < 20; i++) for (int p = 0; p < 216; p++) { a[i] += PI7[i][p] * V[j][p].real(); b[i] += PI7[i][p] * V[j][p].imag(); } shf7(a, al, be, T.cx[j]); shf7(b, al, be, T.cy[j]); for (int i = 0; i < 20; i++) mx[DG[i]] = std::max(mx[DG[i]], std::max(fabs(T.cx[j][i]), fabs(T.cy[j][i]))); }
  for (int d = 0; d < 4; d++) T.sh[d] = std::max(0, (int)ceil(log2(mx[d]) + 80 + log2(1.01)) - 47);
  for (int j = 0; j < 6; j++) for (int p = 0; p < 2; p++) for (int i = 0; i < 20; i++) { D *c = p ? T.cy[j] : T.cx[j], u = ldexp(1., T.sh[DG[i]] - 80); long long n = llround(c[i] / u); T.n[40 * j + 20 * p + i] = n; c[i] = n * u; }
  T.ok = true;
  // slope table over the leaf's own tube, the record's Y
  Box *old = BB; Box B; box_init(B, S.lo, S.hi, S.c->eU); size_t n = F.n.size(); static thread_local std::vector<std::array<G, 8>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0);
  G Wc[6]; { D a7[3]; for (int t = 0; t < 3; t++) a7[t] = L.c[t] - S.pc[t]; for (int j = 0; j < 6; j++) { D X7[20], Y7[20]; shf7(T.cx[j], a7, L.h, X7); shf7(T.cy[j], a7, L.h, Y7); G g; memset(&g, 0, sizeof g); g.re = g.bad = false; for (int i = 0; i < 10; i++) { g.x[i] = X7[i]; g.y[i] = Y7[i]; } g.e = g.f = 2e-23; for (int i = 10; i < 20; i++) { g.e += fabs(X7[i]); g.f += fabs(Y7[i]); } Wc[j] = g; } }   // the cubics on the box: second point of the slopes (F2NG.SlopeV1)
  for (size_t i = 0; i < n; i++) { const Nd &q = F.n[i]; auto &r = w[i]; for (int k = 1; k < 7; k++) r[k] = gcst(0);
    if (q.o == 'c') r[0] = r[7] = gcst(q.x, q.y); else if (q.o == 'v') { if (q.a < 3) r[0] = r[7] = gpar(q.a); else { int j = q.a - 3; r[7] = Wc[j]; G g = gcst(L.cen[j].real(), L.cen[j].imag()); g.re = false; for (int t = 0; t < 3; t++) { g.x[1 + t] = L.lin[j][t].real() * L.h[t]; g.y[1 + t] = L.lin[j][t].imag() * L.h[t]; } g.e = S.rR[j]; g.f = S.rI[j]; r[0] = g; r[1 + j] = gcst(1); occ[i] = 1 << j; } }
    else if (q.o == 'n') { occ[i] = occ[q.a]; for (int k = 0; k < 8; k++) r[k] = gneg(w[q.a][k]); }
    else if (q.o == 'a' || q.o == 's') { occ[i] = occ[q.a] | occ[q.b]; for (int k = 0; k < 8; k++) r[k] = q.o == 'a' ? gadd(w[q.a][k], w[q.b][k]) : gsub(w[q.a][k], w[q.b][k]); }
    else { occ[i] = occ[q.a] | occ[q.b]; r[0] = gmul(w[q.a][0], w[q.b][0]); r[7] = O.sw ? gmul(w[q.a][7], w[q.b][7]) : r[0]; for (int k = 1; k < 7; k++) if (occ[i] >> (k - 1) & 1) r[k] = gadd(gmul(w[q.a][k], w[q.b][0]), gmul(w[q.a][O.sw ? 7 : 0], w[q.b][k])); } }
  for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { G s = gcst(a == b ? 1 : 0); for (int i = 0; i < 6; i++) s = gsub(s, gmul(gcst(T.Y[a][i].real(), T.Y[a][i].imag()), w[F.out[i]][1 + b])); D m = hypot(mgR(s), mgI(s)) * 1.01; if (!(m < 1e6)) m = 1e6; T.Mi[a][b] = m * 1048576 < .25 ? 1 : (long long)ceil(m * 1048576) + 2;   /*: +2 units on an entry that is really 1e-12 made the contraction above 1 at |e| about 3000 */ T.M[a][b] = T.Mi[a][b] / 1048576.; }
  BB = old; D v[6], u[6]; for (int i = 0; i < 6; i++) v[i] = T.g[i]; for (int k = 0; k < 40; k++) { D m = 0; for (int a = 0; a < 6; a++) { u[a] = 0; for (int b = 0; b < 6; b++) u[a] += T.M[a][b] * v[b]; m = std::max(m, u[a] / v[a]); } T.rho = m; for (int a = 0; a < 6; a++) v[a] = std::max(u[a], 1e-3 * m * v[a]); D z = 0; for (int a = 0; a < 6; a++) z = std::max(z, v[a] / T.g[a]); for (int a = 0; a < 6; a++) v[a] /= z; }
  if (T.rho > .985 || !sol6r(T.M, T.N)) { no("slopes"); return; } T.mok = true;
}
static thread_local const D *AFC = nullptr; static thread_local const D (*AFM)[3] = nullptr; static thread_local G MUG;      // affine box x = AFC + AFM q
// p(xi) with xi_t = al_t + sum_u A_tu q_u: coefficients in q (degree 3, exact)
static void shfA(const D *c, const D *al, const D (*A)[3], D *o) {
  D P[3][4][20]; memset(P, 0, sizeof P); for (int t = 0; t < 3; t++) { P[t][0][0] = 1; P[t][1][0] = al[t]; for (int u = 0; u < 3; u++) P[t][1][1 + u] = A[t][u]; for (int e = 2; e < 4; e++) for (int k = 0; k < nM3; k++) P[t][e][M3c[k]] += P[t][e - 1][M3a[k]] * P[t][1][M3b[k]]; }
  for (int i = 0; i < 20; i++) o[i] = 0; for (int i = 0; i < 20; i++) { D v = c[i]; if (v == 0) continue; const int *e = E37[i]; D a[20] = {0}, b[20] = {0}; for (int k = 0; k < nM3; k++) a[M3c[k]] += P[0][e[0]][M3a[k]] * P[1][e[1]][M3b[k]]; for (int k = 0; k < nM3; k++) b[M3c[k]] += a[M3a[k]] * P[2][e[2]][M3b[k]]; for (int k = 0; k < 20; k++) o[k] += v * b[k]; } }
static void shB(const D *c, const D *al, const D *h, D *o) { if (AFM) shfA(c, al, AFM, o); else shf7(c, al, h, o); }
// cubics moved to a box; false: they leave the leaf's own tube there (tu3)
static bool move7(const Side &S, const T7 &T, const D *c, const D *h, D X[6][20], D Yy[6][20]) {
  D al[3]; for (int t = 0; t < 3; t++) al[t] = c[t] - S.pc[t]; for (int j = 0; j < 6; j++) { shB(T.cx[j], al, h, X[j]); shB(T.cy[j], al, h, Yy[j]); D a = 0, b = 0; for (int i = 0; i < 20; i++) { D lx = 0, ly = 0; if (i == 0) { lx = S.cR[j]; ly = S.cI[j]; for (int t = 0; t < 3; t++) { lx += S.V[j][t] * al[t]; ly += S.V[6 + j][t] * al[t]; } } else if (i < 4) { if (AFM) { for (int t = 0; t < 3; t++) { lx += S.V[j][t] * AFM[t][i - 1]; ly += S.V[6 + j][t] * AFM[t][i - 1]; } } else { lx = S.V[j][i - 1] * h[i - 1]; ly = S.V[6 + j][i - 1] * h[i - 1]; } } a += fabs(X[j][i] - lx); b += fabs(Yy[j][i] - ly); } if (a > .999 * S.rR[j] || b > .999 * S.rI[j]) return false; } return true; }
// certified radii on a box
static bool radii7(const Side &S, const T7 &T, const D *lo, const D *hi, D *R) {
  if (!T.mok) return false; D c[3], h[3], X[6][20], Yy[6][20]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; } if (AFM) for (int t = 0; t < 3; t++) c[t] = AFC[t]; if (!move7(S, T, c, h, X, Yy)) return false;
  C3 env[9]; for (int t = 0; t < 3; t++) { env[t] = c3c(c[t], 0); if (AFM) { for (int u = 0; u < 3; u++) env[t].x[1 + u] = AFM[t][u]; } else env[t].x[1 + t] = h[t]; } for (int j = 0; j < 6; j++) { memcpy(env[3 + j].x, X[j], sizeof X[j]); memcpy(env[3 + j].y, Yy[j], sizeof Yy[j]); env[3 + j].e = env[3 + j].f = 0; }
  static thread_local std::vector<C3> v; c3eval(S.c->F, env, v); D f[6]; const auto &out = S.c->F.out;
  for (int a = 0; a < 6; a++) { D re = 0, im = 0; for (int k = 0; k < 20; k++) { D p = 0, q = 0; for (int i = 0; i < 6; i++) { const C3 &r = v[out[i]]; D A = T.Y[a][i].real(), B = T.Y[a][i].imag(); p += A * r.x[k] - B * r.y[k]; q += B * r.x[k] + A * r.y[k]; } re += fabs(p); im += fabs(q); } for (int i = 0; i < 6; i++) { const C3 &r = v[out[i]]; D A = fabs(T.Y[a][i].real()), B = fabs(T.Y[a][i].imag()); re += A * r.e + B * r.f; im += B * r.e + A * r.f; } f[a] = hypot(re, im) * 1.01 + 1e-21; }
  for (int a = 0; a < 6; a++) { R[a] = 0; for (int b = 0; b < 6; b++) R[a] += T.N[a][b] * f[b]; R[a] = (ceil(R[a] * 1.002 * 4503599627370496.) + 1) / 4503599627370496.; if (!std::isfinite(R[a]) || R[a] > .06) return false; } return true;
}
static thread_local const D *XF7 = nullptr;           // radii certified on a larger box (a tub above); null: certified on the box itself
static thread_local const T7 *TL7 = nullptr;          // tube data of the leaf in work
static thread_local int O8B = 0;                        // budget of one try below a certified tube (0: O.bud)
static thread_local bool OWN7 = false;                  // this try uses the leaf's own tube (state 0 of TreeV2: no certificate, no price)
static bool env7(const Side &S, const T7 &T, const D *lo, const D *hi, G *env, D *rq) {
  D R[6]; if (XF7) memcpy(R, XF7, sizeof R); else if (!radii7(S, T, lo, hi, R)) return false; D c[3], h[3], X[6][20], Yy[6][20]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; } if (AFM) for (int t = 0; t < 3; t++) c[t] = AFC[t]; D al[3]; for (int t = 0; t < 3; t++) al[t] = c[t] - S.pc[t]; *rq = 0;
  for (int j = 0; j < 6; j++) { shB(T.cx[j], al, h, X[j]); shB(T.cy[j], al, h, Yy[j]); G g; memset(&g, 0, sizeof g); g.re = g.bad = false; for (int i = 0; i < 10; i++) { g.x[i] = X[j][i]; g.y[i] = Yy[j][i]; } g.e = g.f = R[j] + 2e-23; for (int i = 10; i < 20; i++) { g.e += fabs(X[j][i]); g.f += fabs(Yy[j][i]); } env[3 + j] = g; *rq = std::max(*rq, R[j] / T.g[j]); } return true;
}
struct TubeI { D rq; int own; D ref = 0; };      // ref > 0: no slope table on this box (largest weighted row sum of M)
// ---------- 2026-12-24: the six unknowns found again from the rows in variables without cancellation for large |e| (f = 1/e, sg = s f, s z, p e, q s, then f from row g5), from the record's own tube; no contraction, no slope table
static int REFN = 0; static thread_local bool REFBAD = false;
static inline G gctr(G a) { a.e = a.f = 0; return a; }
static inline G gK(D c) { return gcst(c); }
static G nsq(const G &X, const G &Q) { G C = gctr(X), d = gsub(X, C); return gadd(C, gmul(gadd(gsub(Q, gmul(C, C)), gmul(d, d)), grcp(gadd(X, X)))); }                    // x^2 = Q
static G ncb(const G &X, const G &Q) { G C = gctr(X), d = gsub(X, C), d2 = gmul(d, d); return gadd(C, gmul(gadd(gsub(Q, gmul(C, gmul(C, C))), gsub(gmul(gK(3), gmul(X, d2)), gmul(d, d2))), grcp(gmul(gK(3), gmul(X, X))))); }      // x^3 = Q
static G nsq2(const G &X, const G &Q) { return nsq(nsq(X, Q), Q); }
static G ncb2(const G &X, const G &Q) { return ncb(ncb(X, Q), Q); }      // two steps (MF2V)
// ---------- 2026-12-24: the same pass for the SPECIAL roots (unknowns a E S P Q Z with e = 1 / E, s = S / E, p = P E, q = Q E, z = Z E): E, S, P are themselves the numbers without cancellation; s z = S Z, q s = Q S; E from row g5
static bool refineX(const Dag &PP, G *env) {
  static thread_local std::vector<G> v; v.resize(PP.n.size()); for (size_t i = 0; i < PP.n.size(); i++) { const Nd &n = PP.n[i]; v[i] = n.o == 'c' ? gcst(n.x, n.y) : n.o == 'v' ? env[n.a] : n.o == 'n' ? gneg(v[n.a]) : n.o == 'a' ? gadd(v[n.a], v[n.b]) : n.o == 's' ? gsub(v[n.a], v[n.b]) : gmul(v[n.a], v[n.b]); }
  G r = v[PP.out[0]], t = v[PP.out[1]], R = gadd(gK(1), gmul(r, t)), A = env[3], E = env[4], S = env[5], P = env[6], Q = env[7], Z = env[8], one = gK(1);
  G A2 = gmul(A, A), A4 = gmul(A2, A2), N = gadd(A2, r), iN = grcp(N), F2 = gmul(E, E), F3 = gmul(F2, E);
  G SG = ncb2(S, gmul(gadd(r, gmul(A2, F3)), iN)), SG2 = gmul(SG, SG), iS2 = grcp(SG2), RA = gmul(R, A2);
  G W0 = nsq2(gmul(S, Z), gmul(gmul(gmul(R, N), SG2), grcp(gmul(gadd(R, N), gadd(gmul(N, SG2), R)))));
  G P1 = nsq2(P, gmul(A2, grcp(gmul(gsub(A2, one), gsub(one, gmul(A2, F2))))));
  G FS = gmul(F2, iS2), Q1 = nsq2(gmul(Q, S), gmul(gmul(RA, N), grcp(gmul(gadd(RA, N), gadd(N, gmul(RA, FS))))));
  G N2 = gmul(N, N), R2 = gmul(R, R), Gg = gmul(gmul(gmul(W0, gmul(W0, W0)), A4), gsub(gmul(R2, iS2), N2));
  G KK = gsub(gmul(gmul(P1, gmul(P1, P1)), gmul(N2, gsub(one, gmul(A4, F2)))), gmul(gmul(Q1, gmul(Q1, Q1)), gsub(N2, gmul(gmul(R2, A4), FS))));
  G iK = grcp(KK), iS = grcp(SG), Fn = gmul(Gg, iK);
  if (getenv("REFDBG")) { auto p = [](const char *n, const G &g) { fprintf(stderr, " %s %.8g%+.8gi(%.1e)", n, g.x[0], g.y[0], grel(g)); }; fprintf(stderr, "REFX"); p("r", r); p("R", R); p("A", A); p("E", E); p("S", S); p("P", P); p("Q", Q); p("Z", Z); p("SG", SG); p("W0", W0); p("P1", P1); p("Q1", Q1); p("G", Gg); p("K", KK); p("En", Fn); fprintf(stderr, "\n"); }
  if (iN.bad || iK.bad || iS.bad || SG.bad || P1.bad || Q1.bad || W0.bad) return false; env[4] = Fn; env[5] = SG; env[6] = P1; env[7] = gmul(Q1, iS); env[8] = gmul(W0, iS); return true; }
static bool refineU(const Dag &PP, G *env) {
  static thread_local std::vector<G> v; v.resize(PP.n.size()); for (size_t i = 0; i < PP.n.size(); i++) { const Nd &n = PP.n[i]; v[i] = n.o == 'c' ? gcst(n.x, n.y) : n.o == 'v' ? env[n.a] : n.o == 'n' ? gneg(v[n.a]) : n.o == 'a' ? gadd(v[n.a], v[n.b]) : n.o == 's' ? gsub(v[n.a], v[n.b]) : gmul(v[n.a], v[n.b]); }
  G r = v[PP.out[0]], t = v[PP.out[1]], R = gadd(gK(1), gmul(r, t)), A = env[3], E = env[4], S = env[5], P = env[6], Q = env[7], Z = env[8], one = gK(1);
  G F = grcp(E), A2 = gmul(A, A), A4 = gmul(A2, A2), N = gadd(A2, r), iN = grcp(N), F2 = gmul(F, F), F3 = gmul(F2, F);
  G SG = ncb2(gmul(S, F), gmul(gadd(r, gmul(A2, F3)), iN)), SG2 = gmul(SG, SG), iS2 = grcp(SG2), RA = gmul(R, A2);
  G W0 = nsq2(gmul(S, Z), gmul(gmul(gmul(R, N), SG2), grcp(gmul(gadd(R, N), gadd(gmul(N, SG2), R)))));
  G P1 = nsq2(gmul(P, E), gmul(A2, grcp(gmul(gsub(A2, one), gsub(one, gmul(A2, F2))))));
  G FS = gmul(F2, iS2), Q1 = nsq2(gmul(Q, S), gmul(gmul(RA, N), grcp(gmul(gadd(RA, N), gadd(N, gmul(RA, FS))))));
  G N2 = gmul(N, N), R2 = gmul(R, R), Gg = gmul(gmul(gmul(W0, gmul(W0, W0)), A4), gsub(gmul(R2, iS2), N2));
  G KK = gsub(gmul(gmul(P1, gmul(P1, P1)), gmul(N2, gsub(one, gmul(A4, F2)))), gmul(gmul(Q1, gmul(Q1, Q1)), gsub(N2, gmul(gmul(R2, A4), FS))));
  G iK = grcp(KK), iA = grcp(A), Fn = gmul(Gg, iK), En = grcp(Fn), Sn = gmul(SG, En), iS = grcp(Sn);
  if (getenv("REFDBG")) { auto p = [](const char *n, const G &g) { fprintf(stderr, " %s %.8g%+.8gi(%.1e)", n, g.x[0], g.y[0], grel(g)); }; fprintf(stderr, "REF"); p("r", r); p("R", R); p("A", A); p("E", E); p("SG", SG); p("W0", W0); p("P1", P1); p("Q1", Q1); p("G", Gg); p("K", KK); p("En", En); p("Sn", Sn); fprintf(stderr, "\n"); }
  if (iN.bad || iK.bad || iA.bad || iS.bad) return false;   /* the same four tests as MF2R.refC */ env[4] = En; env[5] = Sn; env[6] = gmul(P1, Fn); env[7] = gmul(Q1, iS); env[8] = gmul(W0, iS); return true; }
static thread_local const G *ENV8 = nullptr;
static void tube(const Side &S, const LeafS &L, const D *lo, const D *hi, G *env, TubeI &I) {
  D c[3], h[3]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; env[t] = gcst(c[t]); env[t].x[1 + t] = h[t]; }
  D AA[3][3] = {{h[0], 0, 0}, {0, h[1], 0}, {0, 0, h[2]}}; if (AFM) { for (int t = 0; t < 3; t++) { c[t] = AFC[t]; env[t] = gcst(c[t]); for (int u = 0; u < 3; u++) { AA[t][u] = AFM[t][u]; env[t].x[1 + u] = AFM[t][u]; } } }
  if (ENV8) { for (int i = 0; i < 9; i++) env[i] = ENV8[i]; I.rq = 1; I.own = 1; return; }
  I.rq = 1; I.own = 1;
  for (int j = 0; j < 6; j++) { cd z = L.cen[j]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (c[t] - L.c[t]); G g = gcst(z.real(), z.imag()); g.re = false; for (int u = 0; u < 3; u++) for (int t = 0; t < 3; t++) { g.x[1 + u] += L.lin[j][t].real() * AA[t][u]; g.y[1 + u] += L.lin[j][t].imag() * AA[t][u]; } g.e = S.rR[j]; g.f = S.rI[j]; env[3 + j] = g; }
  if (O.tube == 7) { D q = 0; if (OWN7) { I.rq = 1; I.own = 1; if (REFN && S.q) REFBAD = !(S.c->A0 == -98 && S.c->nA == 7 ? refineX : refineU)(S.c->P, env); return; } if (L.t7 && env7(S, *L.t7, lo, hi, env, &q)) { I.rq = q; I.own = 0; if (REFN && S.q) REFBAD = !(S.c->A0 == -98 && S.c->nA == 7 ? refineX : refineU)(S.c->P, env); } else I.ref = 1; return; }
  if (O.tube == 0 || !L.nw || (!L.mok && !O.part)) return;
  D Ml[6][6], Rl[6][6]; const D (*RX)[6] = L.R; if (O.part && (!L.mok || (O.part == 2 && L.rm > .5))) { if (slopes(S, L, lo, hi, Ml, Rl)) RX = Rl; else if (!L.mok) { D m = rmax(L, Ml); I.ref = m < 1e30 ? std::max(m, 1.) : 1e30; return; } }      // the slope table of this part of the leaf
  T3 e3[9]; for (int t = 0; t < 3; t++) { e3[t] = tcst(c[t], 0); for (int u = 0; u < 3; u++) e3[t].x[1 + u] = AA[t][u]; }
  D sh[3], sc[3][3]; for (int t = 0; t < 3; t++) { sh[t] = L.h[t] > 0 ? (c[t] - L.c[t]) / L.h[t] : 0; for (int u = 0; u < 3; u++) sc[t][u] = L.h[t] > 0 ? AA[t][u] / L.h[t] : 0; }
  for (int j = 0; j < 6; j++) { const T3 &q = L.co[j]; T3 r = tcst(0, 0);                        // polynomial of the leaf at xi = sh + sc eta
    for (int im = 0; im < 2; im++) { const D *a = im ? q.y : q.x; D *b = im ? r.y : r.x; b[0] = a[0]; for (int t = 0; t < 3; t++) { b[0] += a[1 + t] * sh[t]; for (int u = 0; u < 3; u++) b[1 + u] += a[1 + t] * sc[t][u]; }
      static const int QI[3][3] = {{4, 5, 6}, {5, 7, 8}, {6, 8, 9}}; int k = 4; for (int s = 0; s < 3; s++) for (int t = s; t < 3; t++, k++) { b[0] += a[k] * sh[s] * sh[t]; for (int u = 0; u < 3; u++) { b[1 + u] += a[k] * (sc[s][u] * sh[t] + sh[s] * sc[t][u]); for (int w = 0; w < 3; w++) b[QI[u][w]] += a[k] * sc[s][u] * sc[t][w]; } } }
    e3[3 + j] = r; }
  static thread_local std::vector<T3> v; teval(S.c->F, e3, v); D f[6], hr[6]; cd P[6][10];
  if (O.tube >= 5) {                                                                          // exact start: Newton steps on the polynomials of degree 2 (constant Y), then one more evaluation is the certificate
    for (int it = 0; it < O.nit; it++) { D big = 0; for (int a = 0; a < 6; a++) { cd s[10]; for (int k = 0; k < 10; k++) s[k] = 0; for (int i = 0; i < 6; i++) { const T3 &r = v[S.c->F.out[i]]; cd y = L.Y[a][i]; for (int k = 0; k < 10; k++) s[k] += y * cd(r.x[k], r.y[k]); } for (int k = 0; k < 10; k++) { e3[3 + a].x[k] -= s[k].real(); e3[3 + a].y[k] -= s[k].imag(); big = std::max(big, std::abs(s[k]) / L.g[a]); } }
      teval(S.c->F, e3, v); if (big < 1e-7) break; } }
  for (int a = 0; a < 6; a++) { cd s[20]; D rem = 0; for (int k = 0; k < 20; k++) s[k] = 0; for (int i = 0; i < 6; i++) { const T3 &r = v[S.c->F.out[i]]; cd y = L.Y[a][i]; for (int k = 0; k < 20; k++) s[k] += y * cd(r.x[k], r.y[k]); rem += std::abs(y) * r.e; }
    D low = 0, hig = 0; for (int k = 0; k < 10; k++) { low += std::abs(s[k]); P[a][k] = cd(e3[3 + a].x[k], e3[3 + a].y[k]) - s[k]; } for (int k = 10; k < 20; k++) hig += std::abs(s[k]);
    if (O.tube == 4 || O.tube == 6) {                                                                       // cubic part replaced by its best lower part: x^3 -> 3/4 x, x^2 y -> 1/2 y
      int k = 10; hig = 0; for (int p = 0; p < 3; p++) for (int q = p; q < 3; q++) for (int r = q; r < 3; r++, k++) { if (p == q && q == r) { P[a][1 + p] -= .75 * s[k]; hig += .25 * std::abs(s[k]); } else if (p == q) { P[a][1 + r] -= .5 * s[k]; hig += .5 * std::abs(s[k]); } else if (q == r) { P[a][1 + p] -= .5 * s[k]; hig += .5 * std::abs(s[k]); } else hig += std::abs(s[k]); } }
    D h0 = 0; for (int k = 10; k < 20; k++) h0 += std::abs(s[k]); f[a] = low + h0 + rem; hr[a] = hig + rem; }
  D mx = 0; G nw[6]; bool ok = true;
  for (int a = 0; a < 6; a++) { D r = hr[a]; for (int b = 0; b < 6; b++) r += RX[a][b] * f[b]; D q = r / L.g[a]; mx = std::max(mx, q); if (!std::isfinite(r)) ok = false; G g; memset(&g, 0, sizeof g); g.re = g.bad = false; for (int k = 0; k < 10; k++) { g.x[k] = P[a][k].real(); g.y[k] = P[a][k].imag(); } g.e = g.f = r; nw[a] = g; }
  I.rq = mx; if (!ok) return; int o = 0;
  for (int a = 0; a < 6; a++) if (nw[a].e < O.cap * std::max(S.rR[a], S.rI[a])) env[3 + a] = nw[a]; else o++;
  I.own = o;
}
// ---------- the program on a box
static W mulN(W x, const W &y, int n) { for (; n > 0; n--) x = x * y; return x; }
static thread_local int PER = 0;                        // unit of the block of the run in work
static int ecls(int c) { return PER == 1 ? (c ? 3 - c : 0) : PER == 2 ? (c == 2 ? 2 : 1 - c) : c; }      // class after the exchange
static const int *unitSg(int cls) { static thread_local int o[3]; static const int SG0[3][3] = {{-1, 1, 1}, {-1, -1, 1}, {1, -1, -1}}; const int *g = SG0[cls]; if (PER == 1) { o[0] = g[0] * g[1]; o[1] = g[1]; o[2] = g[2] * g[1]; } else if (PER == 2) { o[0] = g[0]; o[1] = g[0] * g[1]; o[2] = g[2] * g[0]; } else { o[0] = g[0]; o[1] = g[1]; o[2] = g[2]; } return o; }
static inline G gcj(G a) { for (int i = 0; i < 10; i++) a.y[i] = -a.y[i]; return a; }
static inline bool isG(const Chart &c) { return c.A0 == -99; }
static inline bool isK(const Chart &c) { return c.A0 == -98; }
static inline bool isX(const Chart &c) { return c.A0 == -98 && c.nA == 7; }      // special roots: unknown E = 1 / e near 0, weight sigma = |E|^2
static int XTD = 0, XIV = 0; static thread_local G XU; static thread_local D XLO = 1, XHI = 1;
static Inp mkInpK(const Chart &c, const G *env, int s, G *tq) { static thread_local std::vector<G> vk; geval(c.P, env, vk);
  W R1 = wv(vk[c.P.out[0]]), T = wv(vk[c.P.out[1]]), V = wv(vk[c.P.out[2]]), a = wv(env[3]), e = wv(env[4]), f = wv(env[5]), p = wv(env[6]), q = wv(env[7]), z = wv(env[8]), one = K(1), b = one - R1 * V, tu = (b * b) * b; if (tq) { *tq = tu.a; return Inp(); }
  W It = wv(gcst(0, 1)) * tu, XT = one + It, YT = one - It, R3 = one + R1 * T, X = R1 * a, P = c.cls == 1 ? X + YT * inv(XT) : (XT * inv(YT)) * (one + X), a3 = -(P * inv(R3)), d1 = e * p, d2 = f * q, d3 = e * (f * z); if (s < 0) { d1 = -d1; d2 = -d2; d3 = -d3; }
  if (isX(c) && XIV) { const W ie_ = inv(e); W x1 = p, x2 = f * q, x3 = (f * z) * ie_; if (s < 0) { x1 = -x1; x2 = -x2; x3 = -x3; } return Inp{R1, R3, inv(R1), a, inv(a), a3, inv(a3), ie_, e, f * ie_, e * inv(f), x1, x2, x3}; }
  if (isX(c)) { const W Ec = wv(gcj(env[4])); W x1 = p, x2 = f * q, x3 = wt((f * z) * Ec, -1, 0); if (s < 0) { x1 = -x1; x2 = -x2; x3 = -x3; } return Inp{R1, R3, inv(R1), a, inv(a), a3, inv(a3), wt(Ec, -1, 0), e, wt(f * Ec, -1, 0), e * inv(f), x1, x2, x3}; }
  if (PER) { W iR3 = inv(R3), iR1 = inv(R1), ia = inv(a), ia3 = inv(a3), ie = inv(e), jf = inv(f); if (PER == 1) return Inp{R1 * iR3, iR3, R3 * iR1, a * ia3, ia * a3, ia3, a3, e * jf, f * ie, jf, f, d3 * jf, d2 * jf, d1 * jf}; return Inp{iR1, R3 * iR1, R1, ia, a, a3 * ia, ia3 * a, ie, e, f * ie, jf * e, d1 * ie, d3 * ie, d2 * ie}; }
  return Inp{R1, R3, inv(R1), a, inv(a), a3, inv(a3), e, inv(e), f, inv(f), d1, d2, d3}; }
static G tauV(const Chart &c, const G *env) { if (isK(c)) { G t; mkInpK(c, env, 1, &t); return t; } if (!isG(c)) return env[2]; static thread_local std::vector<G> v; geval(c.P, env, v); return v[c.P.out[9]]; }
static Inp mkInpG(const Chart &c, const G *env, int s, std::vector<G> &v) {
  geval(c.P, env, v); auto o = [&](int i) { return gcj(v[c.P.out[i]]); }; W R3 = wv(o(0)), A = wv(o(1), c.wo, 0), P = wv(o(2)) * inv(wv(o(3))), iP = wv(o(3)) * inv(wv(o(2))), e, ie, d1 = wv(o(6)), d2 = wv(o(7)), d3 = wv(o(8)), f = wv(o(5));
  if (c.nA) { ie = wv(o(4), c.nA, 0); e = inv(ie); } else { e = wv(o(4), c.kp, 0); ie = inv(e); }
  if (s < 0) { d1 = -d1; d2 = -d2; d3 = -d3; }
  return Inp{wv(gcst(1), 12, 0), R3, wv(gcst(1), -12, 0), A, inv(A), -(P * inv(R3)), -(iP * R3), e, ie, f, inv(f), d1, d2, d3};
}
static Inp mkInp(const Chart &c, const G *env, int s, std::vector<G> &v) {
  if (isG(c)) return mkInpG(c, env, s, v); if (isK(c)) return mkInpK(c, env, s, nullptr);
  geval(c.P, env, v); auto o = [&](int i) { return v[c.P.out[i]]; }; W T = wv(env[2]), J = wv(gcst(0, 1)), one = K(1);
  W Oq = one + T * T, iO = inv(Oq), A = wv(o(0), c.A0, 0), Wn = wv(o(1)), E = wv(o(2), c.E0, 0), S = wv(o(3), c.S0, c.S1), X = one + J * T, Y = one - J * T, Z = c.kp == 1 ? X * X : Y * Y;
  W Kk = c.kp ? inv(Z) : one, iK = c.kp ? Z : one; int nw = c.kp ? c.wo - 1 : c.wo;
  W P = mulN(Wn * Kk, iO, nw), iP = mulN(inv(Wn) * iK, Oq, nw), d1 = wv(o(4), c.D1, 0), d2 = wv(o(5), c.D2, 0), d3 = wv(o(6), c.D3, 0);
  if (s < 0) { d1 = -d1; d2 = -d2; d3 = -d3; }
  if (c.nS < 0) {                                     // reciprocal charts (GZ, MZ): e = X1 / (q^g z), d35 = 1 / (r^2 q^g z), d23 = X5 q^6 / (q^g z); outputs En = X1, Sn = z, D3 = X5
    W z = wv(o(3), -c.S0, 2), iz = inv(z), x1 = wv(o(2)); d3 = wv(o(6), 6, 0) * wt(iz, 0, 2); if (s < 0) d3 = -d3;
    if (PER) { W a3 = -wt(P, 0, -2), ia3 = -wt(iP, 0, 2), ix = inv(x1), d3f = wv(o(6), 6, 2); if (s < 0) d3f = -d3f;
      if (PER == 1) return Inp{wv(gcst(1), 12, -2), wv(gcst(1), 0, -2), wv(gcst(1), -12, 2), A * ia3, inv(A) * a3, ia3, a3, wt(x1, 0, 2), wt(ix, 0, -2), z, iz, d3f, d2 * z, d1 * z};
      W ie = wt(z, 0, -2) * ix; return Inp{wv(gcst(1), -12, 0), wv(gcst(1), -12, 2), wv(gcst(1), 12, 0), inv(A), A, a3 * inv(A), ia3 * A, ie, x1 * wt(iz, 0, 2), wt(ix, 0, -2), wt(x1, 0, 2), d1 * ie, d3f * wt(ix, 0, -2), d2 * ie}; }
    return Inp{wv(gcst(1), 12, 0), wv(gcst(1), 0, 2), wv(gcst(1), -12, 0), A, inv(A), -wt(P, 0, -2), -wt(iP, 0, 2), x1 * wt(iz, 0, 2), wt(z, 0, -2) * inv(x1), iz, z, d1, d2, d3}; }
  if (PER) { W a2 = mulN(A, iO, c.nA), ia2 = mulN(inv(A), Oq, c.nA), a3 = -wt(P, 0, -2), ia3 = -wt(iP, 0, 2), f = mulN(S, iO, c.nS), h = mulN(inv(S), Oq, c.nS), ee = mulN(E, iO, c.nE), ie = mulN(inv(E), Oq, c.nE);
    if (PER == 1) return Inp{wv(gcst(1), 12, -2), wv(gcst(1), 0, -2), wv(gcst(1), -12, 2), a2 * ia3, ia2 * a3, ia3, a3, ee * h, f * ie, h, f, d3 * h, d2 * h, d1 * h};
    return Inp{wv(gcst(1), -12, 0), wv(gcst(1), -12, 2), wv(gcst(1), 12, 0), ia2, a2, a3 * ia2, ia3 * a2, ie, ee, f * ie, h * ee, d1 * ie, d3 * ie, d2 * ie}; }
  return Inp{wv(gcst(1), 12, 0), wv(gcst(1), 0, 2), wv(gcst(1), -12, 0), mulN(A, iO, c.nA), mulN(inv(A), Oq, c.nA), -wt(P, 0, -2), -wt(iP, 0, 2), mulN(E, iO, c.nE), mulN(inv(E), Oq, c.nE), mulN(S, iO, c.nS), mulN(inv(S), Oq, c.nS), d1, d2, d3};
}
static Vs pots(const Nw &N, int net) {
  if (net == 0) { El z = elim(N.w15, N.w25, N.w35, N.w12, N.w13, N.w23, N.c5, N.c1, N.c2, N.c3); return Vs{z.vab, z.vac, z.vbc, -z.vna, -z.vnb, -z.vnc, z.iS, z.iT}; }
  if (net == 1) { El z = elim(N.w12, N.w13, N.w15, N.w23, N.w25, N.w35, N.c1, N.c2, N.c3, N.c5); return Vs{z.vna, z.vnb, z.vab, z.vnc, z.vac, z.vbc, z.iS, z.iT}; }
  if (net == 2) { El z = elim(N.w12, N.w23, N.w25, N.w13, N.w15, N.w35, N.c2, N.c1, N.c3, N.c5); return Vs{-z.vna, z.vab, z.vnb, z.vac, z.vnc, z.vbc, z.iS, z.iT}; }
  El z = elim(N.w13, N.w23, N.w35, N.w12, N.w15, N.w25, N.c3, N.c1, N.c2, N.c5); return Vs{z.vab, -z.vna, -z.vnb, z.vac, z.vbc, z.vnc, z.iS, z.iT};
}
// ---------- cover of w in (0, inf) for one label
struct Seg { int k, i, d; D e; };
static inline D e2u(D x) { D f = floor(x); return ldexp(1 + (x - f), (int)std::max(-1000., std::min(1000., f))); }      // Lean's upper bound of 2^x
static thread_local int RWD = 0;
static D DA[NDR], DBb[NDR]; static bool DR[NDR], DI[NDR];
static void init_dir() { for (int t = 0; t < NDR; t++) { D x = cos(2 * M_PI * t / NDR), y = sin(2 * M_PI * t / NDR); DR[t] = x >= 0; DI[t] = y >= 0; DA[t] = round(fabs(x) * 1000) / 1000; DBb[t] = round(fabs(y) * 1000) / 1000; } }
struct Lg { D s0, s1, r0, r1; bool zs, zr; };
struct Poly { int n; int j[7]; const W *c[7]; };
static thread_local bool XON = false; static thread_local D XER[5][7];      // kwn=1: the kernel's rounding of each coefficient
static bool cover(const Poly *PS, int np, const Lg &L, std::vector<Seg> &out, D *score) {      // patch: the bounds of U0AN.CovV1, the smaller terms take at most O.top of the leading one
  static thread_local D lo[5][7][NDR]; const D INF = 1e300; out.clear();
  for (int k = 0; k < np; k++) for (int i = 0; i < PS[k].n; i++) { const G &g = PS[k].c[i]->a; if (g.bad) { for (int d = 0; d < NDR; d++) lo[k][i][d] = -INF; continue; } D dr = MGN * MGH * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * (nl(g.y) + nq(g.y) + MGE * g.f); if (XON) { dr += XER[k][i]; di += XER[k][i]; } const D rs_ = O.rsv * hypot(g.x[0], g.y[0]); for (int d = 0; d < NDR; d++) lo[k][i][d] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) - rs_; }
  struct Cn { int k, i, d, nL, nR; D aL[6], pL[6], aR[6], pR[6], eL[6], eR[6], rL[6], rR[6]; }; static thread_local std::vector<Cn> C; C.clear();
  for (int k = 0; k < np; k++) for (int i = 0; i < PS[k].n; i++) for (int d = 0; d < NDR; d++) { D X = lo[k][i][d]; if (!(X > 0)) continue; Cn c; c.k = k; c.i = i; c.d = d; c.nL = c.nR = 0; bool ok = true; D lX = log2(X);
        for (int m = 0; m < PS[k].n && ok; m++) { if (m == i) continue; D x = lo[k][m][d]; if (x >= 0) continue; if (x <= -INF) { ok = false; break; } int P = PS[k].c[m]->p - PS[k].c[i]->p, Q = PS[k].c[m]->q - PS[k].c[i]->q, J = PS[k].j[m] - PS[k].j[i]; D E0 = log2(-x) - lX, E = 0;
          if (P) { if (P < 0 && L.zs) { ok = false; break; } E += P * (P > 0 ? L.s1 : L.s0); } if (Q) { if (Q < 0 && L.zr) { ok = false; break; } E += Q * (Q > 0 ? L.r1 : L.r0); }
          if (J > 0) { c.aR[c.nR] = E + E0; c.eR[c.nR] = E; c.rR[c.nR] = -x / X; c.pR[c.nR++] = J; } else { c.aL[c.nL] = E + E0; c.eL[c.nL] = E; c.rL[c.nL] = -x / X; c.pL[c.nL++] = -J; } }
        if (ok) C.push_back(c); }
  D w0 = -INF; const D TOP = O.top; static thread_local std::vector<std::pair<D, int>> U; static thread_local std::vector<int> IX; IX.clear();
  // v19: the joint of two segments stood at the last point where the first one holds (the kernel refuses such a label by luck); now in the middle of the overlap, at most cap2 (log2) below that point
  // the later segment takes the cell (relation, term, direction) that reaches farthest back
  auto center = [&]() { if (!O.cen) return; const int M = (int)out.size(); for (int j = M - 2; j >= 0; j--) { const bool last = j + 1 == M - 1; const D W1 = last ? 0 : out[j + 1].e;
      auto hold = [&](const Cn &nx, long n) { const D w = n / 4096.; D l = 0; for (int m = 0; m < nx.nL; m++) { l += nx.rL[m] * e2u(nx.eL[m] - nx.pL[m] * w); if (l >= TOP) return false; } if (!last) for (int m = 0; m < nx.nR; m++) l += nx.rR[m] * e2u(nx.eR[m] + nx.pR[m] * W1); return l < TOP; };
      const long b = llround(out[j].e * 4096); if (!hold(C[IX[j + 1]], b)) continue; long lo = b - (long)(O.cap2 * 8192); if (j) lo = std::max(lo, (long)llround(out[j - 1].e * 4096) + 16); if (lo >= b) continue; long mn = b; int bz = IX[j + 1];
      auto back = [&](int z) { long a = lo, c = mn; if (hold(C[z], lo)) c = lo; else while (c - a > 1) { const long m = (a + c) / 2; if (hold(C[z], m)) c = m; else a = m; } if (c < mn) { mn = c; bz = z; } };
      back(bz); if (O.cen > 1) for (size_t z = 0; z < C.size() && mn > lo; z++) { if (last && C[z].nR) continue; if (hold(C[z], mn - 1)) back((int)z); }
      IX[j + 1] = bz; out[j + 1].k = C[bz].k; out[j + 1].i = C[bz].i; out[j + 1].d = C[bz].d; out[j].e = ((mn + b) / 2) / 4096.; } };
  for (int st = 0; st < 60; st++) { U.clear(); D least = w0 > -INF ? w0 + 16. / 4096 : -INF;
    for (size_t q = 0; q < C.size(); q++) { const Cn &c = C[q]; if (c.nL && w0 <= -INF) continue; D l = 0; for (int m = 0; m < c.nL; m++) l += c.rL[m] * e2u(c.eL[m] - c.pL[m] * w0); D Y = TOP - l; if (!(Y > 0)) continue;
      if (!c.nR) { out.push_back({c.k, c.i, c.d, 0}); IX.push_back((int)q); center(); if (score) *score = 0; return true; }
      D lY = log2(Y), ub = INF; for (int m = 0; m < c.nR; m++) ub = std::min(ub, (lY - c.aR[m]) / c.pR[m]); if (ub > least) U.push_back({-ub, (int)q}); }
    std::sort(U.begin(), U.end()); D best = least; int bi = -1;
    for (auto &z : U) { if (-z.first <= best) break; const Cn &c = C[z.second]; D l = 0; for (int m = 0; m < c.nL; m++) l += c.rL[m] * e2u(c.eL[m] - c.pL[m] * w0); D Y = TOP - l;
      auto ok = [&](long n) { D x = n / 4096., s = 0; for (int m = 0; m < c.nR; m++) s += c.rR[m] * e2u(c.eR[m] + c.pR[m] * x); return s < Y; };
      if (std::abs(z.first) > 1e5) continue; long hi = (long)floor(-z.first * 4096) + 1, a = hi - 1; long sp = 64; while (!ok(a)) { hi = a; a -= sp; sp *= 2; if (sp > 1e7) break; } if (!ok(a)) continue; while (hi - a > 1) { long m = (a + hi) / 2; if (ok(m)) a = m; else hi = m; }
      if (a / 4096. > best) { best = a / 4096.; bi = z.second; } }
    if (bi < 0) break; w0 = best; out.push_back({C[bi].k, C[bi].i, C[bi].d, w0}); IX.push_back(bi); }
  out.clear(); if (score) *score = 1; return false;
}
// cover after the substitution w = sigma^(sp/12) r^sq x, x > 0 : weights p += j sp, q += j sq; candidates from the balance of two terms of one polynomial
static long NSH = 0;
static bool coverS(const Cf &C0, const Lg &L, std::vector<Seg> &out, int *sh) {
  struct Tm { const W *c; int j; }; const Tm T[3][4] = {{{&C0.a0, 0}, {&C0.a3, 3}, {&C0.a4, 4}, {nullptr, 0}}, {{&C0.b0, 0}, {&C0.b1, 1}, {&C0.b2, 2}, {&C0.b3, 3}}, {{&C0.r0, 0}, {&C0.r1, 1}, {&C0.r2, 2}, {&C0.r4, 4}}};
  std::vector<int> SP, SQ; auto add = [](std::vector<int> &v, int x) { for (int y : v) if (y == x) return; v.push_back(x); }; SP.push_back(0); SQ.push_back(0);
  for (auto &t : T) for (int i = 0; i < 4; i++) for (int k = i + 1; k < 4; k++) { if (!t[i].c || !t[k].c) continue; int J = t[k].j - t[i].j; D a = (D)(t[i].c->p - t[k].c->p) / J, b = (D)(t[i].c->q - t[k].c->q) / J; if (L.zs) { add(SP, (int)floor(a)); add(SP, (int)ceil(a)); } if (L.zr) { add(SQ, (int)floor(b)); add(SQ, (int)ceil(b)); } }
  for (int sp : SP) for (int sq : SQ) { if (!sp && !sq) continue; Cf C = C0; auto S = [&](W &w, int j) { w.p += j * sp; w.q += j * sq; }; S(C.a3, 3); S(C.a4, 4); S(C.b1, 1); S(C.b2, 2); S(C.b3, 3); S(C.r1, 1); S(C.r2, 2); S(C.r4, 4);
    Poly PS[3] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}}; if (cover(PS, 3, L, out, nullptr)) { sh[0] = sp; sh[1] = sq; return true; } }
  return false;
}
static std::atomic<long> NRD{0};
struct Cd7 { W d[7]; };
static Cd7 relD(const Cf &C, const W &y0, const W &y1) { const W T3 = K(3); W y00 = y0 * y0, y11 = y1 * y1, y03 = y00 * y0, y13 = y11 * y1, z1 = y00 * y1, z2 = y0 * y11, c2 = C.b2 * C.b2, e2 = C.b3 * C.b3; Cd7 o;
  o.d[0] = C.a3 * y03; o.d[1] = C.a4 * y03 + T3 * (C.a3 * z1); o.d[2] = T3 * (C.a4 * z1) + T3 * (C.a3 * z2); o.d[3] = (T3 * (C.a4 * z2) + C.a3 * y13) - c2 * C.b2; o.d[4] = C.a4 * y13 - T3 * (c2 * C.b3); o.d[5] = -(T3 * (C.b2 * e2)); o.d[6] = -(e2 * C.b3); return o; }
// cover with A, B, R, D;  weights shifted as in coverS (sp, sq tried from the balance of two terms)
static std::atomic<long> NRK{0}, NRN{0}; static thread_local int REF = 0, RNF = 0, FVM = 0;
static thread_local Cd7 KSW;      // the polynomial k = 3 of the last accepted cover (for the shift of w)
static bool coverD(const Cf &C0, const Cd7 &K0, const Lg &L, std::vector<Seg> &out, int *sh) {
  struct Tm { const W *c; int j; }; const Tm T[4][7] = {{{&C0.a0, 0}, {&C0.a3, 3}, {&C0.a4, 4}}, {{&C0.b0, 0}, {&C0.b1, 1}, {&C0.b2, 2}, {&C0.b3, 3}}, {{&C0.r0, 0}, {&C0.r1, 1}, {&C0.r2, 2}, {&C0.r4, 4}}, {{&K0.d[0], 0}, {&K0.d[1], 1}, {&K0.d[2], 2}, {&K0.d[3], 3}, {&K0.d[4], 4}, {&K0.d[5], 5}, {&K0.d[6], 6}}};
  std::vector<int> SP(1, 0), SQ(1, 0); auto add = [](std::vector<int> &v, int x) { for (int y : v) if (y == x) return; v.push_back(x); };
  if (L.zs || L.zr) for (auto &t : T) for (int i = 0; i < 7; i++) for (int k = i + 1; k < 7; k++) { if (!t[i].c || !t[k].c) continue; int J = t[k].j - t[i].j; D a = (D)(t[i].c->p - t[k].c->p) / J, b = (D)(t[i].c->q - t[k].c->q) / J; if (L.zs) { add(SP, (int)floor(a)); add(SP, (int)ceil(a)); } if (L.zr) { add(SQ, (int)floor(b)); add(SQ, (int)ceil(b)); } }
  for (int sp : SP) for (int sq : SQ) { Cf C = C0; Cd7 G7 = K0; auto S = [&](W &w, int j) { w.p += j * sp; w.q += j * sq; }; S(C.a3, 3); S(C.a4, 4); S(C.b1, 1); S(C.b2, 2); S(C.b3, 3); S(C.r1, 1); S(C.r2, 2); S(C.r4, 4); for (int j = 1; j < 7; j++) S(G7.d[j], j);
    Poly PS[4] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}, {7, {0, 1, 2, 3, 4, 5, 6}, {&G7.d[0], &G7.d[1], &G7.d[2], &G7.d[3], &G7.d[4], &G7.d[5], &G7.d[6]}}}; if (cover(PS, 4, L, out, nullptr)) { sh[0] = sp; sh[1] = sq; KSW = K0; return true; } }
  return false; }
static bool coverC(const Cf &C0, const W *K0, const Lg &L, std::vector<Seg> &out, int *sh) {
  struct Tm { const W *c; int j; }; const Tm T[4][4] = {{{&C0.a0, 0}, {&C0.a3, 3}, {&C0.a4, 4}}, {{&C0.b0, 0}, {&C0.b1, 1}, {&C0.b2, 2}, {&C0.b3, 3}}, {{&C0.r0, 0}, {&C0.r1, 1}, {&C0.r2, 2}, {&C0.r4, 4}}, {{&K0[0], 0}, {&K0[1], 1}, {&K0[2], 2}, {&K0[3], 3}}};
  std::vector<int> SP(1, 0), SQ(1, 0); auto add = [](std::vector<int> &v, int x) { for (int y : v) if (y == x) return; v.push_back(x); };
  if (L.zs || L.zr) for (auto &t : T) for (int i = 0; i < 4; i++) for (int k = i + 1; k < 4; k++) { if (!t[i].c || !t[k].c) continue; int J = t[k].j - t[i].j; D a = (D)(t[i].c->p - t[k].c->p) / J, b = (D)(t[i].c->q - t[k].c->q) / J; if (L.zs) { add(SP, (int)floor(a)); add(SP, (int)ceil(a)); } if (L.zr) { add(SQ, (int)floor(b)); add(SQ, (int)ceil(b)); } }
  for (int sp : SP) for (int sq : SQ) { Cf C = C0; W K[4] = {K0[0], K0[1], K0[2], K0[3]}; auto S = [&](W &w, int j) { w.p += j * sp; w.q += j * sq; }; S(C.a3, 3); S(C.a4, 4); S(C.b1, 1); S(C.b2, 2); S(C.b3, 3); S(C.r1, 1); S(C.r2, 2); S(C.r4, 4); for (int j = 1; j < 4; j++) S(K[j], j);
    Poly PS[4] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}, {4, {0, 1, 2, 3}, {&K[0], &K[1], &K[2], &K[3]}}}; if (cover(PS, 4, L, out, nullptr)) { sh[0] = sp; sh[1] = sq; for (int j = 0; j < 7; j++) KSW.d[j] = j < 4 ? K0[j] : ::K(0); return true; } }
  return false; }
static void etaN(const Ed &E, const Ms &M, int f, W &h1, W &hc) { W k2, k3; if (f == 0) { k2 = -(E.r3 * (E.g13 - E.g23)); k3 = (((E.g12 * (K(1) + E.r2)) + (E.r3 * E.g23)) + (M.mu * E.e3)) - M.la; } else { k2 = (((E.g13 * (K(1) + E.r3)) + (E.r2 * E.g23)) + (M.mu * E.f3)) - M.la; k3 = -(E.r2 * (E.g12 - E.g23)); }
  h1 = ((E.r2 * E.g12) * k2) + ((E.r3 * E.g13) * k3); hc = ((E.r2 * (E.g12 - E.e3)) * k2) + ((E.r3 * (E.g13 - E.f3)) * k3); }
static void relNw(const Lt2 &L, const Cf &C, const W &U, const W &h1, const W &hc, const W &r, const W &z, const W &al, W *n) { const W T3 = K(3), T2_ = K(2); W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, P = (om * L.ie2) * ((L.t * hc) - (at3 * h1)), q0 = L.E22 * (hc * U), q1 = L.E22 * (L.t0 + r * L.t1);
  W P2 = P * P, P3 = P2 * P, q3 = (q0 * q0) * q0, q13 = (q1 * q1) * q1, x = T3 * ((P2 * q0) * q1); const W &a3 = C.a3, &a4 = C.a4, &b2 = C.b2, &b3 = C.b3; W b22 = b2 * b2, b33 = b3 * b3;
  n[0] = ((a3 * a3) * q3) + ((P3 * ((a3 * q13) - (b22 * b2))) + (x * (a3 * b2))); n[1] = ((T2_ * (a3 * a4)) * q3) + ((P3 * ((a4 * q13) - (T3 * (b22 * b3)))) + (x * ((a3 * b3) + (a4 * b2)))); n[2] = ((a4 * a4) * q3) + ((x * (a4 * b3)) - (P3 * (T3 * (b2 * b33)))); n[3] = -(P3 * (b33 * b3)); }
static Cd7 relK7(const Lt2 &L, const LEx &X, const Cf &C, const W &T, const W &r, const W &z, const W &al) { const W T3 = K(3), T2_ = K(2); W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, V = L.t * L.yc - at3 * L.y1, c0 = om * (X.s32 * V), g = -(((T3 * (at3 * (L.mu * L.lw2))) * (L.s0 + rz * L.s1)) * T), Yh = L.t0 + r * L.t1;
  W k0 = C.a3 * L.ycU - (c0 * c0) * C.b3, k1 = C.a3 * Yh + C.a4 * L.ycU, k2 = C.a4 * Yh, g3 = (g * g) * g, k00 = k0 * k0, k11 = k1 * k1, k22 = k2 * k2; Cd7 q;
  q.d[0] = k00 * k0; q.d[1] = T3 * (k00 * k1); q.d[2] = T3 * (k00 * k2 + k0 * k11); q.d[3] = (K(6) * ((k0 * k1) * k2) + k11 * k1) - g3 * (C.a3 * C.a3); q.d[4] = T3 * (k0 * k22 + k11 * k2) - T2_ * (g3 * (C.a3 * C.a4)); q.d[5] = T3 * (k1 * k22) - g3 * (C.a4 * C.a4); q.d[6] = k22 * k2; return q; }
static bool cover4(const Poly *PS, const Lg &L, std::vector<Seg> &out) { return cover(PS, 4, L, out, nullptr); }
// smallest W0 (log2) such that [W0, oo) is covered; -INF: everything
static D coverR(const Poly *PS, int np, const Lg &L, std::vector<Seg> &out) {
  const D INF = 1e300, TOP = 1 - 1e-5; out.clear(); D w1 = INF; bool any = false;
  struct Cn { int k, i, d, nL, nR; D aL[6], pL[6], aR[6], pR[6]; }; static thread_local std::vector<Cn> C; C.clear();
  for (int k = 0; k < np; k++) { D lo[7]; for (int d = 0; d < NDR; d++) { for (int i = 0; i < PS[k].n; i++) { const G &g = PS[k].c[i]->a; if (g.bad) { lo[i] = -INF; continue; } D dr = MGN * MGH * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * (nl(g.y) + nq(g.y) + MGE * g.f); lo[i] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) - O.rsv * hypot(g.x[0], g.y[0]); }
      for (int i = 0; i < PS[k].n; i++) { D X = lo[i]; if (!(X > 0)) continue; Cn c; c.k = k; c.i = i; c.d = d; c.nL = c.nR = 0; bool ok = true; D lX = log2(X);
        for (int m = 0; m < PS[k].n && ok; m++) { if (m == i) continue; D x = lo[m]; if (x >= 0) continue; if (x <= -INF) { ok = false; break; } int P = PS[k].c[m]->p - PS[k].c[i]->p, Q = PS[k].c[m]->q - PS[k].c[i]->q, J = PS[k].j[m] - PS[k].j[i]; D E = log2(-x) - lX;
          if (P) { if (P < 0 && L.zs) { ok = false; break; } E += P * (P > 0 ? L.s1 : L.s0); } if (Q) { if (Q < 0 && L.zr) { ok = false; break; } E += Q * (Q > 0 ? L.r1 : L.r0); }
          if (J > 0) { c.aR[c.nR] = E; c.pR[c.nR++] = J; } else { c.aL[c.nL] = E; c.pL[c.nL++] = -J; } }
        if (ok) C.push_back(c); } } }
  for (int st = 0; st < 60; st++) { D best = any ? w1 - 16. / 4096 : INF; int bi = -1; bool all = false;
    for (size_t q = 0; q < C.size(); q++) { const Cn &c = C[q]; if (c.nR && !any) continue; D l = 0; for (int m = 0; m < c.nR; m++) l += exp2(c.aR[m] + c.pR[m] * w1); D Y = TOP - l; if (!(Y > 0)) continue;
      if (!c.nL) { all = true; bi = q; break; }
      D lY = log2(Y), lb = -INF; for (int m = 0; m < c.nL; m++) lb = std::max(lb, (c.aL[m] - lY) / c.pL[m]); if (lb >= best) continue;
      if (c.nL > 1) { D b = -INF, lY2 = lY - log2(c.nL); for (int m = 0; m < c.nL; m++) b = std::max(b, (c.aL[m] - lY2) / c.pL[m]); D a = lb; for (int it = 0; it < 14; it++) { D x = (a + b) / 2, z = 0; for (int m = 0; m < c.nL; m++) z += exp2(c.aL[m] - c.pL[m] * x); if (z < Y) b = x; else a = x; } lb = b; }
      if (lb < best) { best = lb; bi = q; } }
    if (all) { out.push_back({C[bi].k, C[bi].i, C[bi].d, -INF}); return -INF; }
    if (bi < 0) break; w1 = (ceil(best * 4096) + 1) / 4096; any = true; out.push_back({C[bi].k, C[bi].i, C[bi].d, w1}); }
  return any ? w1 : INF;
}
// magnitudes 2^l sigma^p r^q
struct Mg { D l, p, q; };
static inline Mg mup(const W &a) { return {a.a.bad ? 1e300 : log2(hypot(mgR(a.a), mgI(a.a))), (D)a.p, (D)a.q}; }
static inline Mg mlo(const W &a) { D b = 0; if (!a.a.bad) { const G &g = a.a; D dr = MGN * MGH * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * (nl(g.y) + nq(g.y) + MGE * g.f); for (int d = 0; d < NDR; d++) b = std::max(b, (DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di)) / 1.0015); } return {b > 0 ? log2(b) : -1e300, (D)a.p, (D)a.q}; }
static inline Mg operator*(const Mg &a, const Mg &b) { return {a.l + b.l, a.p + b.p, a.q + b.q}; }
static inline Mg mpow(const Mg &a, D n) { return {a.l * n, a.p * n, a.q * n}; }
static inline D msup(const Mg &a, const Lg &L) { D l = a.l; if (fabs(a.p) > 1e-9) { if (a.p < 0 && L.zs) return 1e300; l += a.p * (a.p > 0 ? L.s1 : L.s0); } if (fabs(a.q) > 1e-9) { if (a.q < 0 && L.zr) return 1e300; l += a.q * (a.q > 0 ? L.r1 : L.r0); } return l; }
struct Ex { W ka, E, T, ycU, Yh, a3, a4, b3, be2, V; };       // letters of the test near E = 0
// 0 < x <= 2^W0: A = - (ka E)^3 + x^3 (a3 + a4 x) = 0 and B = - ka E^3 (ycU + Yh x) - T E^2 be2 x^2 + b3 x^3 = 0 impossible?
static bool testE(const Ex &e, D W0, const Lg &L) {
  if (e.b3.a.bad || e.ka.a.bad) return false; W Dq = e.a3 * e.ycU - e.b3 * (e.ka * e.ka); Mg a3 = mlo(e.a3); if (a3.l < -1e299) return false;
  D rho = 0; if (W0 > -1e299) { rho = exp2(msup(mup(e.a4) * mpow(a3, -1), L) + W0); if (!(rho < .99)) return false; }
  Mg am = a3; am.l += log2(1 - rho); Mg c = mup(e.ka) * mpow(am, -1. / 3), X = mlo(e.ka * Dq); if (X.l < -1e299) return false; Mg iX = mpow(X, -1), k = mup(e.E) * c * iX;
  D z = exp2(msup(k * mup(e.a3 * (e.ka * e.Yh)), L)) + exp2(msup(k * c * mup(e.a3 * (e.T * e.be2)), L)) + exp2(msup(k * c * c * c * mup(e.b3 * e.a4), L)); return z < .999;
}
// letter M: the box of mu misses the positive real axis (a direction n with Re n <= 0 and Re (n mu) > 0)
static int negdirI(const W &a) { if (a.a.bad) return -1; const G &g = a.a; D dr = MGN * MGH * MGDZ * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * MGDZ * (nl(g.y) + nq(g.y) + MGE * g.f), b = 0; int k = -1; for (int d = 0; d < NDR; d++) if (!DR[d] || DA[d] == 0) { D v = DA[d] * (-g.x[0] - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); if (v > b) { b = v; k = d; } } return k; }
static bool negdir(const W &a) { if (a.a.bad) return false; const G &g = a.a; D dr = MGN * MGH * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * (nl(g.y) + nq(g.y) + MGE * g.f); for (int d = 0; d < NDR; d++) if (!DR[d] || DA[d] == 0) if (DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) > 0) return true; return false; }
// ---------- one box
// rule W , label 1 only: om, at3 = +-(1 + r)^3 and t (1 + r) are real, so A = 0 with w > 0 makes om^3 be^3 / wl = w^3 (at3 + t (1 + r) w) real: closed when be^3 conj(wl) misses the real axis (for al > 0: misses the positive half axis)
static long NPH = 0;
static W wcj(W a) { for (int i = 0; i < 10; i++) a.a.y[i] = -a.a.y[i]; return a; }
static bool rulW(const Lt2 &L, const W &r, const W &al) {
  W o = K(1) + r, orz = o * o, at3 = orz * al, V = L.t * L.yc - at3 * L.y1, be = L.ie2 * V, oz3 = (orz * orz) * orz, wl = (((K(27) * (L.mu * L.lw2)) * (L.la * (L.w2 * L.w2))) * oz3) * L.T3, z = ((be * be) * be) * inv(wl); if (z.a.bad) return false;
  const G &g = z.a; D dr = MGN * MGH * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * (nl(g.y) + nq(g.y) + MGE * g.f); if (fabs(g.y[0]) > di * 1.03) { RWD = g.y[0] > 0 ? NDR / 4 : 3 * NDR / 4; return true; } if (al.a.x[0] < 0) return false;
  D bv = .02 * hypot(g.x[0], g.y[0]); RWD = -1; for (int d = 0; d < NDR; d++) if (!DR[d]) { D v = DA[d] * (-g.x[0] - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); if (v > bv) { bv = v; RWD = d; } } return RWD >= 0; }
// rule T , label 1, for boxes near tau = 1 where om = 1 - r^2 is small.  A = - om^3 be^3 + wl w^3 (at3 + t o w).   [W0, oo) by segments of A, B, R (coverR);
// w <= x0 om: be^3 leads in A / om^3 (at3 x^3 + om t o x^4, x = w / om);   x0 om <= w <= W0: r1* = r1 + om rho0 kap leads in R / w = r1* + r2 w + r4 w^3,  r0 = om^2 rho0, kap = om / w in (0, 1 / x0]
static long NT1 = 0;
static inline D dlo(const W &a, int d) { const G &g = a.a; if (g.bad) return -1e300; D dr = MGN * MGH * (nl(g.x) + nq(g.x) + MGE * g.e), di = MGN * MGH * (nl(g.y) + nq(g.y) + MGE * g.f); return DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) - O.rsv * hypot(g.x[0], g.y[0]); }
static inline D wsp(int P, int Q, const Lg &L) { D e = 0; if (P) { if (P < 0 && L.zs) return 1e300; e += P * (P > 0 ? L.s1 : L.s0); } if (Q) { if (Q < 0 && L.zr) return 1e300; e += Q * (Q > 0 ? L.r1 : L.r0); } return e; }
static bool rulT(const Lt2 &L, const W &r, const W &al, const Cf &C, D W0, const Lg &Lq) {
  if (!(W0 < 1e299)) return false; if (W0 < -1e299) return true;
  W o = K(1) + r, orz = o * o, at3 = orz * al, V = L.t * L.yc - at3 * L.y1, be = L.ie2 * V, oz3 = (orz * orz) * orz, wl = (((K(27) * (L.mu * L.lw2)) * (L.la * (L.w2 * L.w2))) * oz3) * L.T3, om = K(1) - r * r, b3 = (be * be) * be, a3 = at3 * wl, a4 = ((L.t * o) * wl) * om, S = L.s0 + r * L.s1, r0 = -(((om * S) * b3) * L.E22); if (b3.a.bad || a3.a.bad || a4.a.bad || r0.a.bad || C.r1.a.bad || C.r2.a.bad || C.r4.a.bad) return false;
  D x0 = -1e300; for (int d = 0; d < NDR; d++) { D X = dlo(-b3, d); if (!(X > 0)) continue; D e3 = -dlo(a3, d), e4 = -dlo(a4, d), g3 = 0, g4 = 0; if (e3 > 0) { D e = wsp(a3.p - b3.p, a3.q - b3.q, Lq); if (e > 1e299) continue; g3 = log2(e3) + e - log2(X); } else g3 = -1e300; if (e4 > 0) { D e = wsp(a4.p - b3.p, a4.q - b3.q, Lq); if (e > 1e299) continue; g4 = log2(e4) + e - log2(X); } else g4 = -1e300;
    D a = -900, b = 900; for (int it = 0; it < 40; it++) { D x = (a + b) / 2; if (exp2(g3 + 3 * x) + exp2(g4 + 4 * x) < 1 - 1e-4) a = x; else b = x; } x0 = std::max(x0, a); }
  if (x0 < -899) return false;
  G kg = gcst(0.5); kg.e = 0.5; W kap = wv(kg);                                  // kap x0 in [0, 1]
  for (int d = 0; d < NDR; d++) { D X = dlo(C.r1, d); if (!(X > 0)) continue; D s = 0; auto in = [&](const W &m, D ex) { D v = -dlo(m, d); if (!(v > 0)) return; D e = wsp(m.p - C.r1.p, m.q - C.r1.q, Lq); s += e > 1e299 ? 1e300 : exp2(std::min(900., log2(v) + e + ex)); }; in(r0 * kap, -x0); in(C.r2, W0); in(C.r4, 3 * W0); if (s < X * (1 - 1e-4)) return true; }
  return false;
}
// rule E : E eliminated.  With P = S3^2 V, be = P E, ob = om P E:  A = 0 gives ob^3 = wl w^3 (at3 + to w), so |ob| <= rho w, rho^3 = |wl| (|at3| + to W0), and
//   (om P)^2 B / w^3 = C0 + C1 w + C2 w^2 - 3 at3 mlw S T ob^2 / w + om P ob mlw om (V mu q1T - 3 T h) - 3 mlw to S T ob^2,
//   C0 = -(wl at3 ycU + (om P)^2 mlw om V mu lTh),  C1 = -wl (at3 Yh + to ycU),  C2 = -wl to Yh        (X3 = q1T E - lTh,  g = V mu X3 - 3 T E h,  h = (at3 - t) mF0 + tF0):   no E in C0, C1, C2; the rest by sizes.  On (0, W0]; [W0, oo) by segments.
struct E2In { W t, mu, mlw, wl0, T, S32, q1T, lTh, mF0, tF0; W l, e1, l1, W1, r123, lam, Thr; bool cub = false; };
static long NE2 = 0;
static inline W wup(const W &m) { W r = m; D h = mup(m).l; if (h > 1000 || m.a.bad) { r.a = gbad(); return r; } r.a = gcst(0); r.a.e = r.a.f = h < -1000 ? 0 : exp2(h) * 1.0000001; r.a.re = false; return r; }
static bool rulE(const E2In &I, const Lt2 &L, const W &r, const W &z, const W &al, D W0, const Lg &Lq) {
  if (W0 < -1e299) return true; W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, to = L.t * o, S = L.s0 + rz * L.s1, Yh = L.t0 + r * L.t1, V = L.t * L.yc - at3 * L.y1, wl = I.wl0 * ((orz * orz) * orz), omP = om * (I.S32 * V);
  W C0 = -(((wl * at3) * L.ycU) + (((omP * omP) * (I.mlw * om)) * (V * I.mu)) * I.lTh), C1 = -(wl * (at3 * Yh + to * L.ycU)), C2 = -(wl * (to * Yh)), h = (at3 - I.t) * I.mF0 + I.tF0;
  if (C0.a.bad || C1.a.bad || C2.a.bad || h.a.bad) return false; bool inf = !(W0 < 1e299); D A = log2(exp2(mup(at3).l) + exp2(mup(to).l) * (inf ? 1 : exp2(std::min(900., W0))));      // |at3 + to w| <= 2^A (w <= W0);  inf: <= 2^A max(1, w)
  Mg wlu = mup(wl), rho = {(wlu.l + A) / 3, wlu.p / 3., wlu.q / 3.}; Mg s4 = mup((((K(3) * at3) * I.mlw) * S) * I.T) * rho * rho, s5 = mup((omP * (I.mlw * om)) * ((V * I.mu) * I.q1T - (K(3) * I.T) * h)) * rho, s6 = mup((((K(3) * to) * I.mlw) * S) * I.T) * rho * rho;
  auto wsd = [&](const Mg &m, const W &c) { D P = m.p - c.p, Q = m.q - c.q, e = m.l; if (fabs(P) > 1e-9) { if (P < 0 && Lq.zs) return 1e300; e += P * (P > 0 ? Lq.s1 : Lq.s0); } if (fabs(Q) > 1e-9) { if (Q < 0 && Lq.zr) return 1e300; e += Q * (Q > 0 ? Lq.r1 : Lq.r0); } return e; };
  const W *c[3] = {&C0, &C1, &C2}; struct Cq { D l0[3], r1, r2, f4; int i; }; D w0 = -1e300; D lim = inf ? 1e300 : W0;
  // one segment (w0, w1]: leading term i in direction d:  lo_i w^i > sum of the others at the worst end
  auto good = [&](int i, int d, D X, D a, D b) { D s = 0; for (int m = 0; m < 3; m++) { if (m == i) continue; D v = -dlo(*c[m], d); if (!(v > 0)) continue; D e = wsp(c[m]->p - c[i]->p, c[m]->q - c[i]->q, Lq); if (e > 1e299) return false; int J = m - i; D x = J > 0 ? b : a; if (x < -1e299) return false; if (x > 1e299) return false; s += exp2(std::min(900., log2(v) + e + J * x)); }
    auto add = [&](const Mg &m, D j, D up) { D e = wsd(m, *c[i]); if (e > 1e299) return false; D J = j - i, x = J > 0 ? b : a; if (J != 0 && fabs(x) > 1e299) return false; s += exp2(std::min(900., e + J * x + up)); return true; }; D g = inf ? std::max(0., b) : 0; if (g > 1e299) return false;
    if (!add(s4, 1, 2 * g / 3) || !add(s5, 1, g / 3) || !add(s6, 2, 2 * g / 3)) return false; return s < X * (1 - 1e-4); };
  for (int st = 0; st < 24; st++) { D best = w0; for (int i = 0; i < 3; i++) { if (i > 0 && w0 < -1e299) break; for (int d = 0; d < NDR; d++) { D X = dlo(*c[i], d); if (!(X > 0)) continue; if (lim < 1e299 && good(i, d, X, w0, lim)) return true; D a = w0 < -1e299 ? -900 : w0, b = std::min(lim, 900.); if (!good(i, d, X, w0, a + 1e-3)) continue; D p = a + 1e-3, q = b; for (int it = 0; it < 26; it++) { D m = (p + q) / 2; if (good(i, d, X, w0, m)) p = m; else q = m; } best = std::max(best, p); } }
    if (!(best > w0 + 4e-3)) return false; w0 = best; if (w0 > 890) return false; }
  return false;
}
// generic segments: |sum c_m w^{j_m}| > sum of the size terms s_k w^{e_k} on (0, W0]
static bool coverP(const std::vector<std::pair<int, const W *>> &C, const std::vector<std::pair<D, Mg>> &Sz, D W0, const Lg &Lq) {
  for (auto &p : C) if (p.second->a.bad) return false; auto wsd = [&](const Mg &m, const W &c) { D P = m.p - c.p, Q = m.q - c.q, e = m.l; if (fabs(P) > 1e-9) { if (P < 0 && Lq.zs) return 1e300; e += P * (P > 0 ? Lq.s1 : Lq.s0); } if (fabs(Q) > 1e-9) { if (Q < 0 && Lq.zr) return 1e300; e += Q * (Q > 0 ? Lq.r1 : Lq.r0); } return e; };
  auto good = [&](int i, int d, D X, D a, D b) { D s = 0; const W &c = *C[i].second; int ji = C[i].first; for (size_t m = 0; m < C.size(); m++) { if ((int)m == i) continue; D v = -dlo(*C[m].second, d); if (!(v > 0)) continue; D e = wsp(C[m].second->p - c.p, C[m].second->q - c.q, Lq); if (e > 1e299) return false; int J = C[m].first - ji; D x = J > 0 ? b : a; if (fabs(x) > 1e299) return false; s += exp2(std::min(900., log2(v) + e + J * x)); }
    for (auto &p : Sz) { D e = wsd(p.second, c); if (e > 1e299) return false; if (e < -1e299) continue; D J = p.first - ji, x = J > 0 ? b : a; if (J != 0 && fabs(x) > 1e299) return false; s += exp2(std::min(900., e + (J != 0 ? J * x : 0))); } return s < X * (1 - 1e-4); };
  D w0 = -1e300, lim = W0; if (lim > 1e299) lim = 400;
  for (int st = 0; st < 24; st++) { D best = w0; for (size_t i = 0; i < C.size(); i++) { if (C[i].first > 0 && w0 < -1e299) continue; for (int d = 0; d < NDR; d++) { D X = dlo(*C[i].second, d); if (!(X > 0)) continue; if (good(i, d, X, w0, lim)) return true; D a = w0 < -1e299 ? -900 : w0; if (!good(i, d, X, w0, a + 1e-3)) continue; D p = a + 1e-3, q = lim; for (int it = 0; it < 28; it++) { D m = (p + q) / 2; if (good(i, d, X, w0, m)) p = m; else q = m; } best = std::max(best, p); } }
    if (!(best > w0 + 4e-3)) return false; w0 = best; }
  return false;
}
static long NE3 = 0;
static inline Mg mgadd(const Mg &a, const Mg &b, const Lg &L) { D P = b.p - a.p, Q = b.q - a.q; if (a.l < -1e299) return b; if (b.l < -1e299) return a; if (P < 0 || (fabs(P) < 1e-9 && Q < 0)) return mgadd(b, a, L); D e = b.l + (P > 0 ? P * L.s1 : 0); if (Q > 0) e += Q * L.r1; else if (Q < 0) { if (L.zr) return {1e300, a.p, a.q}; e += Q * L.r0; } D m = std::max(a.l, e), k = std::min(a.l, e); return {m + log2(1 + exp2(k - m)), a.p, a.q}; }
// rule E, cubed: C0 + C5 X + eps = 0 with X = ob, X^3 = wl w^3 (at3 + to w), so C0^3 + C5^3 wl (at3 w^3 + to w^4) = - ((C0 + eps)^3 - C0^3)
static bool rulE3(const E2In &I, const Lt2 &L, const W &r, const W &z, const W &al, D W0, const Lg &Lq) {
  if (W0 < -1e299) return true; if (!I.cub || !(W0 < 1e299)) return false; W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, to = L.t * o, S = L.s0 + rz * L.s1, Yh = L.t0 + r * L.t1, V = L.t * L.yc - at3 * L.y1, wl = I.wl0 * ((orz * orz) * orz), omP = om * (I.S32 * V), Vm = V * I.mu, am = (at3 - I.t) * I.mu, mo = I.mlw * om;
  W h0 = I.l * (I.t * I.l1 - am * I.e1), h1 = I.W1 * (am - I.t * I.r123), C0 = -(((wl * at3) * L.ycU) + (((omP * omP) * mo) * (Vm * I.l)) * I.Thr), C5 = (omP * mo) * (Vm * (I.q1T + (K(5) * I.l) * (I.lam * I.T)) - (K(3) * I.T) * h0), C1 = wl * (at3 * Yh + to * L.ycU), C2 = wl * (to * Yh);
  if (C0.a.bad || C5.a.bad || C1.a.bad || C2.a.bad || h1.a.bad) return false; D A = log2(exp2(mup(at3).l) + exp2(mup(to).l) * exp2(std::min(900., W0))); Mg wlu = mup(wl), rho = {(wlu.l + A) / 3, wlu.p / 3., wlu.q / 3.}, r2 = rho * rho;
  Mg s1 = mgadd(mup(C1), mup((((K(3) * at3) * I.mlw) * S) * I.T) * r2, Lq), s2 = mgadd(mup(C2), mgadd(mup((((K(3) * to) * I.mlw) * S) * I.T) * r2, mup((K(3) * mo) * (I.T * h1)) * r2, Lq), Lq), c0 = mup(C0); Mg k3 = {log2(3.), 0, 0}, k6 = {log2(6.), 0, 0};
  W D0 = (C0 * C0) * C0, D5 = ((C5 * C5) * C5) * wl, D3 = D5 * at3, D4 = D5 * to;
  std::vector<std::pair<D, Mg>> Sz = {{1, k3 * c0 * c0 * s1}, {2, k3 * c0 * c0 * s2}, {2, k3 * c0 * s1 * s1}, {3, k6 * c0 * s1 * s2}, {3, s1 * s1 * s1}, {4, k3 * c0 * s2 * s2}, {4, k3 * s1 * s1 * s2}, {5, k3 * s1 * s2 * s2}, {6, s2 * s2 * s2}};
  if (DBG) { auto q = [&](const char *n, const W &x) { fprintf(DBG, " %s %.1f..%.1f[%d,%d]", n, std::max(-999., mlo(x).l), std::min(999., mup(x).l), x.p, x.q); }; fprintf(DBG, "\n   rule E3 z%+.1f al%+.1f W0 %.2f |", z.a.y[0], al.a.x[0], W0); q("C0", C0); q("C5", C5); q("wl", wl); q("Thr", I.Thr); q("lam", I.lam); fprintf(DBG, " s1 %.1f[%.0f,%.0f] s2 %.1f[%.0f,%.0f] rho %.1f[%.1f,%.1f]", s1.l, s1.p, s1.q, s2.l, s2.p, s2.q, rho.l, rho.p, rho.q); q("D0", D0); q("D3", D3); }
  return coverP({{0, &D0}, {3, &D3}, {4, &D4}}, Sz, W0, Lq);
}
#include "size_rule.h"
// rule L : boxes where la = 1/m1 runs through 0, all numbers with T0, P0 (no la in them).  w = v / m, m = |la|^(1/2) in (0, m1]:  sizes
//   A: |a0|, |at3 wl0| m v^3, |to wl0| v^4;   B m: |b0| m, |b1| v, |b2~| m v^2, |b3~| v^3;   R: |r0|, |r1~| m v, |r2~| v^2, |r4~| v^4      (~ : la taken out);  one term larger than the others on each segment of v
static long NRL = 0;
struct RLin { W t, mu, w2, T, E, ie2, yc, y1, s0, s1, t0, t1, ycU, X3, h, ET, q1T, lTh; Mg la; W mF, tF; };
static bool rulL(const RLin &I, const W &r, const W &z, const W &al, const Lg &L) {
  if (I.la.l > 1e299) return false; D lm = I.la.l + wsup((int)I.la.p, (int)I.la.q, L); if (lm > 200) return false; lm /= 2;               // log2 of the largest m
  W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, V = I.t * I.yc - at3 * I.y1, to = I.t * o, S = I.s0 + rz * I.s1, Yh = I.t0 + r * I.t1;
  NI nV = ni(V), nmu = ni(I.mu), nw = ni(I.w2), nT = ni(I.T), nE = ni(I.E), be = ni(I.ie2) * nV, nom = ni(om), nat = ni(at3), nto = ni(to), o3 = npw(ni(orz), 3), nS = ni(S), nY = ni(Yh), nyU = ni(I.ycU), E2 = npw(nE, 2), T2 = npw(nT, 2), ob = nom * be;
  W Vm = V * I.mu; NI nX = best(ni(I.X3), nsub(ni(I.q1T), ni(I.lTh), L), L), g1 = ni(Vm) * nX; W h = I.h; NI g2 = nk(3) * ni(I.ET) * ni(h); W gW = Vm * I.X3 - (K(3) * I.ET) * h; NI ng = best(ni(gW), best(nsub(g2, g1, L), nsub(g1, g2, L), L), L);
  W sW = ((K(3) * to) * S) * ((I.T * I.E) * I.E); NI n3 = nk(3) * nto * nS * nT * E2, ngo = nom * ng, nb3 = best(ni(om * gW - sW), best(nsub(n3, ngo, L), nsub(ngo, n3, L), L), L);
  NI wl0 = nk(27) * nmu * npw(nw, 3) * o3 * npw(nT, 3), w90 = nk(9) * npw(nw, 2) * o3 * be * T2 * E2;
  struct Q3 { int n; int j[4], m[4]; NI c[4]; } P[3] = {{3, {0, 3, 4}, {0, 1, 0}, {npw(ob, 3), nat * wl0, nto * wl0}}, {4, {0, 1, 2, 3}, {1, 0, 1, 0}, {ob * E2 * nyU, ob * E2 * nY, nk(3) * nat * nmu * nw * nS * nT * E2, nmu * nw * nb3}},
    {4, {0, 1, 2, 4}, {0, 1, 0, 0}, {npw(nom, 2) * nS * npw(be, 3) * E2, w90 * nyU, w90 * nY, nk(9) * nmu * npw(nw, 3) * o3 * T2 * ng}}};
  if (DBG) { fprintf(DBG, "\n   rule L z%+.1f al%+.1f m1 %.1f |", z.a.y[0], al.a.x[0], lm); for (int k = 0; k < 3; k++) { fprintf(DBG, " %c", "ABR"[k]); for (int i = 0; i < P[k].n; i++) fprintf(DBG, " %.1f..%.1f[%d,%d]m%d", std::max(-999., P[k].c[i].lo), std::min(999., P[k].c[i].hi), P[k].c[i].p, P[k].c[i].q, P[k].m[i]); } }
  std::vector<int> SP(1, 0), SQ(1, 0); auto add = [](std::vector<int> &v, int x) { for (int y : v) if (y == x) return; v.push_back(x); };
  for (int k = 0; k < 3; k++) for (int i = 0; i < P[k].n; i++) for (int m = i + 1; m < P[k].n; m++) { int J = P[k].j[m] - P[k].j[i]; D a = (D)(P[k].c[i].p - P[k].c[m].p) / J, b = (D)(P[k].c[i].q - P[k].c[m].q) / J; if (L.zs) { add(SP, (int)floor(a)); add(SP, (int)ceil(a)); } if (L.zr) { add(SQ, (int)floor(b)); add(SQ, (int)ceil(b)); } }
  std::vector<Cd> C; int ns; for (int sp : SP) for (int sq : SQ) { C.clear(); for (int k = 0; k < 3; k++) { D hi[4]; int p[4], q[4]; for (int m = 0; m < P[k].n; m++) { hi[m] = clp(P[k].c[m].hi + P[k].m[m] * lm); p[m] = P[k].c[m].p; q[m] = P[k].c[m].q; } for (int i = 0; i < P[k].n; i++) if (P[k].m[i] == 0) addc(C, k, i, NDR, P[k].c[i].lo, P[k].n, P[k].j, hi, p, q, L, sp, sq); } if (greedyL(C, ns)) return true; }
  return false;
}
// relation C : A = 0 and B = 0 give a0 w (b2 + b3 w)^2 + (a3 + a4 w)(b0 + b1 w)^2 = 0; a3, a4 = la^2 (..), b2, b3 = la (..), so la^2 comes out: a cubic in w without la = 1/m1
static long NCC = 0;
struct Cc4 { W c0, c1, c2, c3; };
static Cc4 relC(const RLin &I, const Cf &C, const W &r, const W &z, const W &al) {
  W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, V = I.t * I.yc - at3 * I.y1, to = I.t * o, S = I.s0 + rz * I.s1, oz3 = (orz * orz) * orz, mw = I.mu * I.w2, wl0 = (((K(27) * mw) * (I.w2 * I.w2)) * oz3) * ((I.T * I.T) * I.T);
  W g = (V * I.mu) * I.X3 - K(3) * ((at3 - I.t) * I.mF + I.tF), TE = I.T * (I.E * I.E), a3 = at3 * wl0, a4 = to * wl0, b2 = -((((K(3) * at3) * mw) * S) * TE), b3 = mw * (om * g - (K(3) * (to * S)) * TE), b00 = C.b0 * C.b0, b01 = C.b0 * C.b1, b11 = C.b1 * C.b1;
  return Cc4{a3 * b00, C.a0 * (b2 * b2) + (a4 * b00 + K(2) * (a3 * b01)), K(2) * (C.a0 * (b2 * b3)) + (a3 * b11 + K(2) * (a4 * b01)), C.a0 * (b3 * b3) + a4 * b11}; }
static const D W3 = 0.86602540378443864676;
// share of each axis in the relative spread of a value (linear and quadratic part; the remainder is given to the axes in the same proportion)
static void smr(const W &a, D *sm) { if (a.a.bad) return; const G &g = a.a; static const int P[6][2] = {{0, 0}, {0, 1}, {0, 2}, {1, 1}, {1, 2}, {2, 2}}; D q[3], s = 0; for (int t = 0; t < 3; t++) q[t] = hypot(g.x[1 + t], g.y[1 + t]); for (int k = 0; k < 6; k++) { D v = hypot(g.x[4 + k], g.y[4 + k]) / 2; q[P[k][0]] += v; q[P[k][1]] += v; } s = q[0] + q[1] + q[2]; if (!(s > 0) || !std::isfinite(s)) return; D c = gab(g), d = gdev(g), f = d / (c + d); for (int t = 0; t < 3; t++) sm[t] += q[t] / s * f; }
static std::atomic<long> NSQ{0}, NSE{0};
// U0AK.SegQV1.covQ: segment [w0, w1], polynomial k, direction d, unit = scale of the term i:  sum over the positive terms of their least value  >  sum over the negative terms of their largest value
static bool coverQ(const Cf &C0, const Cd7 &K0, const W *Xi, const Lg &L, std::vector<Seg> &out, int *sh) {
  struct Tm { const W *c; int j; }; const Tm T[5][7] = {{{&C0.a0, 0}, {&C0.a3, 3}, {&C0.a4, 4}}, {{&C0.b0, 0}, {&C0.b1, 1}, {&C0.b2, 2}, {&C0.b3, 3}}, {{&C0.r0, 0}, {&C0.r1, 1}, {&C0.r2, 2}, {&C0.r4, 4}},
    {{&K0.d[0], 0}, {&K0.d[1], 1}, {&K0.d[2], 2}, {&K0.d[3], 3}, {&K0.d[4], 4}, {&K0.d[5], 5}, {&K0.d[6], 6}}, {{&C0.a3, 3}, {&C0.a4, 4}}}; const int NT[5] = {3, 4, 4, 7, 2}, np = Xi ? 5 : 4;
  static thread_local D lo[5][7][NDR]; const D INF = 1e300; const D EPS = O.sqe;
  for (int k = 0; k < np; k++) for (int i = 0; i < NT[k]; i++) for (int d = 0; d < NDR; d++) lo[k][i][d] = dlo(*T[k][i].c, d) - (XON ? (DA[d] + DBb[d]) * XER[k][i] : 0);
  static thread_local bool xd[NDR]; if (Xi) for (int d = 0; d < NDR; d++) xd[d] = !Xi->a.bad && dlo(*Xi, d) > 0;
  std::vector<int> SP(1, 0), SQ(1, 0); auto add = [](std::vector<int> &v, int x) { for (int y : v) if (y == x) return; v.push_back(x); };
  if (L.zs || L.zr) for (int k = 0; k < 4; k++) for (int i = 0; i < NT[k]; i++) for (int m = i + 1; m < NT[k]; m++) { const Tm &a_ = T[k][i], &b_ = T[k][m]; int J = b_.j - a_.j; D a = (D)(a_.c->p - b_.c->p) / J, b = (D)(a_.c->q - b_.c->q) / J; if (L.zs) { add(SP, (int)floor(a)); add(SP, (int)ceil(a)); } if (L.zr) { add(SQ, (int)floor(b)); add(SQ, (int)ceil(b)); } }
  struct Cq { int k, i, d, nN, nP; D lN[6], lP[6]; int jN[6], jP[6]; }; static thread_local std::vector<Cq> C;
  for (int sp : SP) for (int sq : SQ) { C.clear();
    for (int k = 0; k < np; k++) for (int i = 0; i < NT[k]; i++) { const int pi = T[k][i].c->p + T[k][i].j * sp, qi = T[k][i].c->q + T[k][i].j * sq; int PD[7], QD[7], JD[7]; for (int m = 0; m < NT[k]; m++) { PD[m] = T[k][m].c->p + T[k][m].j * sp - pi; QD[m] = T[k][m].c->q + T[k][m].j * sq - qi; JD[m] = T[k][m].j - T[k][i].j; }
      for (int d = 0; d < NDR; d++) { const D X = lo[k][i][d]; if (!(X > 0) || (k == 4 && !xd[d])) continue; Cq c; c.k = k; c.i = i; c.d = d; c.nN = c.nP = 0; bool ok = true; const D lX = log2(X);
        for (int m = 0; m < NT[k] && ok; m++) { if (m == i) continue; const D x = lo[k][m][d]; if (x == 0) continue; if (x <= -INF) { ok = false; break; } const int P = PD[m], Q = QD[m]; D E = log2(fabs(x)) - lX;
          if (x < 0) { if ((P < 0 && L.zs) || (Q < 0 && L.zr)) { ok = false; break; } if (P) E += P * (P > 0 ? L.s1 : L.s0); if (Q) E += Q * (Q > 0 ? L.r1 : L.r0); c.lN[c.nN] = E; c.jN[c.nN++] = JD[m]; }
          else { if ((P > 0 && L.zs) || (Q > 0 && L.zr)) continue; if (P) E += P * (P > 0 ? L.s0 : L.s1); if (Q) E += Q * (Q > 0 ? L.r0 : L.r1); c.lP[c.nP] = E; c.jP[c.nP++] = JD[m]; } }
        if (ok) C.push_back(c); } }
    // value / X of the test on [w0, w1]; fst: w0 = -oo, lst: w1 = oo
    auto F = [&](const Cq &c, D w0, bool fst, D w1, bool lst) { D v = 1, g = 1; for (int m = 0; m < c.nP; m++) { const int J = c.jP[m]; if (J > 0 ? fst : lst) continue; const D z = exp2(c.lP[m] + J * (J > 0 ? w0 : w1)); v += z; g += z; } for (int m = 0; m < c.nN; m++) { const int J = c.jN[m]; if (J > 0 ? lst : fst) return false; const D z = exp2(c.lN[m] + J * (J > 0 ? w1 : w0)); v -= z; g += z; } return v > EPS * g; };
    out.clear(); D w0 = -INF; bool done = false; static thread_local std::vector<int> IX; IX.clear();
    for (int st = 0; st < 80 && !done; st++) { const bool fst = st == 0; int bi = -1; D best = fst ? -INF : w0 + 3. / 4096;
      for (size_t z = 0; z < C.size(); z++) { const Cq &c = C[z]; if (F(c, w0, fst, 0, true)) { out.push_back({c.k, c.i, c.d, 0}); IX.push_back((int)z); done = true; break; }
        long n; if (best <= -INF) { D a = 1e9; bool bad = false; for (int m = 0; m < c.nN; m++) { if (c.jN[m] < 0) { bad = true; break; } a = std::min(a, (-8 - c.lN[m]) / c.jN[m]); } if (bad || a > 1e8 || a < -1e8) continue; n = (long)floor(a * 4096); if (!F(c, w0, fst, n / 4096., false)) continue; }
        else { n = (long)llround(best * 4096) + 1; if (!F(c, w0, fst, n / 4096., false)) continue; }
        long h = 64, a = n, b; for (;;) { b = a + h; if (b > 4096L * 100000) break; if (F(c, w0, fst, b / 4096., false)) { a = b; h *= 2; } else break; } while (b - a > 1) { long m = (a + b) / 2; if (F(c, w0, fst, m / 4096., false)) a = m; else b = m; }
        best = a / 4096.; bi = (int)z; }
      if (done) break; if (bi < 0) break; w0 = best; out.push_back({C[bi].k, C[bi].i, C[bi].d, w0}); IX.push_back(bi); }
    if (done && O.cen) { const int M = (int)out.size(); for (int j = M - 2; j >= 0; j--) { const bool last = j + 1 == M - 1; const D W1 = last ? 0 : out[j + 1].e; auto hold = [&](const Cq &nx, long n) { return F(nx, n / 4096., false, W1, last); };
        const long b = llround(out[j].e * 4096); if (!hold(C[IX[j + 1]], b)) continue; long lo = b - (long)(O.cap2 * 8192); if (j) lo = std::max(lo, (long)llround(out[j - 1].e * 4096) + 4); if (lo >= b) continue; long mn = b; int bz = IX[j + 1];
        auto back = [&](int z) { long a = lo, c = mn; if (hold(C[z], lo)) c = lo; else while (c - a > 1) { const long m = (a + c) / 2; if (hold(C[z], m)) c = m; else a = m; } if (c < mn) { mn = c; bz = z; } };
        back(bz); if (O.cen > 1) for (size_t z = 0; z < C.size() && mn > lo; z++) if (hold(C[z], mn - 1)) back((int)z);
        IX[j + 1] = bz; out[j + 1].k = C[bz].k; out[j + 1].i = C[bz].i; out[j + 1].d = C[bz].d; out[j].e = ((mn + b) / 2) / 4096.; } }
    if (done) { sh[0] = sp; sh[1] = sq; KSW = K0; NSQ++; for (auto &x : out) if (x.k == 4) { NSE++; break; } return true; } }
  out.clear(); return false; }
// the shift of w for one label: least spread of the sizes of the coefficients (numbers without their weights) of the relations used in its segments
static int swOf(const Cf &C, const Cd7 *K, const std::vector<Seg> &sg) {
  struct Tm { const W *c; int j; }; const Tm T[5][7] = {{{&C.a0, 0}, {&C.a3, 3}, {&C.a4, 4}}, {{&C.b0, 0}, {&C.b1, 1}, {&C.b2, 2}, {&C.b3, 3}}, {{&C.r0, 0}, {&C.r1, 1}, {&C.r2, 2}, {&C.r4, 4}},
    {{K ? &K->d[0] : nullptr, 0}, {K ? &K->d[1] : nullptr, 1}, {K ? &K->d[2] : nullptr, 2}, {K ? &K->d[3] : nullptr, 3}, {K ? &K->d[4] : nullptr, 4}, {K ? &K->d[5] : nullptr, 5}, {K ? &K->d[6] : nullptr, 6}}, {{&C.a3, 3}, {&C.a4, 4}}}; const int NT[5] = {3, 4, 4, 7, 2};
  D v[5][7]; bool u[5] = {false, false, false, false, false}; for (auto &x : sg) u[x.k] = true;
  for (int k = 0; k < 5; k++) for (int i = 0; i < NT[k]; i++) { v[k][i] = -1e9; if (!u[k] || !T[k][i].c) continue; const G &g = T[k][i].c->a; if (g.bad) continue; const D m = std::max(fabs(g.x[0]) + nl(g.x) + nq(g.x) + MGE * g.e, fabs(g.y[0]) + nl(g.y) + nq(g.y) + MGE * g.f); if (m > 0) v[k][i] = log2(m); }
  auto cost = [&](int sw) { D c = 0; for (int k = 0; k < 5; k++) if (u[k]) { D a = -1e18, b = 1e18; for (int i = 0; i < NT[k]; i++) if (v[k][i] > -1e8) { const D z = v[k][i] + T[k][i].j * sw; a = std::max(a, z); b = std::min(b, z); } if (a > b) c = std::max(c, a - b); } return c; };
  const D c0 = cost(0); if (c0 < 24) return 0; int bs = 0; D bc = c0; for (int sw = -700; sw <= 700; sw++) { const D c = cost(sw) + .001 * abs(sw); if (c < bc) { bc = c; bs = sw; } } return bc < c0 - 6 ? bs : 0; }
static std::atomic<long> NXC{0}, NXF{0}; static thread_local int XSW = 0;
// ks: 0 cover / coverS, 1 coverC, 2 coverD, 3 coverQ (the family that has accepted the label)
static bool recov(const Cf &C0, const Lg &L, std::vector<Seg> &sg, int *sh, int ks, const W *Xi) {
  bool kd = false; for (auto &x : sg) kd |= x.k == 3; const Cd7 K7 = KSW; const int sw = swOf(C0, kd ? &K7 : nullptr, sg); XSW = sw; if (!O.kwn) return true; NXC++;
  struct Tm { const W *c; int j; }; const Tm T[4][7] = {{{&C0.a0, 0}, {&C0.a3, 3}, {&C0.a4, 4}}, {{&C0.b0, 0}, {&C0.b1, 1}, {&C0.b2, 2}, {&C0.b3, 3}}, {{&C0.r0, 0}, {&C0.r1, 1}, {&C0.r2, 2}, {&C0.r4, 4}}, {{&K7.d[0], 0}, {&K7.d[1], 1}, {&K7.d[2], 2}, {&K7.d[3], 3}, {&K7.d[4], 4}, {&K7.d[5], 5}, {&K7.d[6], 6}}}; const int NT[4] = {3, 4, 4, 7};
  auto big = [](const W &w) { const G &g = w.a; return g.bad ? 1e300 : std::max(fabs(g.x[0]) + nl(g.x) + nq(g.x) + MGE * g.e, fabs(g.y[0]) + nl(g.y) + nq(g.y) + MGE * g.f); };
  for (int k = 0; k < 4; k++) { for (int i = 0; i < 7; i++) XER[k][i] = 0; if (k == 3 && !ks) continue; D top = -1e300; for (int i = 0; i < NT[k]; i++) { const D g = big(*T[k][i].c); if (g > 0) top = std::max(top, log2(g) + T[k][i].j * sw); }
    if (top < -1e299) continue; for (int i = 0; i < NT[k]; i++) { const D g = big(*T[k][i].c), u = exp2(top - 121 - T[k][i].j * sw) * 2; XER[k][i] = g > 0 && top - (log2(g) + T[k][i].j * sw) > 44 ? std::max(u, 1.001 * g) : u; } }
  XER[4][0] = XER[0][1]; XER[4][1] = XER[0][2]; for (int i = 2; i < 7; i++) XER[4][i] = 0;
  XON = true; std::vector<Seg> n; int s2[2] = {0, 0}; Poly PS[3] = {{3, {0, 3, 4}, {&C0.a0, &C0.a3, &C0.a4}}, {4, {0, 1, 2, 3}, {&C0.b0, &C0.b1, &C0.b2, &C0.b3}}, {4, {0, 1, 2, 4}, {&C0.r0, &C0.r1, &C0.r2, &C0.r4}}};
  bool ok = false; if (ks == 0) { ok = cover(PS, 3, L, n, nullptr); if (!ok && O.shift && (L.zs || L.zr)) ok = coverS(C0, L, n, s2); }
  else if (ks == 1) { W K4[4] = {K7.d[0], K7.d[1], K7.d[2], K7.d[3]}; ok = coverC(C0, K4, L, n, s2); } else if (ks == 2) ok = coverD(C0, K7, L, n, s2); else ok = coverQ(C0, K7, Xi, L, n, s2);
  XON = false; KSW = K7; if (ok) { sg = n; sh[0] = s2[0]; sh[1] = s2[1]; } else NXF++; return ok; }
struct RunH { int lsw[6] = {0, 0, 0, 0, 0, 0}; int kind = 0; bool sr = false; std::vector<Seg> sg[6]; int lk[6], lsp[6], lsq[6], ldr[6], fc[16]; D hint[4]; };   // kind 1 mirror ran, 2 big, 3 run
static W rea9(W a) { for (int i = 0; i < 10; i++) a.a.y[i] = 0; a.a.f = 0; a.a.re = true; return a; }      // a value that is real at the point
static W cnj9(W a) { for (int i = 0; i < 10; i++) a.a.y[i] = -a.a.y[i]; return a; }
static thread_local bool X2F = false; static thread_local D X2C[4]; static thread_local W TAUW; static thread_local bool TAUF = false; static inline W x2of(const G *env) { if (TAUF) return TAUW; if (!X2F) return wv(env[2]); W r = wv(gcst(X2C[0])); for (int t = 0; t < 3; t++) if (X2C[1 + t] != 0) r = r + wv(gcst(X2C[1 + t])) * wv(env[t]); return r; }
static thread_local W ZB[5], DB[5], NB[5], NV[5], DV[5], C1V, Y1V[4]; static thread_local int HVM = 0, LVM = 0; static thread_local bool LTB = false; static std::atomic<long> NHM{0}; static thread_local D HVL = 0, HVU = 0; static thread_local int HVB = 0; static thread_local bool ZOK = false; static thread_local int SZL = 0, ZKD = 0, SZN = -1, MSF = 0;
// ---------- 2026-12-24 (option xsh=1): THE SHARP EXACT MASS OF A SPECIAL ROOT AS A SIXTH CONTRACTION NUMBER (index 5): real at every real block, its error is second order in the certificate's own (EFXL.XlD imX in the arithmetic of the boxes)
//   N = a^2 + r, R = 1 + r t; S^3 N = a^2 E^3 + r, C = S Z: C^2 (N + R)(N S^2 + R) = R N S^2 by one secant step each round the centre polynomial; m (1 - E^3) = ((S Q E)^3 - (P E)^3)(1 + R + r / a^2) - (N + R)(C^3 - (P E)^3)
static thread_local W ZSH; static thread_local bool ZSOK = false; static std::atomic<long> NSHM{0};
static void sharpm(const Side &S, const G *env) { ZSOK = false; const Dag &PP = S.c->P; static thread_local std::vector<G> v; geval(PP, env, v); G r = v[PP.out[0]], t = v[PP.out[1]], one = gcst(1), R = gadd(one, gmul(r, t)), a = env[3], E = env[4], Sx = env[5], P = env[6], Q = env[7], Z = env[8];
  G A2 = gmul(a, a), y = grcp(A2), f3 = gmul(gmul(E, E), E), D3 = gsub(one, f3), N = gadd(A2, r), NR = gadd(N, R), c = gctr(Sx), c2 = gmul(c, c), S1 = gadd(gmul(Sx, gadd(Sx, c)), c2), g = gadd(c, gmul(gsub(gmul(gadd(gmul(A2, f3), r), grcp(N)), gmul(c2, c)), grcp(S1))), g2 = gmul(g, g);
  G Wd = gmul(NR, gadd(gmul(N, g2), R)), Qc = gmul(gmul(gmul(R, N), g2), grcp(Wd)), C0 = gmul(Sx, Z), d = gctr(C0), C = gadd(d, gmul(gsub(Qc, gmul(d, d)), grcp(gadd(C0, d)))), vv = gmul(gmul(g, Q), E), p = gmul(P, E), p3 = gmul(gmul(p, p), p);
  G m = gmul(grcp(D3), gsub(gmul(gsub(gmul(gmul(vv, vv), vv), p3), gadd(gadd(one, R), gmul(r, y))), gmul(NR, gsub(gmul(gmul(C, C), C), p3)))); if (m.bad) return; ZSH = wv(m); ZSOK = true; }
static inline const G &ZN(int n) { return n == 5 ? ZSH.a : ZB[n].a; }
static void candm(const Ed &E_) {
  const W &r2 = E_.r2; const W &r3 = E_.r3; const W &a22 = E_.a22; const W &a32 = E_.a32; const W &x2 = E_.x2; const W &x3 = E_.x3; const W &y2 = E_.y2; const W &y3 = E_.y3; const W &g12 = E_.g12; const W &g13 = E_.g13; const W &g23 = E_.g23; const W &w2 = E_.w2; const W &w3 = E_.w3; const W &xx = E_.xx; const W &u2 = E_.u2; const W &u3 = E_.u3; const W &yy = E_.yy;
  W c1 = ((r2 * (g12 * w2)) + (r3 * (g13 * w3))), c2 = (((r3 * (g23 * xx)) - (g12 * w2)) * a22), h1 = ((r2 * (g12 * u2)) + (r3 * (g13 * u3))), h2 = ((r3 * (g23 * yy)) - (g12 * u2)), h3 = ((g13 * u3) + (r2 * (g23 * yy))), e31 = (E_.e3 - K(1)), f31 = (E_.f3 - K(1));
  W D_[5] = {e31 * y2, (f31 * y3) - (e31 * y2), e31, f31, e31}, N_[5] = {(h1 - h2) - (c1 * u2), (h2 + h3) + (-(c1 * yy)), ((a22 * (g12 - g23)) + ((g13 - g12) * (K(1) + (r2 * x2)))) + ((r2 * (g12 - g23)) + (r3 * (g13 - g23))), ((a32 * (g13 - g23)) + ((g12 - g13) * (K(1) + (r3 * x3)))) + ((r3 * (g13 - g23)) + (r2 * (g12 - g23))), c1 - c2};
  for (int n = 0; n < 5; n++) { ZB[n] = N_[n] * cnj9(D_[n]); DB[n] = rea9(D_[n] * cnj9(D_[n])); NB[n] = rea9(N_[n] * cnj9(N_[n])); NV[n] = N_[n]; DV[n] = D_[n]; } C1V = c1; Y1V[0] = h1 - c1; Y1V[1] = ((r2 * (g12 * (x2 - y2))) + (r3 * (g13 * (x3 - y3)))); Y1V[2] = h2 - (c2 * y2); Y1V[3] = ((((g13 * w3) + (r2 * (g23 * xx))) * a32) * y3) - h3; ZOK = true; }
// the size rule of an earlier program (sizeR with option hv), homogeneous of degree 6 in [m1 : m0] = [Re Z : |D|^2]: 0 no; 1, 2 as there; 3, 4 heavy with the sign for label 1; 5: size only (labels w, w^2)
static std::atomic<long> NSR{0};
static int sizeH(const Inp &i, const Ed &E, const G *env, int cls, const W &Z, const W &D2) {
  if (Z.a.bad || D2.a.bad) return 0; const W one = K(1), &r2 = i.r2, &r3 = i.r3, m1 = rea9(Z), &m0 = D2, s = one + (r2 + r3); auto pos = [](const W &z) { return !z.a.bad && z.a.x[0] - MGN * (nl(z.a.x) + nq(z.a.x) + MGE * z.a.e) > 0; };
  auto posq = [](const W &z) { return !z.a.bad && z.a.x[0] - MGN * MGQ * (nl(z.a.x) + nq(z.a.x) + MGE * z.a.e) > 0; };
  int kd = pos((wv(gcst(.3383)) * s) * m0 - m1) ? 1 : 0; if (!kd) { const bool sh = pos((wv(gcst(1.22222)) * s) * m0 - m1); if (!sh && !O.hv) return 0; const W t = x2of(env); if (TAUF ? !pos(t - wv(gcst(.3542))) || !pos(wv(gcst(2.8278)) - t) : (!pos(wv(gcst(.03)) - r2) || !pos(one - t) || !pos(one + t))) return 0; const W v = cls == 1 ? i.a3 * i.ia2 : i.a2; if (!pos(v) && !pos(-v)) return 0; kd = sh ? 2 : 3; }
  const W a = E.x2, e2 = i.ie * i.ie, Lq = (one + r3) + r2 * a, s2 = i.d13 * i.d13, Wq = r3 + r2 * (r3 * a - (Lq * s2) * (a - e2)), id = inv(i.d13), g = i.d12 * id;
  const W Xq = ((one + r3) + r2 * (a + (one - a) * (g * (g * g)))) * m0 + m1 * (id * (id * id)), t = ((r2 + r3) + r2 * r3) * m0 + s * m1; auto nn = [](const W &z) { return rea9(z * cnj9(z)); };
  const W l = nn(Lq) * (t * t), w = nn(Wq), x = nn(Xq), u = s * m0 + m1, Q = l * (l * l) - ((u * u) * (w * (w * w))) * (x * x); auto rng = [](const W &z) { return !z.a.bad && fabs(z.a.x[0]) + fabs(z.a.y[0]) + nl(z.a.x) + nq(z.a.x) + nl(z.a.y) + nq(z.a.y) + z.a.e + z.a.f < 1e32; }; if (!rng(l * (l * l)) || !rng(x * x) || !rng((u * u) * (w * (w * w))) || !rng(Q) || !rng(((u * u) * (w * (w * w))) * (x * x))) { NSR++; return 0; } if (!posq(Q) || Q.a.x[0] - (nl(Q.a.x) + nq(Q.a.x) + MGE * Q.a.e) < 1e-18) return 0; if (kd < 3) return kd;
  const W Lc = cnj9(Lq), N = ((Wq * (Wq * Wq)) * (Xq * Xq)) * (Lc * (Lc * Lc)); if (!rng(N) || !rng(Xq * Xq)) return 0; return posq(N * wv(gcst(0, -1))) ? 3 : posq(N * wv(gcst(0, 1))) ? 4 : 0; }
struct Res { int unit = 0, uk = 0, om[6] = {0, 0, 0, 0, 0, 0}, reg = 0; int dm = -1; D ref = 0; D sm[3] = {0, 0, 0}; int nE; bool ok; D score; int nopen; char why[24]; Fl F; int nseg; D rq; int own; std::vector<Seg> sg[6]; D hint[6]; int lk[6], lsp[6], lsq[6], ldr[6], fc[16]; RunH xr[3]; int shq = 0; int lsw[6] = {0, 0, 0, 0, 0, 0}; };
static std::atomic<long> RNMB{0}, RNMOK{0}, RNMF{0}, RN4B{0}, RN4G{0}, RN4R{0}, RN4OK{0}, RN4F{0}, RN4U{0};   // patch_runs_v2
// ---------- patch_box: the rule of a box is chosen here
static std::atomic<long> NSZ{0};
static int sizeR(const Inp &i, const Ed &E, const Ms &M, const G &tV, int cls) {
  if (M.mu.a.bad) return 0; const W one = K(1), &r2 = i.r2, &r3 = i.r3, mr = rea9(M.mu), s = one + (r2 + r3); auto pos = [](const W &z) { return !z.a.bad && z.a.x[0] - 1.01 * (nl(z.a.x) + nq(z.a.x) + MGE * z.a.e) > 0; };
  int kd = pos(wv(gcst(.3383)) * s - mr) ? 1 : 0; if (!kd) { if (!pos(wv(gcst(1.4570)) * s - mr)) return 0; const W t = wv(tV); if (!pos(t - wv(gcst(.9101))) || !pos(wv(gcst(1.0999)) - t)) return 0; const W v = cls == 1 ? i.a3 * i.ia2 : i.a2; if (!pos(v) && !pos(-v)) return 0; kd = 2; }
  const W a = E.x2, e2 = i.ie * i.ie, Lq = (one + r3) + r2 * a, s2 = i.d13 * i.d13, Wq = r3 + r2 * (r3 * a - (Lq * s2) * (a - e2)), id = inv(i.d13), g = i.d12 * id;
  const W Xq = ((one + r3) + r2 * (a + (one - a) * (g * (g * g)))) + mr * (id * (id * id)), t = ((r2 + r3) + r2 * r3) + s * mr; auto nn = [](const W &z) { return rea9(z * cnj9(z)); };
  const W l = nn(Lq) * (t * t), w = nn(Wq), x = nn(Xq), u = s + mr, Q = l * (l * l) - ((u * u) * (w * (w * w))) * (x * x); return pos(Q) ? kd : 0; }
static thread_local int MONLY = 0;                      // 1: only the mass rule of this unit
static std::atomic<long> NU[3], NUK;
static void run_in(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R);
struct BSc { D score = 1e300, sm[3] = {0, 0, 0}, ref = 0; int nopen = 6; char why[24] = "";
  void take(const Res &R) { if (R.score < score) { score = R.score; memcpy(sm, R.sm, sizeof sm); nopen = R.nopen; ref = R.ref; memcpy(why, R.why, sizeof why); } }
  void give(Res &R) const { R.ok = false; R.dm = -1; R.uk = 0; R.unit = 0; if (score < 1e299) { R.score = score; memcpy(R.sm, sm, sizeof sm); R.nopen = nopen; R.ref = ref; memcpy(R.why, why, sizeof why); } } };
static void run_units(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R) {
  R.unit = R.uk = 0; bool uk = O.uk && S.c->ukp; if (!O.uni && !uk) { PER = O.per; run_in(S, L, lo, hi, B, env, I, R); if (R.ok) { R.unit = PER; NU[PER]++; } return; }
  int ord[3], n = 0; if (!O.uni) ord[n++] = O.per; else { ord[n++] = S.c->z3 ? 1 : 0; ord[n++] = S.c->z3 ? 0 : 1; if (O.uni == 2) ord[n++] = 2; } BSc bs;
  if (O.mass) for (int k = 0; k < n; k++) { PER = ord[k]; MONLY = 1; run_in(S, L, lo, hi, B, env, I, R); MONLY = 0; if (R.ok) { R.unit = PER; NU[PER]++; return; } if (O.mass == 2) bs.take(R); }
  if (uk) { bool bad = false; uk::RW X[6], Y[6]; D h[3]; for (int t = 0; t < 3; t++) h[t] = std::max((hi[t] - lo[t]) / 2, 1e-300);
    for (int j = 0; j < 6; j++) { const G &g = env[3 + j]; if (g.bad) { bad = true; break; } auto cv = [&](const D *x, D er) { uk::RW r; r.v[0] = x[0]; for (int t = 0; t < 3; t++) r.v[1 + t] = x[1 + t] / h[t]; for (int k = 0; k < 6; k++) r.v[4 + k] = x[4 + k] / (h[uk::PA[k][0]] * h[uk::PA[k][1]]); r.e = er; r.p = r.q = 0; r.none = false; return r; }; X[j] = cv(g.x, g.e); Y[j] = cv(g.y, g.f); }
    if (!bad) { uk::Res z = uk::one_env(*S.c->ukp, X, Y, S.s > 0 ? 'S' : 'N', lo, hi); if (z.ok && z.rel < O.ukm) { R.ok = true; R.uk = 1; R.unit = 0; memcpy(R.om, z.om, sizeof R.om); R.reg = S.c->ukr; R.dm = -1; R.score = 0; R.nopen = 0; R.nE = 0; R.why[0] = 0; NUK++; return; }
      if (!z.bad) { R.score = std::min(17., 1 + 2 * log2(1 + z.rel)); for (int t = 0; t < 3; t++) R.sm[t] = z.m[t]; R.nopen = 1; snprintf(R.why, sizeof R.why, "phase"); bs.take(R); } } }
  if (O.mass != 2) for (int k = 0; k < n; k++) { PER = ord[k]; run_in(S, L, lo, hi, B, env, I, R); if (R.ok) { R.unit = PER; NU[PER]++; return; } bs.take(R); }
  bs.give(R); }
static void run_box(const Side &S, const LeafS &L, const D *lo, const D *hi, Res &R) {
  Box B; box_init(B, lo, hi, S.c->eU); if (S.c->A0 == -99 && S.c->E0 == 1) B.Up[1] = gmul(gpar(0), gpar(1)); if (S.c->A0 == -98) { B.Up[1] = gcst(1); B.Rp[1] = gcst(1); } RCP = O.rcp; if (S.c->half) { D u0 = B.c[0], u1 = B.c[0] + B.h[0]; G r = u0 > B.h[0] * 1.0001 ? gsq(gpar(0), 1 / sqrt(u0), 0) : gbad(); if (r.bad) { r = gcst(sqrt(u1) / 2); r.e = sqrt(u1) / 2 * (1 + 1e-15); } B.eU = S.c->eU / 2; B.Up[1] = r; } G env[9]; TubeI I; tube(S, L, lo, hi, env, I); XIV = O.xiv; if (isX(*S.c) && !env[4].bad && !XIV) { G u = gmul(env[4], gcj(env[4])); for (int k = 0; k < 10; k++) u.y[k] = 0; u.f = 0; u.re = true; B.Up[1] = u; XU = u; const D c_ = u.x[0], d_ = nl(u.x) + nq(u.x) + MGE * u.e; XLO = std::max(0., (c_ - d_) * (1 - 1e-6) - 1e-18); XHI = (c_ + d_) * (1 + 1e-6) + 1e-18; } run_units(S, L, lo, hi, B, env, I, R); }
static void run_in(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R) {
  R.rq = I.rq; R.own = I.own; R.ref = I.ref; R.sm[0] = R.sm[1] = R.sm[2] = 0; R.ok = false; R.nopen = 6; R.nseg = 0; R.why[0] = 0;
  static thread_local std::vector<G> v; Inp i = mkInp(*S.c, env, S.s, v); Fl &F = R.F; memset(&F, 0, sizeof F);
  auto dv = [](const W &a) { if (a.a.bad) return 0.; D c = gab(a.a), d = gdev(a.a); return c > 0 ? log2(1 + std::min(1e12, d / c)) : 40.; };      // spread against centre, logarithmic
  auto pv = [&](const W &x) { return log2(1 + std::min(1e12, gdev(x.a) / std::max(gab(x.a), 1e-300))); };
  auto fail = [&](const char *w, D st, std::initializer_list<const W *> z) { snprintf(R.why, sizeof R.why, "%s", w); D s = 0; for (auto x : z) { s += dv(*x); smr(*x, R.sm); } R.score = 30 - st + s; };
  for (auto p : {&i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff}) if (p->a.bad) { fail("chart", 0, {&i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff}); return; }
  Ed E = edges(i, F, false); for (auto p : {&E.w2, &E.w3, &E.xx, &E.u2, &E.u3, &E.yy}) if (p->a.bad) { fail("edges", 4, {&E.w2, &E.w3, &E.xx, &E.u2, &E.u3, &E.yy}); return; } SZL = 0; ZKD = 0; SZN = -1; MSF = 0; TAUF = isK(*S.c); if (TAUF) TAUW = wv(tauV(*S.c, env)); if (O.aff >= 2 && AFM) { candm(E); if (O.xsh && isX(*S.c) && !FVM && !LVM && !HVM && GVF == 0) sharpm(S, env); for (int n = 0; n < 5; n++) if (!ZB[n].a.bad && negdirI(ZB[n]) >= 0) { ZKD = 1; R.ok = true; R.dm = 1 + n; R.score = 0; R.nopen = 0; R.nE = 1000; return; } if (O.siz) for (int n = 0; n < 5; n++) { int zk = sizeH(i, E, env, S.c->cls, ZB[n], DB[n]); if (zk) { SZN = n; R.ok = true; R.dm = 63 + zk; R.score = 0; R.nopen = 0; R.nE = 1000; return; } } if (O.hvy > 0) for (int n = 0; n < 5; n++) if (!ZB[n].a.bad && !DB[n].a.bad) { const W q = NB[n] - wv(gcst(O.hvy * O.hvy)) * DB[n]; if (!q.a.bad && glo(q.a) > 0) { R.ok = true; R.dm = 99; R.score = 0; R.nopen = 0; R.nE = 1000; return; } }  }
  Ms M; bool hvb = false; if (FVM && AFM && ZOK) { int bn = -1; D br = 1e300; W q3; for (int n = 0; n < 5; n++) { if (NV[n].a.bad || DV[n].a.bad) continue; W q = NV[n] * inv(DV[n]); if (q.a.bad || q.p || q.q) continue; D e = rel(q); if (e < br) { br = e; bn = n; q3 = q; } } if (bn < 0) { R.ok = false; snprintf(R.why, sizeof R.why, "no formula"); R.dm = -1; return; }
    M.mu = q3; M.la = C1V + M.mu; int b1 = 0; for (int k = 1; k < 4; k++) if (rel(Y1V[k]) < rel(Y1V[b1])) b1 = k; F.mu = bn; F.la = 0; F.y1 = b1; HVB = bn; HVL = HVU = 1; M.y1 = Y1V[b1]; M.yc = M.y1 + (K(1) + ((E.r2 * (E.e3 * E.y2)) + (E.r3 * (E.f3 * E.y3)))); M.iD = K(1); } else if (LVM && AFM && ZOK) { int bn = -1; D br = 1e300; W mm; for (int n = 0; n < 5; n++) { if (NV[n].a.bad || DV[n].a.bad) continue; W q = NV[n] * inv(DV[n]); if (q.a.bad || q.p || q.q) continue; D e = q.a.e + q.a.f + nq(q.a.x); if (e < br) { br = e; bn = n; mm = q; } }
    if (bn >= 0) { mm = rea9(mm); D up = mm.a.x[0] + nl(mm.a.x) + nq(mm.a.x) + MGE * mm.a.e; if (up > 0 && up < O.lvp) { hvb = true; BB->Rp[1] = mm.a; BB->nR = 1; M.mu = wv(gcst(1), 0, 1); M.la = C1V + M.mu; int b1 = 0; for (int k = 1; k < 4; k++) if (rel(Y1V[k]) < rel(Y1V[b1])) b1 = k; F.mu = bn; F.la = 0; F.y1 = b1; HVB = bn; M.y1 = Y1V[b1]; M.yc = M.y1 + (K(1) + ((E.r2 * (E.e3 * E.y2)) + (E.r3 * (E.f3 * E.y3)))); M.iD = K(1); { D ev_ = .01 * (nl(mm.a.x) + nq(mm.a.x) + MGE * mm.a.e) + 1e-12 * fabs(up) + 1e-17; HVL = glo(mm.a) - ev_; HVU = up + ev_; } } } if (!hvb) { R.ok = false; snprintf(R.why, sizeof R.why, "no light"); R.dm = -1; return; } } else if (HVM && AFM && ZOK) { int bn = -1; D br = 1e300; W nu; for (int n = 0; n < 5; n++) { if (NV[n].a.bad || DV[n].a.bad) continue; W q = DV[n] * inv(NV[n]); if (q.a.bad || q.p || q.q) continue; D e = q.a.e + q.a.f + nq(q.a.x); if (e < br) { br = e; bn = n; nu = q; } }
    if (bn >= 0) { nu = rea9(nu); D up = nu.a.x[0] + nl(nu.a.x) + nq(nu.a.x) + MGE * nu.a.e; if (up > 0 && up < O.hvp) { hvb = true; NHM++; BB->Rp[1] = nu.a; BB->nR = 1; M.mu = wv(gcst(1), 0, -1); M.la = C1V + M.mu; int b1 = 0; for (int k = 1; k < 4; k++) if (rel(Y1V[k]) < rel(Y1V[b1])) b1 = k; F.mu = bn; F.la = 0; F.y1 = b1; HVB = bn; M.y1 = Y1V[b1]; M.yc = M.y1 + (K(1) + ((E.r2 * (E.e3 * E.y2)) + (E.r3 * (E.f3 * E.y3)))); M.iD = K(1); { D ev_ = .01 * (nl(nu.a.x) + nq(nu.a.x) + MGE * nu.a.e) + 1e-12 * fabs(up) + 1e-17; HVL = glo(nu.a) - ev_; HVU = up + ev_; } } } if (!hvb) { R.ok = false; snprintf(R.why, sizeof R.why, "no heavy"); R.dm = -1; return; } } else M = masses(E, F, false);
  if (DBG && O.fw == 1) { auto pr = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.2g%+.2gi(%.1g|%.1g)%s", n, x.p, x.q, x.a.x[0], x.a.y[0], gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300), x.a.bad ? "BAD" : ""); };
    fprintf(DBG, "  box %.4g %.4g %.4g w %.1e %.1e %.1e rq %.2g own %d eU %d\n  ", B.c[0], B.c[1], B.c[2], B.h[0], B.h[1], B.h[2], R.rq, R.own, B.eU); pr("a2", i.a2); pr("a3", i.a3); pr("e", i.e); pr("f", i.f); pr("d12", i.d12); pr("d13", i.d13); pr("d23", i.d23); fprintf(DBG, "\n  "); pr("w2", E.w2); pr("w3", E.w3); pr("xx", E.xx); pr("u2", E.u2); pr("u3", E.u3); pr("yy", E.yy); pr("y2", E.y2); pr("y3", E.y3); fprintf(DBG, "\n  "); W e31 = E.e3 - K(1), f31 = E.f3 - K(1); pr("e31", e31); pr("f31", f31); pr("e31y2", e31 * E.y2); pr("diff", f31 * E.y3 - e31 * E.y2); pr("mu", M.mu); pr("la", M.la); pr("y1", M.y1); pr("yc", M.yc); fprintf(DBG, "\n"); }
  MUG = M.mu.a; R.nE = 0; R.dm = -1; if (O.mass && !M.mu.a.bad && (R.dm = negdirI(M.mu)) >= 0) { MSF = 1; R.ok = true; R.score = 0; R.nopen = 0; R.nE = 1000; return; } if (int zk = O.siz && !PER && !AFM ? sizeR(i, E, M, tauV(*S.c, env), S.c->cls) : 0) { NSZ++; R.ok = true; R.dm = 63 + zk; R.score = 0; R.nopen = 0; R.nE = 1000; return; }
  if (M.mu.a.bad || M.la.a.bad || M.y1.a.bad || M.yc.a.bad) { fail("mass", 8, {&E.w2, &E.w3, &E.xx, &E.u2, &E.u3, &E.yy, &M.mu, &M.la}); return; }
  if (O.mass == 2 || MONLY == 1) { D m = 0; { const G &g = M.mu.a; D a = -1e300, c = gab(M.mu); (void)c; for (int d = 0; d < NDR; d++) if (!DR[d] || DA[d] == 0) a = std::max(a, DA[d] * (DR[d] ? g.x[0] : -g.x[0]) + DBb[d] * (DI[d] ? g.y[0] : -g.y[0])); m = gdev(g) / std::max(gab(g), 1e-300) - a / std::max(gab(g), 1e-300); } R.score = 5 + m; smr(M.mu, R.sm); snprintf(R.why, sizeof R.why, "real mu"); return; }
  Nw N = netw(E, M);
  const int *sg = unitSg(S.c->cls); const G tV = tauV(*S.c, env); W t = wv(tV);
  D t0 = tV.x[0]; R.hint[0] = cbrt(t0 * t0); R.hint[1] = 1 / t0; G r = t0 > 0 ? grk(tV, cbrt(t0 * t0), 1 / t0) : gbad(); if (r.bad) { fail("root", 9, {&t}); return; } W rW = wv(r);
  Lg Lq; if (isK(*S.c)) { Lq.zs = Lq.zr = false; Lq.s0 = Lq.r0 = -1. / 4096; Lq.s1 = Lq.r1 = 1. / 4096; if (isX(*S.c) && !XIV) { Lq.zs = !(XLO > 0); Lq.s0 = Lq.zs ? 0 : floor(log2(XLO) * 4096 - 1e-6) / 4096; Lq.s1 = ceil(log2(XHI) * 4096 + 1e-6) / 4096; } } else { Lq.zs = !(lo[0] > 0); Lq.zr = !(lo[1] > 0); Lq.s0 = Lq.zs ? 0 : floor(log2(lo[0]) / S.c->eU * 4096 - 1e-6) / 4096; Lq.s1 = ceil(log2(hi[0]) / S.c->eU * 4096 + 1e-6) / 4096; Lq.r0 = Lq.zr ? 0 : floor(log2(lo[1]) * 4096 - 1e-6) / 4096; Lq.r1 = ceil(log2(hi[1]) * 4096 + 1e-6) / 4096; if (hvb) { Lq.zr = !(HVL > 0); Lq.r0 = Lq.zr ? 0 : floor(log2(HVL) * 4096 - 1e-6) / 4096; Lq.r1 = ceil(log2(HVU) * 4096 + 1e-6) / 4096; } if (isG(*S.c)) { Lq.zr = false; Lq.r0 = Lq.r1 = 0; if (S.c->E0 == 1) { D pl = lo[0] * lo[1], ph = hi[0] * hi[1]; Lq.zs = !(pl > 0); Lq.s0 = Lq.zs ? 0 : floor(log2(pl) / S.c->eU * 4096 - 1e-6) / 4096; Lq.s1 = ceil(log2(ph) / S.c->eU * 4096 + 1e-6) / 4096; } } } if (hvb) { Lq.zr = !(HVL > 0); Lq.r0 = Lq.zr ? 0 : floor(log2(HVL) * 4096 - 1e-6) / 4096; Lq.r1 = ceil(log2(HVU) * 4096 + 1e-6) / 4096; }
  const Lt2 *L2p = nullptr; W UTm; LEx LXm; W Tkin; RLin rli; bool rlok = false; E2In e2i; bool e2ok = false; auto labels = [&](auto cf, auto ex) { int no = 0; D sd = 0; int nd = 0;
    for (int iz = 0; iz < 3; iz++) { if (SZL && iz) continue; G z = iz == 0 ? gcst(1) : gcst(-.5, iz == 1 ? W3 : -W3); W zW = wv(z), X0 = (K(1) + rW) * (K(1) + rW * zW), al; if (iz == 0) al = K(1) + rW; else { cd x(X0.a.x[0], X0.a.y[0]), k = 1. / std::sqrt(x); al = wv(gsq(X0.a, k.real(), k.imag())); if (iz == 1) { R.hint[2] = k.real(); R.hint[3] = k.imag(); } }
      for (int sa = 0; sa < 2; sa++) { int q = 2 * iz + sa; Cf C = cf(zW, sa ? -al : al); Poly PS[3] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}};
        R.lk[q] = R.lsp[q] = R.lsq[q] = R.ldr[q] = 0; if (DBG && O.fw == 7) { fprintf(DBG, "\n  label %d:", q); for (int k = 0; k < 3; k++) for (int m = 0; m < PS[k].n; m++) { const W &x = *PS[k].c[m]; fprintf(DBG, " %c%d[%d,%d] %.4g(%.2g)%+.4gi(%.2g)", "abr"[k], PS[k].j[m], x.p, x.q, x.a.x[0], nl(x.a.x) + nq(x.a.x) + MGE * x.a.e, x.a.y[0], nl(x.a.y) + nq(x.a.y) + MGE * x.a.f); } } int s0_[2] = {0, 0}; bool ok = cover(PS, 3, Lq, R.sg[q], nullptr) && recov(C, Lq, R.sg[q], s0_, 0, nullptr); if (ok) { R.lsp[q] = s0_[0]; R.lsq[q] = s0_[1]; } if (!ok && O.shift && (Lq.zs || Lq.zr)) { int sh[2]; ok = coverS(C, Lq, R.sg[q], sh) && recov(C, Lq, R.sg[q], sh, 0, nullptr); if (ok) { R.lsp[q] = sh[0]; R.lsq[q] = sh[1];
#pragma omp atomic
          NSH++;
        } } if (!ok && iz == 0 && L2p && O.ph1 && rulW(*L2p, rW, sa ? -al : al)) { ok = true; R.lk[q] = 1; R.ldr[q] = RWD;
#pragma omp atomic
          NPH++;
        } if (!ok && iz == 0 && L2p && O.rd && !REF && !RNF) { Cd7 K7 = relD(C, L2p->E22 * L2p->ycU, L2p->E22 * (L2p->t0 + rW * L2p->t1)); int sh[2]; if ((coverD(C, K7, Lq, R.sg[q], sh) && recov(C, Lq, R.sg[q], sh, 2, nullptr))) { ok = true; R.lk[q] = 0; R.lsp[q] = sh[0]; R.lsq[q] = sh[1]; NRD++; } } if (!ok && L2p && REF) { Cd7 K7 = relK7(*L2p, LXm, C, Tkin, rW, zW, sa ? -al : al); int sh[2]; if ((coverD(C, K7, Lq, R.sg[q], sh) && recov(C, Lq, R.sg[q], sh, 2, nullptr))) { ok = true; R.lk[q] = 0; R.lsp[q] = sh[0]; R.lsq[q] = sh[1]; NRK++; } } if (!ok && L2p && RNF) { W h1, hc, K4[4]; etaN(E, M, RNF - 1, h1, hc); relNw(*L2p, C, UTm, h1, hc, rW, zW, sa ? -al : al, K4); int sh[2]; if ((coverC(C, K4, Lq, R.sg[q], sh) && recov(C, Lq, R.sg[q], sh, 1, nullptr))) { ok = true; R.lk[q] = 0; R.lsp[q] = sh[0]; R.lsq[q] = sh[1]; NRN++; } } if (!ok && L2p && O.sq && !REF && !RNF) { Cd7 K7 = relD(C, L2p->E22 * L2p->ycU, L2p->E22 * (L2p->t0 + rW * L2p->t1)); W Xi_; if (iz == 0) { W o9 = K(1) + rW, be9 = (*L2p).ie2 * ((*L2p).t * (*L2p).yc - ((o9 * o9) * (sa ? -al : al)) * (*L2p).y1); Xi_ = -((be9 * be9) * be9); } int sh[2]; if ((coverQ(C, K7, iz == 0 ? &Xi_ : nullptr, Lq, R.sg[q], sh) && recov(C, Lq, R.sg[q], sh, 3, iz == 0 ? &Xi_ : nullptr))) { ok = true; R.lk[q] = 0; R.lsp[q] = sh[0]; R.lsq[q] = sh[1]; R.shq = 1; } } if (!ok && rlok && O.cc) { Cc4 c4 = relC(rli, C, rW, zW, sa ? -al : al); std::vector<int> SP(1, 0), SQ(1, 0); if (DBG) { auto q = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.1e(%.1g|%.1g)", n, x.p, x.q, gab(x.a), gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300)); }; fprintf(DBG, "\n   C z%+.1f al%+.1f:", zW.a.y[0], sa ? -al.a.x[0] : al.a.x[0]); q("c0", c4.c0); q("c1", c4.c1); q("c2", c4.c2); q("c3", c4.c3); }
          Poly P4[4] = {PS[0], PS[1], PS[2], {4, {0, 1, 2, 3}, {&c4.c0, &c4.c1, &c4.c2, &c4.c3}}}; ok = cover4(P4, Lq, R.sg[q]); if (ok) {
#pragma omp atomic
          NCC++;
        } } if (!ok && rlok && O.rl) { W o_ = K(1) + rW, at3_ = (o_ * (K(1) + rW * zW)) * (sa ? -al : al); RLin q_ = rli; W iET = inv(rli.ET); q_.h = ((at3_ - t) * rli.mF + rli.tF) * iET; if (!q_.h.a.bad && rulL(q_, rW, zW, sa ? -al : al, Lq)) { ok = true; R.lk[q] = 2;
#pragma omp atomic
          NRL++;
        } } if (!ok && e2ok) { std::vector<Seg> sq; D W0 = coverR(PS, 3, Lq, sq); if (rulE3(e2i, *L2p, rW, zW, sa ? -al : al, W0, Lq)) { ok = true; R.lk[q] = 3;
#pragma omp atomic
          NE3++;
        } else if (rulE(e2i, *L2p, rW, zW, sa ? -al : al, W0, Lq)) { ok = true; R.lk[q] = 4;
#pragma omp atomic
          NE2++;
        } } if (!ok && iz == 0 && L2p && O.tau1) { std::vector<Seg> sq; D W0 = coverR(PS, 3, Lq, sq); if (rulT(*L2p, rW, sa ? -al : al, C, W0, Lq)) { ok = true; R.lk[q] = 5;
#pragma omp atomic
          NT1++;
        } } if (!ok && O.eps) { Ex x; if (ex(zW, sa ? -al : al, C, x)) { D W0 = coverR(PS, 3, Lq, R.sg[q]); if (W0 < 1e299 && testE(x, W0, Lq)) { ok = true; R.nE++; R.lk[q] = 6; } } } R.nseg = std::max(R.nseg, (int)R.sg[q].size()); R.lsw[q] = 0; if (ok && R.lk[q] == 0) { bool kd = false; for (auto &x : R.sg[q]) kd |= x.k == 3; if (O.kwn) R.lsw[q] = XSW; else if (kd && L2p) R.lsw[q] = swOf(C, &KSW, R.sg[q]); else R.lsw[q] = swOf(C, nullptr, R.sg[q]); }
        if (!ok) { no++; for (int k = 0; k < 3; k++) for (int m = 0; m < PS[k].n; m++) { sd += dv(*PS[k].c[m]); smr(*PS[k].c[m], R.sm); nd++; } } } }
    R.nopen = no; if (!no) { R.ok = true; R.score = 0; return true; } R.score = no + 3 * sd / nd; if (O.sc) R.score = 18 * R.score / (18 + R.score); snprintf(R.why, sizeof R.why, "open%d", no); return false; };
  if (O.prog >= 4) { static thread_local Net3 Z; Z.init(E, M, N); int fb; Rg2 g = Z.run(E, M, fb); F.net = 5 + fb; Lt2 T = lets3(E, M, g, F, t, sg[0] < 0, sg[1] < 0, sg[2] < 0); if (XTD) { auto q = [](const W &x) { return x.a.bad ? 9. : rel(x); }; auto z = [&](const char *n, const W &x) { fprintf(stderr, " %s %.2g(%.1g)w%d", n, gab(x.a), q(x), x.p); }; fprintf(stderr, "XT |E|^2 %.3g..%.3g E %.4g%+.4gi rel %.1g LVM %d HVM %d :", XLO, XHI, env[4].x[0], env[4].y[0], q(wv(env[4])), LVM, HVM); z("r2", E.r2); z("r3", E.r3); z("e3", E.e3); z("f3", E.f3); z("g12", E.g12); z("g13", E.g13); z("g23", E.g23); z("mu", M.mu); z("la", M.la); z("y1", M.y1); z("yc", M.yc); z("T", g.T); z("E", g.E2); z("Th", g.Th); z("e1", g.e1); z("X3", T.X3); z("mF", T.mF); z("tF", T.tF); z("s0", T.s0); z("t0", T.t0); fprintf(stderr, "\n"); } LXm = LX; Tkin = g.T; UTm = LUV; for (int z = 0; z < 4; z++) R.fc[z] = Z.ct[z]; R.fc[4] = Z.cp; R.fc[5] = Z.ce == 4 ? 0 : Z.ce; R.fc[6] = Z.cf; R.fc[7] = Z.cm; R.fc[8] = F.uU; R.fc[8] = LFU; R.fc[9] = LWF; R.fc[10] = LFE; R.fc[11] = LFT; R.fc[12] = Z.kb[1]; R.fc[13] = Z.kb[2]; R.fc[14] = Z.ce == 4 ? Z.ceq : 0; R.fc[15] = Z.laf ? 10000000 + Z.lcode() : Z.gvn ? 20000000 + 10 * Z.gvn + (Z.cf == 20) : 0; if (R.fc[6] == 20) R.fc[6] = 0;
    if (DBG) { auto pr = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.1e(%.1g|%.1g)", n, x.p, x.q, gab(x.a), gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300)); };
      fprintf(DBG, "  P3 box %.4g %.4g %.4g w %.1e %.1e %.1e rq %.2g own %d f %d ft %d flags %d%d%d%d%d.%d%d%d%d\n  ", B.c[0], B.c[1], B.c[2], B.h[0], B.h[1], B.h[2], R.rq, R.own, fb, Z.ft, F.u2, F.w3, F.u3, F.xx, F.yy, F.mu, F.la, F.y1, F.uU);
      pr("a2", i.a2); pr("a3", i.a3); pr("e", i.e); pr("f", i.f); pr("d12", i.d12); pr("d13", i.d13); pr("d23", i.d23); fprintf(DBG, "\n  "); pr("w2", E.w2); pr("w3", E.w3); pr("xx", E.xx); pr("u2", E.u2); pr("u3", E.u3); pr("yy", E.yy); fprintf(DBG, "\n  ");
      pr("mu", M.mu); pr("la", M.la); pr("y1", M.y1); pr("yc", M.yc); pr("w12", N.w12); pr("w13", N.w13); pr("w23", N.w23); pr("w15", N.w15); pr("w25", N.w25); pr("w35", N.w35); fprintf(DBG, "\n  "); pr("T", g.T); pr("E", g.E2); pr("Th", g.Th); pr("e1", g.e1); pr("l1", g.l1); pr("X3", T.X3); pr("mF", T.mF); pr("tF", T.tF); pr("P12", Z.P[0][1]); pr("P13", Z.P[0][2]); pr("P23", Z.P[1][2]); pr("P15", Z.P[0][3]); pr("P25", Z.P[1][3]); pr("P35", Z.P[2][3]); fprintf(DBG, "\n");
      if (O.nd < 0) { Vt Vq = pots2v(N, 0); int qf; Rg2 h = sums2(E, M, N, Vq, qf); Lt2 Q = lets2(E, M, h, F, false, t, false, false, sg[0] < 0, sg[1] < 0, sg[2] < 0); auto rt = [&](const char *n, const W &a, const W &b) { D s = B.eU; cd x(a.a.x[0], a.a.y[0]), y(b.a.x[0], b.a.y[0]); cd q = x / y * pow(B.c[0], (a.p - b.p) / s) * pow(B.c[1], (D)(a.q - b.q)); fprintf(DBG, " %s %.8g%+.2gi", n, q.real(), q.imag()); };
        for (int z = 0; z < 2; z++) { W zW = wv(z ? gcst(-.5, W3) : gcst(1)), al = z ? W() : K(1) + rW; if (z) { W X0 = (K(1) + rW) * (K(1) + rW * zW); cd x(X0.a.x[0], X0.a.y[0]), k = 1. / std::sqrt(x); al = wv(gsq(X0.a, k.real(), k.imag())); } Cf A = coef2(T, rW, zW, al), C = coef2(Q, rW, zW, al); fprintf(DBG, "  quotients new/old:"); rt("a0", A.a0, C.a0); rt("a3", A.a3, C.a3); rt("a4", A.a4, C.a4); rt("b0", A.b0, C.b0); rt("b1", A.b1, C.b1); rt("b2", A.b2, C.b2); rt("b3", A.b3, C.b3); rt("r4", A.r4, C.r4); fprintf(DBG, "\n"); } }
      fprintf(DBG, "  labels:"); labels([&](const W &z, const W &al) { return coef2(T, rW, z, al); }, [&](const W &z, const W &al, const Cf &C, Ex &x) { fprintf(DBG, "\n   z%.1f al%+.1f", z.a.y[0], al.a.x[0]); pr("a0", C.a0); pr("a3", C.a3); pr("a4", C.a4); pr("b0", C.b0); pr("b1", C.b1); pr("b2", C.b2); pr("b3", C.b3); return false; }); fprintf(DBG, "\n"); }
    L2p = &T; if ((O.rl || O.cc) && Z.laf) { W c = sg[2] < 0 ? -(wv(gcst(0, 1)) * t) : wv(gcst(0, 1)) * t, W1 = K(1) - c, W2 = (E.a22 * E.a2) * (K(1) - (sg[0] < 0 ? -c : c)), W3_ = (E.a32 * E.a3) * (K(1) - (sg[1] < 0 ? -c : c)), ir3 = wv(gcst(1), -E.r3.p, -E.r3.q), l = bst(W3_ - W2, (W2 - W1) * (E.a32 * ir3)), q1 = (W2 * E.a22) * E.ir2 + (W3_ * E.a32) * ir3, S3 = E.r3 * E.x3, ET = g.T * g.E2, iET = inv(ET); rli = RLin{t, M.mu, T.w2, g.T, g.E2, (S3 * S3) * g.E2, T.yc, T.y1, T.s0, T.s1, T.t0, T.t1, T.ycU, T.X3, W(), ET, K(27) * (q1 * ((g.T * g.T) * g.E2)), l * g.Th, mup(M.la)}; rli.mF = T.mF; rli.tF = T.tF; rlok = !iET.a.bad; } if (O.e2) { W c = sg[2] < 0 ? -(wv(gcst(0, 1)) * t) : wv(gcst(0, 1)) * t; W W1 = K(1) - c, W2 = (E.a22 * E.a2) * (K(1) - (sg[0] < 0 ? -c : c)), W3_ = (E.a32 * E.a3) * (K(1) - (sg[1] < 0 ? -c : c)), ir3 = wv(gcst(1), -E.r3.p, -E.r3.q), l = bst(W3_ - W2, (W2 - W1) * (E.a32 * ir3)), q1 = (W2 * E.a22) * E.ir2 + (W3_ * E.a32) * ir3, WE = W1 * g.E2, S3 = E.r3 * E.x3; W mlw = M.mu * T.lw2;
      e2i = E2In{t, M.mu, mlw, ((K(27) * mlw) * (M.la * (T.w2 * T.w2))) * T.T3, g.T, S3 * S3, K(27) * (q1 * (g.T * g.T)), l * g.Th, M.mu * (WE - l * g.e1), t * (l * g.l1 - (K(1) + (E.r2 + E.r3)) * WE)}; e2ok = true; e2i.l = l; e2i.e1 = g.e1; e2i.l1 = g.l1; e2i.W1 = W1; e2i.r123 = K(1) + (E.r2 + E.r3); D br = 1e301; for (int f = 0; f < 4; f++) for (int z = 0; z < 3; z++) { W la_, R_; Z.thr(f, z, la_, R_); if (R_.a.bad || la_.a.bad) continue; D q = rel(R_); if (DBG) fprintf(DBG, " Thr(%d%d) %.1f..%.1f rel %.2g;", f, z, std::max(-999., mlo(R_).l), mup(R_).l, q); if (q < br) { br = q; e2i.lam = la_; e2i.Thr = R_; e2i.cub = true; } } } auto exf = [&](const W &z, const W &al, const Cf &C, Ex &x) { W o = K(1) + rW, rz = rW * z, at3 = (o * (K(1) + rz)) * al; x.V = T.t * T.yc - at3 * T.y1; W S3 = E.r3 * E.x3; x.ka = (K(1) - rW * rz) * ((S3 * S3) * x.V); x.E = g.E2; x.T = g.T; x.ycU = T.ycU; x.Yh = T.t0 + rW * T.t1; x.a3 = C.a3; x.a4 = C.a4; x.b3 = C.b3; x.be2 = (K(3) * (at3 * (T.mu * T.lw2))) * (T.s0 + rz * T.s1); return true; };
    for (int j = 0; j < 3; j++) R.xr[j].kind = 0; R.shq = 0;
    bool okA = labels([&](const W &z, const W &al) { return coef2(T, rW, z, al); }, exf);
    // patch_runs_v2: the runs of the other sign choices of the end (U0AN.RunE1 mirror; U0AN.CrossV1 at a zero of the sign number), six labels each, with hints
    int iz0_ = 0; auto six = [&](const Lt2 &Tx, const W &rx, RunH &h) { int no = 0; const W UTx = LUV; const LEx LXx = LX; for (int z = 0; z < 2 * iz0_; z++) { h.lk[z] = h.lsp[z] = h.lsq[z] = h.ldr[z] = 0; h.sg[z].clear(); } for (int iz = iz0_; iz < 3; iz++) { G z = iz == 0 ? gcst(1) : gcst(-.5, iz == 1 ? W3 : -W3); W zW = wv(z), X0 = (K(1) + rx) * (K(1) + rx * zW), al; if (iz == 0) al = K(1) + rx; else { cd x(X0.a.x[0], X0.a.y[0]), k = 1. / std::sqrt(x); al = wv(gsq(X0.a, k.real(), k.imag())); if (iz == 1) { h.hint[2] = k.real(); h.hint[3] = k.imag(); } }
        for (int sa = 0; sa < 2; sa++) { int qq = 2 * iz + sa; Cf C = coef2(Tx, rx, zW, sa ? -al : al); Poly PS[3] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}};
          h.lk[qq] = h.lsp[qq] = h.lsq[qq] = h.ldr[qq] = 0; int s0_[2] = {0, 0}; bool ok = cover(PS, 3, Lq, h.sg[qq], nullptr) && recov(C, Lq, h.sg[qq], s0_, 0, nullptr); if (ok) { h.lsp[qq] = s0_[0]; h.lsq[qq] = s0_[1]; } if (!ok && O.shift && (Lq.zs || Lq.zr)) { int sh[2]; ok = coverS(C, Lq, h.sg[qq], sh) && recov(C, Lq, h.sg[qq], sh, 0, nullptr); if (ok) { h.lsp[qq] = sh[0]; h.lsq[qq] = sh[1]; } }
          if (!ok && iz == 0 && O.ph1 && rulW(Tx, rx, sa ? -al : al)) { ok = true; h.lk[qq] = 1; h.ldr[qq] = RWD; } if (!ok && iz == 0 && O.rd && !REF && !RNF) { Cd7 K7 = relD(C, Tx.E22 * Tx.ycU, Tx.E22 * (Tx.t0 + rx * Tx.t1)); int sh[2]; if ((coverD(C, K7, Lq, h.sg[qq], sh) && recov(C, Lq, h.sg[qq], sh, 2, nullptr))) { ok = true; h.lk[qq] = 0; h.lsp[qq] = sh[0]; h.lsq[qq] = sh[1]; NRD++; } } if (!ok && REF) { Cd7 K7 = relK7(Tx, LXx, C, Tkin, rx, zW, sa ? -al : al); int sh[2]; if ((coverD(C, K7, Lq, h.sg[qq], sh) && recov(C, Lq, h.sg[qq], sh, 2, nullptr))) { ok = true; h.lk[qq] = 0; h.lsp[qq] = sh[0]; h.lsq[qq] = sh[1]; NRK++; } } if (!ok && RNF) { W h1, hc, K4[4]; etaN(E, M, RNF - 1, h1, hc); relNw(Tx, C, UTx, h1, hc, rx, zW, sa ? -al : al, K4); int sh[2]; if ((coverC(C, K4, Lq, h.sg[qq], sh) && recov(C, Lq, h.sg[qq], sh, 1, nullptr))) { ok = true; h.lk[qq] = 0; h.lsp[qq] = sh[0]; h.lsq[qq] = sh[1]; NRN++; } } if (!ok && O.sq && !REF && !RNF) { Cd7 K7 = relD(C, Tx.E22 * Tx.ycU, Tx.E22 * (Tx.t0 + rx * Tx.t1)); W Xi_; if (iz == 0) { W o9 = K(1) + rx, be9 = Tx.ie2 * (Tx.t * Tx.yc - ((o9 * o9) * (sa ? -al : al)) * Tx.y1); Xi_ = -((be9 * be9) * be9); } int sh[2]; if ((coverQ(C, K7, iz == 0 ? &Xi_ : nullptr, Lq, h.sg[qq], sh) && recov(C, Lq, h.sg[qq], sh, 3, iz == 0 ? &Xi_ : nullptr))) { ok = true; h.lk[qq] = 0; h.lsp[qq] = sh[0]; h.lsq[qq] = sh[1]; R.shq = 1; } } h.lsw[qq] = 0; if (ok && h.lk[qq] == 0) { bool kd = false; for (auto &x : h.sg[qq]) kd |= x.k == 3; if (O.kwn) h.lsw[qq] = XSW; else if (kd) h.lsw[qq] = swOf(C, &KSW, h.sg[qq]); else h.lsw[qq] = swOf(C, nullptr, h.sg[qq]); } if (!ok) no++; } } return no; };
    auto fcs = [&](RunH &h, const Fl &Fx) { for (int z = 0; z < 16; z++) h.fc[z] = R.fc[z]; h.fc[8] = LFU; h.fc[9] = LWF; h.fc[10] = LFE; h.fc[11] = LFT; };
    bool se2_ = sg[0] < 0, se3_ = sg[1] < 0, sr_ = sg[2] < 0; int nm = 0, n4 = 0; const char *wo = "";
    if (okA && O.mir && (isG(*S.c) || isK(*S.c) ? tV.x[0] + nl(tV.x) + nq(tV.x) + MGE * tV.e >= 1 - 1e-12 : hi[2] >= 1 - 1e-12)) { RNMB++; RunH &h = R.xr[0]; h.kind = 1; const bool m1_ = O.mir == 4; W tm = m1_ ? K(1) : inv(t); D t0m = m1_ ? 1. : 1 / tV.x[0]; G rgm = m1_ ? gcst(1) : grk(tm.a, cbrt(t0m * t0m), 1 / t0m); h.hint[0] = cbrt(t0m * t0m); h.hint[1] = 1 / t0m;
      if (rgm.bad) { nm = 6; RNMF++; wo = "mirroot"; } else { Fl Fm = F; Lt2 Tm = lets3(E, M, g, Fm, tm, se2_, se3_, !sr_, se2_, se3_); fcs(h, Fm); iz0_ = m1_; nm = six(Tm, wv(rgm), h); iz0_ = 0; if (nm) { RNMF++; wo = "mirror"; } else RNMOK++; } }
    bool sgok = true; { const int ec = ecls(S.c->cls); W sv = ec == 0 ? i.r3 * i.a3 : ec == 1 ? i.a2 * i.ia3 : i.r2 * i.a2; sgok = !sv.a.bad && (glo(sv.a) > 0 || glo(gneg(sv.a)) > 0); }
    if (okA && O.r4 && !sgok) { RN4B++;
      static const bool CH[3][2][2] = {{{false, true}, {true, true}}, {{false, true}, {true, false}}, {{true, false}, {true, true}}};
      for (int j = 0; j < 2; j++) { const int ec = ecls(S.c->cls); bool sa2 = CH[ec][j][0], sa3 = CH[ec][j][1]; RunH &h = R.xr[1 + j];
        W q2 = E.r2 * (sa2 ? -E.a2 : E.a2), q3 = E.r3 * (sa3 ? -E.a3 : E.a3), P_ = K(1) + (q2 + q3), Q_ = K(1) + ((se2_ ? -q2 : q2) + (se3_ ? -q3 : q3)), R3 = P_ * inv(Q_);
        W ta = -(wv(gcst(0, 1)) * R3), tb = wv(gcst(0, 1)) * R3;   // othT: sr' = false: t' = -i P'/Q';  sr' = true: t' = i P'/Q'
        bool srp; W tp; if (!ta.a.bad && ta.p == 0 && ta.q == 0 && glo(ta.a) > 0) { srp = false; tp = ta; } else if (!tb.a.bad && tb.p == 0 && tb.q == 0 && glo(tb.a) > 0) { srp = true; tp = tb; } else { RN4U++; n4++; wo = "r4undec"; continue; }
        h.sr = srp; if (glo(gsub(tp.a, gcst(1))) > 0) { RN4G++; h.kind = 2; continue; }   // OthC.big: t' > 1 on the box
        D tq = tp.a.x[0]; G rg = tq > 0 ? grk(tp.a, cbrt(tq * tq), 1 / tq) : gbad(); if (rg.bad) { RN4U++; n4++; wo = "r4root"; continue; }
        h.kind = 3; h.hint[0] = cbrt(tq * tq); h.hint[1] = 1 / tq; Fl Fx = F; Lt2 Tx = lets3(E, M, g, Fx, tp, se2_, se3_, srp, sa2, sa3); fcs(h, Fx); int no = six(Tx, wv(rg), h); RN4R++; if (no) { RN4F++; n4 += no; wo = "rule4"; } else RN4OK++; } }
    if ((nm && (O.mir == 1 || O.mir == 4)) || (n4 && O.r4 == 1)) { R.ok = false; R.nopen = nm + n4; R.score = 1 + nm + n4; snprintf(R.why, sizeof R.why, "%s%d", wo, nm + n4); }
    return; }
  if (O.prog >= 2) { D br = 1e301; int bn = -1; Vt Vb; for (int n = 0; n < 4; n++) { Vt V = pots2v(N, n); if (V.iS.a.bad) continue; D r = rel(V.iS) + rel(V.T); if (r < br) { br = r; bn = n; Vb = V; } }
    if (bn < 0) { W s5 = N.w15 + (N.w25 + N.w35), s1 = N.w12 + (N.w13 + N.w15), s2 = N.w12 + (N.w23 + N.w25), s3 = N.w13 + (N.w23 + N.w35); fail("net", 12, {&s5, &s1, &s2, &s3}); return; } F.net = bn;
    int qf; Rg2 g = sums2(E, M, N, Vb, qf); Lt2 T = lets2(E, M, g, F, false, t, false, false, sg[0] < 0, sg[1] < 0, sg[2] < 0);
    if (DBG) { auto pr = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.1e(%.1g|%.1g)", n, x.p, x.q, gab(x.a), gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300)); };
      fprintf(DBG, "  box %.4g %.4g %.4g w %.1e %.1e %.1e rq %.2g own %d net %d qf %d flags %d%d%d%d%d.%d%d%d%d\n  ", B.c[0], B.c[1], B.c[2], B.h[0], B.h[1], B.h[2], R.rq, R.own, bn, qf, F.u2, F.w3, F.u3, F.xx, F.yy, F.mu, F.la, F.y1, F.uU);
      pr("a2", i.a2); pr("a3", i.a3); pr("e", i.e); pr("f", i.f); pr("d12", i.d12); pr("d13", i.d13); pr("d23", i.d23); fprintf(DBG, "\n  "); pr("w2", E.w2); pr("w3", E.w3); pr("xx", E.xx); pr("u2", E.u2); pr("u3", E.u3); pr("yy", E.yy); fprintf(DBG, "\n  ");
      pr("mu", M.mu); pr("la", M.la); pr("y1", M.y1); pr("yc", M.yc); pr("w12", N.w12); pr("w13", N.w13); pr("w23", N.w23); pr("w15", N.w15); pr("w25", N.w25); pr("w35", N.w35); fprintf(DBG, "\n  "); pr("iS", Vb.iS); pr("T", g.T); pr("E", g.E2); pr("Th", g.Th); pr("e1", g.e1); pr("l1", g.l1); pr("X3", T.X3); pr("mF", T.mF); pr("tF", T.tF); pr("w", T.w2); fprintf(DBG, "\n");
      const char *LB[6] = {"0+", "0-", "1+", "1-", "2+", "2-"}; fprintf(DBG, "  open labels:"); labels([&](const W &z, const W &al) { return coef2(T, rW, z, al); }, [&](const W &z, const W &al, const Cf &C, Ex &x) { fprintf(DBG, "\n   z%.1f al%+.1f", z.a.y[0], al.a.x[0]); pr("a0", C.a0); pr("a3", C.a3); pr("a4", C.a4); pr("b0", C.b0); pr("b1", C.b1); pr("b2", C.b2); pr("b3", C.b3); return false; }); fprintf(DBG, "\n"); }
    if (labels([&](const W &z, const W &al) { return coef2(T, rW, z, al); }, [&](const W &z, const W &al, const Cf &C, Ex &x) { W o = K(1) + rW, rz = rW * z, at3 = (o * (K(1) + rz)) * al; x.V = T.t * T.yc - at3 * T.y1; x.ka = (K(1) - rW * rz) * ((E.ir2 * E.ir2) * x.V); x.E = g.E2; x.T = g.T; x.ycU = T.ycU; x.Yh = T.t0 + rW * T.t1; x.a3 = C.a3; x.a4 = C.a4; x.b3 = C.b3; x.be2 = (K(3) * (at3 * (T.mu * T.lw2))) * (T.s0 + rz * T.s1); return true; })) return; if (O.prog == 2) return; }
  D br = 1e301; int bn = -1; Rg Gb; Vs Vb; for (int n = 0; n < 4; n++) { Vs V = pots(N, n); if (V.iS.a.bad || V.iT.a.bad) continue; Rg g = sums(E, M, V); if (g.E2.a.bad || g.Th.a.bad) continue; D r = std::max(rel(g.E2), rel(g.Th)); if (r < br) { br = r; bn = n; Gb = g; Vb = V; } }
  if (bn < 0) { W s5 = N.w15 + (N.w25 + N.w35), s1 = N.w12 + (N.w13 + N.w15), s2 = N.w12 + (N.w23 + N.w25), s3 = N.w13 + (N.w23 + N.w35), tr = N.w15 * (N.w25 * N.w35) + (N.w15 * N.w25 * (N.w13 + N.w23) + (N.w15 * N.w35 * (N.w12 + N.w23) + (N.w25 * N.w35 * (N.w12 + N.w13) + (N.w15 + (N.w25 + N.w35)) * (N.w12 * N.w13 + (N.w12 * N.w23 + N.w13 * N.w23))))); fail("net", 12, {&s5, &s1, &s2, &s3, &tr, &tr, &tr, &tr}); return; } F.net = bn; if (Gb.iE.a.bad) { fail("E2", 16, {&Gb.E2, &Gb.Th, &Vb.v12, &Vb.v15}); return; }
  Lt T = lets(E, M, Gb, F, false, t, false, false, sg[0] < 0, sg[1] < 0, sg[2] < 0); if (T.X3.a.bad || T.mF.a.bad || T.tF.a.bad) { fail("lets", 17, {&T.X3, &T.mF, &T.tF, &T.w2}); return; }
  labels([&](const W &z, const W &al) { return coef(T, rW, z, al); }, [&](const W &, const W &, const Cf &, Ex &) { return false; });
}
// ---------- the tree, axis by trial (the earlier rule)
struct Tn { int ax; D c; int l, r; Fl F; int dm; int tub = 0; D X[6]; int unit = 0, uk = 0, om[6] = {0, 0, 0, 0, 0, 0}, reg = 0;  std::vector<Seg> sg[6]; int lk[6], lsp[6], lsq[6], ldr[6], fc[16]; D hint[4]; RunH xr[3]; int shq = 0; int lsw[6] = {0, 0, 0, 0, 0, 0}; };
static void tnh(Tn &t, const Res &r) { if (r.ok) { t.unit = r.unit; t.uk = r.uk; t.reg = r.reg; memcpy(t.om, r.om, sizeof t.om); } else t.unit = t.uk = 0; if (O.verb != 2 || !r.ok || r.dm >= 0) return; for (int q = 0; q < 6; q++) { t.sg[q] = r.sg[q]; t.lk[q] = r.lk[q]; t.lsp[q] = r.lsp[q]; t.lsq[q] = r.lsq[q]; t.ldr[q] = r.ldr[q]; } t.shq = r.shq; memcpy(t.lsw, r.lsw, sizeof t.lsw); memcpy(t.fc, r.fc, sizeof t.fc); memcpy(t.hint, r.hint, sizeof t.hint); for (int j = 0; j < 3; j++) t.xr[j] = r.xr[j]; }
struct Out { std::string ptxt; int np = 0; std::vector<Tn> t; int nT = 0; D rho = 0; std::string td; D fl[3], fh[3]; int nE = 0, nM = 0; int boxes, evals; char why[24]; D us; int maxd; std::vector<std::array<D, 6>> bx; std::string shape; D w0, sc0; int f0[10]; };
// place of a cut: the middle; for a wide range the geometric middle (lo > 0) or an eighth of the upper end (lo = 0)
static inline D cutp(D a, D b) { D m = (a + b) / 2; if (!O.geo) return m; if (a > 0) { if (b > 3 * a) m = sqrt(a * b); } else if (a < 0) m = (a + b) / 2; else m = b / (O.geo == 2 ? 8 : 2); D q = std::floor(m * S80 + .5) / S80; return q > a && q < b ? q : (a + b) / 2; }
// score of a box in the choice of the axis: a refused slope table counts, more than any width
static inline D cs(const Res &r) { return r.ok ? 0 : r.score + (O.crit && r.ref > 0 ? 4 + 3 * log2(1 + std::min(r.ref, 1e6)) : 0); }
static void side_run(const Side &S, Out &o) {
  auto T0 = std::chrono::steady_clock::now(); LeafS L; leaf_init(S, L); if (O.tube == 7) L.t7 = TL7; o.why[0] = 0; o.evals = 0; o.boxes = 0; o.maxd = 0;
  auto fin = [&]() { o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); };
  Res r; run_box(S, L, S.lo, S.hi, r); o.evals = 1; o.sc0 = r.score; memcpy(o.f0, &r.F, sizeof(int) * 10); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); o.t.push_back({-1, 0, -1, -1, r.F, r.ok ? r.dm : -2}); tnh(o.t.back(), r); if (r.ok) { o.boxes = 1; if (r.nE >= 1000) o.nM = 1; o.bx.push_back({S.lo[0], S.lo[1], S.lo[2], S.hi[0], S.hi[1], S.hi[2]}); fin(); return; }
  snprintf(o.why, sizeof o.why, "%s", r.why); if (!O.tree) { o.boxes = -1; fin(); return; }
  struct Bx { D lo[3], hi[3]; int dep, id; D sm[3], ref; }; std::vector<Bx> st; Bx b; memcpy(b.lo, S.lo, sizeof b.lo); memcpy(b.hi, S.hi, sizeof b.hi); b.dep = 0; b.id = 0; memcpy(b.sm, r.sm, sizeof b.sm); b.ref = r.ref; st.push_back(b);
  auto pick = [&](const Bx &x) { D v[3], w = 0; int k = 0; for (int t = 0; t < 3; t++) { D W0 = S.hi[t] - S.lo[t], e = W0 > 0 ? (x.hi[t] - x.lo[t]) / W0 : 0; v[t] = x.ref > 0 || !(x.sm[0] + x.sm[1] + x.sm[2] > 0) ? e : O.crit == 4 ? x.sm[t] * pow(e, .25) : x.sm[t]; if (!(e > 0)) v[t] = -1; if (v[t] > w) { w = v[t]; k = t; } } return k; };
  while (!st.empty()) { b = st.back(); st.pop_back(); if (o.evals > (O8B ? O8B : O.bud) || b.dep > O.dep) { o.boxes = -1; memcpy(o.fl, b.lo, sizeof b.lo); memcpy(o.fh, b.hi, sizeof b.hi); fin(); return; }
    static thread_local Res ra, rc; D bz = 1e300; Bx p, q; bool pa = false, qa = false; int pE = 0, qE = 0; int bt = 0; Fl pF, qF; int pd = -2, qd = -2; char w[24]; w[0] = 0;
    int t0 = 0, t1 = 3; if (O.crit >= 3) { t0 = pick(b); t1 = t0 + 1; } D rw[3], rmx = 0; for (int t = 0; t < 3; t++) { D W0 = S.hi[t] - S.lo[t]; rw[t] = W0 > 0 ? (b.hi[t] - b.lo[t]) / W0 : 0; if (t == 0 && b.lo[0] > 0) rw[0] = std::max(rw[0], std::min(1., (b.hi[0] - b.lo[0]) / b.lo[0])); rmx = std::max(rmx, rw[t]); } if (O.bal > 0 && O.crit >= 3 && rw[t0] * exp2(O.bal) < rmx) { for (int t = 0; t < 3; t++) if (rw[t] == rmx) t0 = t; t1 = t0 + 1; } for (int t = t0; t < t1; t++) { if (O.bal > 0 && O.crit < 3 && rw[t] * exp2(O.bal) < rmx) continue; D m = cutp(b.lo[t], b.hi[t]); Bx x = b, y = b; x.hi[t] = y.lo[t] = m; Res a, c; run_box(S, L, x.lo, x.hi, a); run_box(S, L, y.lo, y.hi, c); o.evals += 2; D sa = cs(a), sc = cs(c), z = O.crit ? std::max(sa, sc) + .2 * std::min(sa, sc) : sa + sc; if (z < bz) { bz = z; p = x; q = y; pa = a.ok; qa = c.ok; pE = a.nE; qE = c.nE; memcpy(p.sm, a.sm, sizeof p.sm); memcpy(q.sm, c.sm, sizeof q.sm); p.ref = a.ref; q.ref = c.ref; bt = t; pF = a.F; qF = c.F; pd = a.ok ? a.dm : -2; qd = c.ok ? c.dm : -2; if (O.verb == 2 || O.uni || O.uk) { ra = a; rc = c; } snprintf(w, sizeof w, "%s", a.ok ? c.why : a.why); } if (a.ok && c.ok) break; }
    p.dep = q.dep = b.dep + 1; p.id = o.t.size(); q.id = p.id + 1; o.t[b.id].ax = bt; o.t[b.id].c = p.hi[bt]; o.t[b.id].l = p.id; o.t[b.id].r = q.id; o.t.push_back({-1, 0, -1, -1, pF, pd}); o.t.push_back({-1, 0, -1, -1, qF, qd}); tnh(o.t[o.t.size() - 2], ra); tnh(o.t.back(), rc); o.maxd = std::max(o.maxd, p.dep);
    for (int k = 0; k < 2; k++) { Bx &x = k ? q : p; if (k ? qa : pa) { o.boxes++; { int z = k ? qE : pE; if (z >= 1000) o.nM++; else o.nE += z; } o.bx.push_back({x.lo[0], x.lo[1], x.lo[2], x.hi[0], x.hi[1], x.hi[2]}); } else { st.push_back(x); snprintf(o.why, sizeof o.why, "%s", w); } } }
  o.why[0] = 0; fin();
}
// ---------- leaves whose slope matrix does not contract as a whole: cut into parts, one slope table and one start polynomial per part 
static long NPA = 0, NLP = 0;
static D specr(const LeafS &L) { if (!L.nw) return 1e9; D v[6], q = 0; for (int a = 0; a < 6; a++) v[a] = L.g[a]; for (int it = 0; it < 40; it++) { D w[6], m = 0; for (int a = 0; a < 6; a++) { w[a] = 0; for (int b = 0; b < 6; b++) w[a] += L.M[a][b] * v[b]; m = std::max(m, w[a] / L.g[a]); } q = m; if (!(m > 0) || !std::isfinite(m)) break; for (int a = 0; a < 6; a++) v[a] = w[a] / m + 1e-9 * L.g[a]; } return std::isfinite(q) ? q : 1e9; }
static void side_runP(const Side &S, Out &o) {
  if (!O.cutl) { side_run(S, o); return; } LeafS L; leaf_init(S, L); if (L.mok) { side_run(S, o); return; }
  struct Pt3 { D lo[3], hi[3]; int d; }; std::vector<Pt3> st, ok; Pt3 p; memcpy(p.lo, S.lo, sizeof p.lo); memcpy(p.hi, S.hi, sizeof p.hi); p.d = 0; st.push_back(p); bool give = false;
  while (!st.empty()) { p = st.back(); st.pop_back(); Side q = S; memcpy(q.lo, p.lo, sizeof p.lo); memcpy(q.hi, p.hi, sizeof p.hi); LeafS K_; leaf_init(q, K_); if (K_.mok) { ok.push_back(p); continue; } if (p.d >= 9 || ok.size() + st.size() > 200) { give = true; break; }
    D best = 1e300; Pt3 a, b; for (int t = 0; t < 3; t++) { D m = (p.lo[t] + p.hi[t]) / 2; Pt3 x = p, y = p; x.hi[t] = y.lo[t] = m; x.d = y.d = p.d + 1; Side u = S; LeafS A, B_; memcpy(u.lo, x.lo, sizeof x.lo); memcpy(u.hi, x.hi, sizeof x.hi); leaf_init(u, A); memcpy(u.lo, y.lo, sizeof y.lo); memcpy(u.hi, y.hi, sizeof y.hi); leaf_init(u, B_); D z = std::max(specr(A), specr(B_)); if (z < best) { best = z; a = x; b = y; } }
    st.push_back(a); st.push_back(b); }
  if (give) { side_run(S, o); return; }
#pragma omp atomic
  NPA += ok.size();
#pragma omp atomic
  NLP++;
  bool first = true; for (auto &r : ok) { Side q = S; memcpy(q.lo, r.lo, sizeof r.lo); memcpy(q.hi, r.hi, sizeof r.hi); Out z; side_run(q, z); if (first) { o = z; first = false; } else { o.evals += z.evals; o.nE += z.nE; o.nM += z.nM; o.us += z.us; o.maxd = std::max(o.maxd, z.maxd); if (z.boxes < 0) { o.boxes = -1; memcpy(o.why, z.why, sizeof o.why); memcpy(o.fl, z.fl, sizeof o.fl); memcpy(o.fh, z.fh, sizeof o.fh); } else if (o.boxes > 0) o.boxes += z.boxes; for (auto &b : z.bx) o.bx.push_back(b); } if (o.boxes < 0) return; }
}
// ---------- a side with the kernel's tubes: one certificate for the whole leaf if the tree closes with it, else certificates as high in the tree as they still close everything below them
struct Ch7 { int i; Fl F; int dm; Res R; };
static bool all7(const Side &S, const LeafS &L, const Out &o, int i, const D *lo, const D *hi, std::vector<Ch7> &ch) {
  const Tn &n = o.t[i]; if (n.ax < 0) { Res r; run_box(S, L, lo, hi, r); if (!r.ok) return false; ch.push_back({i, r.F, r.dm, r}); return true; }
  D a[3], b[3]; memcpy(a, hi, sizeof a); memcpy(b, lo, sizeof b); a[n.ax] = b[n.ax] = n.c; return all7(S, L, o, n.l, lo, a, ch) && all7(S, L, o, n.r, b, hi, ch); }
static bool place7(const Side &S, const LeafS &L, const T7 &T, Out &o, int i, const D *lo, const D *hi) {
  D X[6]; if (radii7(S, T, lo, hi, X)) { std::vector<Ch7> ch; XF7 = X; bool ok = all7(S, L, o, i, lo, hi, ch); XF7 = nullptr; if (ok) { o.t[i].tub = 1; memcpy(o.t[i].X, X, sizeof X); o.nT++; for (auto &c : ch) { o.t[c.i].F = c.F; o.t[c.i].dm = c.dm; tnh(o.t[c.i], c.R); } return true; } }
  if (o.t[i].ax < 0) return false; int ax = o.t[i].ax, l = o.t[i].l, r = o.t[i].r; D a[3], b[3]; memcpy(a, hi, sizeof a); memcpy(b, lo, sizeof b); a[ax] = b[ax] = o.t[i].c; return place7(S, L, T, o, l, lo, a) && place7(S, L, T, o, r, b, hi); }
static void side_run7(const Side &S, Out &o) {
  auto T0 = std::chrono::steady_clock::now(); static thread_local T7 T; LeafS L; leaf_init(S, L); leaf7(S, L, T); o.rho = T.rho; auto fin = [&]() { o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); };
  if (!T.mok) { o.boxes = -1; o.evals = 0; o.maxd = 0; snprintf(o.why, sizeof o.why, "t7 %s", T.why); memset(o.f0, 0, sizeof o.f0); o.sc0 = 0; fin(); return; }
  TL7 = &T; L.t7 = &T; D X0[6]; bool c = false; int ev = 0; if (radii7(S, T, S.lo, S.hi, X0)) { XF7 = X0; side_run(S, o); XF7 = nullptr; c = o.boxes > 0; ev = o.evals; if (c) { o.t[0].tub = 1; memcpy(o.t[0].X, X0, sizeof X0); o.nT = 1; o.maxd += 100; } }
  if (!c) { Out q; q.rho = o.rho; side_run(S, q); q.evals += ev; if (q.boxes > 0 && !place7(S, L, T, q, 0, S.lo, S.hi)) { q.boxes = -1; snprintf(q.why, sizeof q.why, "place7"); } o = q; }
  if (o.boxes > 0) { long m = 0; for (auto &n : o.t) if (n.ax < 0 && n.dm >= 0) m++; o.nM = m; std::string s; char b[40]; for (int d = 0; d < 4; d++) { snprintf(b, sizeof b, "%d ", T.sh[d]); s += b; } for (int i = 0; i < 240; i++) { snprintf(b, sizeof b, "%lld ", T.n[i]); s += b; } s += "|"; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { snprintf(b, sizeof b, " %lld", T.Mi[i][k]); s += b; } o.td = s; }
  TL7 = nullptr; fin(); }
// ---------- LEAST KERNEL TIME: one certified tube on the largest box below which a tree of at most bud8 evaluations closes; where it does not, the box is cut (first axis of the failed try) and both halves get their own.
// Price in seconds of the kernel (my test): tube 1.22, box by the mass .085, box by the program .35.  Three sizes of bud8 are tried, the cheapest tree is kept.
static D cost8(const Out &o) { D c = 0; for (auto &n : o.t) { if (n.tub) c += O.prt; if (n.ax < 0) c += n.dm >= 64 ? O.prz : n.dm >= 0 ? O.prm : n.dm == -2 ? 1e6 : n.uk ? .5 : O.prp + .6 * O.prp * ((n.xr[0].kind == 1) + (n.xr[1].kind == 3) + (n.xr[2].kind == 3)); } return c; }
static int graft8(Out &o, int id, const Out &q, int j) { const Tn m = q.t[j]; int tub = o.t[id].tub; D X[6]; memcpy(X, o.t[id].X, sizeof X); o.t[id] = m; o.t[id].tub = tub; memcpy(o.t[id].X, X, sizeof X); if (m.ax >= 0) { Tn z = m; z.ax = -1; z.dm = -2; z.tub = 0; int l = o.t.size(); o.t.push_back(z); o.t.push_back(z); o.t[id].l = l; o.t[id].r = l + 1; graft8(o, l, q, m.l); graft8(o, l + 1, q, m.r); } return 0; }
static bool rec8(const Side &S, const T7 &T, Out &o, int id, const D *lo, const D *hi, int bud, int dep) {
  if (o.evals > O.bud) return false; Side s2 = S; memcpy(s2.lo, lo, sizeof s2.lo); memcpy(s2.hi, hi, sizeof s2.hi); D X[6]; int ax = -1; D ct = 0; if (O.own8) { int b0 = O8B; O8B = std::min(bud, 90); Out q; OWN7 = true; side_run(s2, q); OWN7 = false; O8B = b0; o.evals += q.evals; if (q.boxes > 0 && cost8(q) < 1.5) { graft8(o, id, q, 0); o.boxes += q.boxes; return true; } } bool hv = radii7(S, T, lo, hi, X);
  if (hv) { int b0 = O8B; O8B = bud; Out q; XF7 = X; side_run(s2, q); XF7 = nullptr; O8B = b0; o.evals += q.evals; if (q.boxes > 0) { o.t[id].tub = 1; memcpy(o.t[id].X, X, sizeof X); graft8(o, id, q, 0); o.t[id].tub = 1; o.nT++; o.boxes += q.boxes; return true; } if (q.t[0].ax >= 0) { ax = q.t[0].ax; ct = q.t[0].c; } }
  if (dep >= 24) return false; if (ax < 0) { D w = 0; for (int t = 0; t < 3; t++) { D e = (hi[t] - lo[t]) / std::max(S.hi[t] - S.lo[t], 1e-300); if (e > w) { w = e; ax = t; } } if (ax < 0) return false; ct = cutp(lo[ax], hi[ax]); }
  Tn z; memset(&z.F, 0, sizeof z.F); z.ax = -1; z.c = 0; z.l = z.r = -1; z.dm = -2; int l = o.t.size(); o.t.push_back(z); o.t.push_back(z); o.t[id].ax = ax; o.t[id].c = ct; o.t[id].l = l; o.t[id].r = l + 1; o.maxd = std::max(o.maxd, dep + 1);
  D a[3], b[3]; memcpy(a, hi, sizeof a); memcpy(b, lo, sizeof b); a[ax] = b[ax] = ct; return rec8(S, T, o, l, lo, a, bud, dep + 1) && rec8(S, T, o, l + 1, b, hi, bud, dep + 1); }
static void side_run8(const Side &S, Out &o) {
  auto T0 = std::chrono::steady_clock::now(); static thread_local T7 T; LeafS L; leaf_init(S, L); leaf7(S, L, T); Tn z; memset(&z.F, 0, sizeof z.F); z.ax = -1; z.c = 0; z.l = z.r = -1; z.dm = -2; auto fin = [&]() { o.rho = T.rho; o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); };
  o.boxes = -1; o.evals = 0; o.maxd = 0; memset(o.f0, 0, sizeof o.f0); o.sc0 = 0; o.t.push_back(z); if (!T.mok) { snprintf(o.why, sizeof o.why, "t7 %s", T.why); fin(); return; }
  TL7 = &T; D best = 1e300; int ev = 0; { Out q; O8B = std::min(O.bud, O.fea); side_run(S, q); O8B = 0; ev = q.evals; if (q.boxes <= 0) { o.evals = ev; o.maxd = q.maxd; snprintf(o.why, sizeof o.why, "%s", q.why); TL7 = nullptr; fin(); return; } }      // can the side close at all (a certificate on every box)?
  for (int bud : {36, 150, 600}) { Out q; q.boxes = 0; q.evals = 0; q.maxd = 0; q.t.push_back(z); bool ok = rec8(S, T, q, 0, S.lo, S.hi, bud, 0); ev += q.evals; if (ok) { D c = cost8(q); if (c < best) { best = c; o = q; o.sc0 = c; memset(o.f0, 0, sizeof o.f0); } if (q.nT == 1 && q.boxes <= 14) break; } }
  o.evals = ev; TL7 = nullptr; if (best > 1e299) { o.boxes = -1; snprintf(o.why, sizeof o.why, "rec8"); fin(); return; } o.why[0] = 0;
  long m = 0; for (auto &n : o.t) if (n.ax < 0 && n.dm >= 0) m++; o.nM = m; std::string s; char b[40]; for (int d = 0; d < 4; d++) { snprintf(b, sizeof b, "%d ", T.sh[d]); s += b; } for (int i = 0; i < 240; i++) { snprintf(b, sizeof b, "%lld ", T.n[i]); s += b; } s += "|"; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { snprintf(b, sizeof b, " %lld", T.Mi[i][k]); s += b; } o.td = s; fin(); }
static void pfl(FILE *g, const Fl &F, const int *c) { fprintf(g, " %d%d%d%d%d.%d%d%d.%d%d%d%d.%d%d.%d,%d.%d%d.%d%d", F.u2, F.w3, F.u3, F.xx, F.yy, F.mu, F.la, F.y1, c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11]); if (c[12] || c[13] || c[14]) fprintf(g, c[14] > 9 ? ".%d,%d,%d" : ".%d%d%d", c[14], c[12], c[13]); if (c[15] >= 20000000) fprintf(g, ".G%02d", c[15] - 20000000); else if (c[15]) fprintf(g, ".L%07d", c[15] % 10000000); }
static void prunh(FILE *g, const Fl &F, const RunH &h) {   // tokens of one extra run, as after p
  pfl(g, F, h.fc); for (int z = 0; z < 4; z++) fprintf(g, " %.0f", h.hint[z] * S80);
  for (int q = 0; q < 6; q++) { if (h.lk[q] > 1) { fprintf(g, " ?%d", h.lk[q]); continue; } if (h.lk[q]) { fprintf(g, " w %d", h.ldr[q]); continue; } fprintf(g, " S %d %d %d %d", h.lsw[q], h.lsp[q], h.lsq[q], (int)h.sg[q].size()); for (size_t z = 0; z < h.sg[q].size(); z++) { const Seg &x = h.sg[q][z]; fprintf(g, " %d %d %d %.0f", x.k, x.i, x.d, z + 1 == h.sg[q].size() ? 0. : x.e * 4096 + 1073741824); } } }
static void prunx(FILE *g, const Tn &n) { if (n.xr[0].kind == 1) { fprintf(g, " M"); prunh(g, n.F, n.xr[0]); } if (n.xr[1].kind >= 2 || n.xr[2].kind >= 2) for (int j = 1; j < 3; j++) { const RunH &h = n.xr[j]; if (h.kind == 2) fprintf(g, " b %d", (int)h.sr); else if (h.kind == 3) { fprintf(g, " r %d", (int)h.sr); prunh(g, n.F, h); } else fprintf(g, " b? %d", h.kind); } }
// preorder text: c <axis> <cut at 2^80> .. | m <flags> <direction 0..47> | p <flags> | x (open)
static void ptree(FILE *g, const Out &o, int i) { const Tn &n = o.t[i]; if (n.tub) { fprintf(g, " t"); for (int k = 0; k < 6; k++) fprintf(g, " %.0f", n.X[k] * 4503599627370496.); } if (n.ax >= 0) { fprintf(g, " c %d %.0f", n.ax, n.c * S80); ptree(g, o, n.l); ptree(g, o, n.r); return; }
  if (n.dm == -2) { fprintf(g, " x"); return; } if (n.uk) { fprintf(g, " u %d %d %d %d %d %d %d", n.om[0], n.om[1], n.om[2], n.om[3], n.om[4], n.om[5], n.reg); return; } if (n.unit) fprintf(g, " e %d", n.unit); if (n.dm >= 64) { fprintf(g, " z %d%d%d%d%d.%d%d%d.%d%d %d", n.F.u2, n.F.w3, n.F.u3, n.F.xx, n.F.yy, n.F.mu, n.F.la, n.F.y1, n.F.net, n.F.uU, n.dm - 64); return; } if (n.dm >= 0) { fprintf(g, " m %d%d%d%d%d.%d%d%d.%d%d %d", n.F.u2, n.F.w3, n.F.u3, n.F.xx, n.F.yy, n.F.mu, n.F.la, n.F.y1, n.F.net, n.F.uU, n.dm); return; }
  fprintf(g, n.shq ? " q" : " p"); pfl(g, n.F, n.fc); for (int z = 0; z < 4; z++) fprintf(g, " %.0f", n.hint[z] * S80);
  for (int q = 0; q < 6; q++) { if (n.lk[q] > 1) { fprintf(g, " ?%d", n.lk[q]); continue; } if (n.lk[q]) { fprintf(g, " w %d", n.ldr[q]); continue; } fprintf(g, " S %d %d %d %d", n.lsw[q], n.lsp[q], n.lsq[q], (int)n.sg[q].size()); for (size_t z = 0; z < n.sg[q].size(); z++) { const Seg &x = n.sg[q][z]; fprintf(g, " %d %d %d %.0f", x.k, x.i, x.d, z + 1 == n.sg[q].size() ? 0. : x.e * 4096 + 1073741824); } } prunx(g, n); }
// ---------- a leaf in parts, each with its own matrix, cubics, slope table and tubes (F2NG.PT)
static std::string ptree_s(const Out &o) { char *b = nullptr; size_t n = 0; FILE *g = open_memstream(&b, &n); ptree(g, o, 0); fclose(g); std::string s(b, n); free(b); return s; }
static D rho7(const Side &S, T7 &T) { LeafS L; leaf_init(S, L); if (!L.nw) return 1e9; leaf7(S, L, T); return T.ok ? (std::isfinite(T.rho) ? T.rho : 1e8) : 1e8; }
// error of the certified cubics at 27 points of a part, relative to the unknowns; no contraction: 1000 + rho
static D fit7(const Side &S, T7 &T) { D rho = rho7(S, T); if (!T.mok) return 1e3 + std::min(rho, 1e7); D m = 0; for (int p = 0; p < 27; p++) { int k[3] = {p % 3, p / 3 % 3, p / 9}; D lo[3], hi[3], R[6], q[3]; for (int t = 0; t < 3; t++) { D c = (S.lo[t] + S.hi[t]) / 2, h = (S.hi[t] - S.lo[t]) / 2; q[t] = c + (k[t] - 1) * .98 * h; lo[t] = q[t] - 1e-7 * h; hi[t] = q[t] + 1e-7 * h; } if (!radii7(S, T, lo, hi, R)) return 900; for (int j = 0; j < 6; j++) { cd z(S.cR[j], S.cI[j]); for (int t = 0; t < 3; t++) z += cd(S.V[j][t], S.V[6 + j][t]) * (q[t] - S.pc[t]); m = std::max(m, R[j] / std::max(std::abs(z), 1e-12)); } } return m; }
static int MO[35][3]; static void init_mo() { int n = 0; for (int d = 0; d <= 4; d++) for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { MO[n][0] = d - i; MO[n][1] = i - j; MO[n][2] = j; n++; } }
static const D BIN[5][5] = {{1,0,0,0,0},{1,1,0,0,0},{1,2,1,0,0},{1,3,3,1,0},{1,4,6,4,1}};
static D RCM = 1.01;
// the affine record of a part from the printed polynomials: numbers rounded to 2^-80, radius a little larger than needed (the kernel checks the inclusion with packed values)
// the 35 monomials as the kernel multiplies them (HDP1.KN.msP, plan4: last factor = the last parameter that occurs): ORDER-TWO models c + l + q with ONE remainder for everything of degree 3 and more; checked against the kernel's own numbers (hd/cert/rad_model_v1.py: 24 of 24 to six digits)
struct T3m { D c, l[3], q[6], e; };
static void rerec(Side &S) { if (!S.q || S.q->nu != 6) return; const Cert &c = *S.q; D A[3], H[3]; auto r80 = [](D x) { return std::floor(x * S80 + .5) / S80; }; for (int t = 0; t < 3; t++) { A[t] = r80((S.lo[t] + S.hi[t]) / 2); H[t] = std::max(S.hi[t] - A[t], A[t] - S.lo[t]); S.pc[t] = A[t]; S.h[t] = H[t]; }
  static const int QI[3][3] = {{0, 1, 2}, {1, 3, 4}, {2, 4, 5}}; T3m R[35]; R[0] = T3m{1, {0, 0, 0}, {0, 0, 0, 0, 0, 0}, 0};
  for (int m = 1; m < 35; m++) { const int *e = MO[m]; int t = e[2] ? 2 : e[1] ? 1 : 0, f[3] = {e[0], e[1], e[2]}, k = 0; f[t]--; while (MO[k][0] != f[0] || MO[k][1] != f[1] || MO[k][2] != f[2]) k++; const T3m &p = R[k]; T3m &r = R[m]; D qn = 0; r.c = p.c * A[t]; for (int s = 0; s < 3; s++) r.l[s] = p.l[s] * A[t]; r.l[t] += p.c * H[t]; for (int z = 0; z < 6; z++) { r.q[z] = p.q[z] * A[t]; qn += fabs(p.q[z]); } for (int s = 0; s < 3; s++) r.q[QI[s][t]] += p.l[s] * H[t]; r.e = p.e * (fabs(A[t]) + H[t]) + qn * H[t]; }
  for (int a = 0; a < 6; a++) for (int im = 0; im < 2; im++) { D x0 = 0, l[3] = {0, 0, 0}, q[6] = {0, 0, 0, 0, 0, 0}, r = std::max(c.er[a][0], c.er[a][1]); for (int m = 0; m < 35; m++) { const D p = c.P[a][im][m]; x0 += p * R[m].c; for (int s = 0; s < 3; s++) l[s] += p * R[m].l[s]; for (int z = 0; z < 6; z++) q[z] += p * R[m].q[z]; r += fabs(p) * R[m].e; } for (int z = 0; z < 6; z++) r += fabs(q[z]); r = r * RCM + 1e-15; (im ? S.cI : S.cR)[a] = r80(x0); (im ? S.rI : S.rR)[a] = r80(r); for (int t = 0; t < 3; t++) S.V[a + 6 * im][t] = H[t] > 0 ? r80(l[t] / H[t]) : 0; } }
static std::string rectxt(const Side &S) { if (!S.q) return ""; std::string s = " Q"; char b[60]; auto pr = [&](const D *p, int n) { for (int i = 0; i < n; i++) { snprintf(b, sizeof b, " %.0f", p[i] * S80); s += b; } }; pr(S.pc, 3); pr(S.h, 3); pr(S.cR, 6); pr(S.cI, 6); pr(S.rR, 6); pr(S.rI, 6); pr(&S.V[0][0], 36); return s; }
#include "pair8.inc"
#include "pair10.inc"
static bool partrec(const Side &S0_, int dep, Out &o, std::string &txt) {
  if (S0_.q && (S0_.q->nu == 11 ? O.dir != 2 : O.dir == 1)) return dirrec(S0_, dep, o, txt); if (S0_.q && S0_.q->nu == 11) return pairrec(S0_, dep, o, txt);
  Side S = S0_; rerec(S);
  static thread_local T7 T; D rho = rho7(S, T); std::string yt; if (T.mok && rho < 1e7) { char b[40]; for (int i = 0; i < 72; i++) { snprintf(b, sizeof b, " %lld", T.Yi[i]); yt += b; } }
  if (T.mok && rho < 1e7) { Out q; q.boxes = -1; side_run8(S, q); o.evals += q.evals; o.maxd = std::max(o.maxd, q.maxd); if (q.boxes > 0) { o.boxes += q.boxes; o.nM += q.nM; o.nT += q.nT; o.np++; o.rho = std::max(o.rho, rho); o.sc0 += cost8(q); txt += rectxt(S) + " P" + yt + " " + q.td + ptree_s(q); return true; } memcpy(o.why, q.why, sizeof o.why); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); }
  else { snprintf(o.why, sizeof o.why, "rho"); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); }
  if (dep >= O.pdep || o.evals > O.pbud) return false; D best = 1e300; int ax = -1; D ct = 0; for (int t = 0; t < 3; t++) { if (!(S.hi[t] > S.lo[t])) continue; D m = std::floor((S.lo[t] + S.hi[t]) / 2 * S80 + .5) / S80; Side a = S, b = S; a.hi[t] = b.lo[t] = m; rerec(a); rerec(b); T7 T2; D z = S.q ? std::max(fit7(a, T2), fit7(b, T2)) : std::max(rho7(a, T2), rho7(b, T2)); if (z < best) { best = z; ax = t; ct = m; } }
  if (ax < 0) return false; char b[80]; snprintf(b, sizeof b, " C %d %.0f", ax, ct * S80); txt += b; Side l = S, r = S; l.hi[ax] = r.lo[ax] = ct; return partrec(l, dep + 1, o, txt) && partrec(r, dep + 1, o, txt); }
static void side_part(const Side &S, Out &o) { auto T0 = std::chrono::steady_clock::now(); o.boxes = o.evals = o.maxd = 0; o.sc0 = 0; o.why[0] = 0; memset(o.f0, 0, sizeof o.f0); std::string t; bool ok = partrec(S, 0, o, t); if (ok) { o.ptxt = t; o.why[0] = 0; } else o.boxes = -1; o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); }
// ---------- input
static Dag rdag(std::istream &f, int no) { Dag d; int n; f >> n; d.n.resize(n); for (auto &x : d.n) { std::string o; f >> o; x.o = o[0]; x.a = x.b = 0; x.x = x.y = 0; if (x.o == 'c') f >> x.x >> x.y; else if (x.o == 'v' || x.o == 'n') f >> x.a; else f >> x.a >> x.b; } d.out.resize(no); for (auto &x : d.out) f >> x; return d; }
// ---------- check of the chart input: the five formulas of mu must agree at a solution (tiny box at the centre of the leaf box, exact start)
static int chk5(const std::vector<Side> &SS) {
  struct St { int n = 0, bad = 0, nonw = 0; D mx = 0; }; std::map<std::string, St> Z; int t0 = O.tube; O.tube = 6;
  for (const Side &S : SS) { St &z = Z[S.tag]; LeafS L; leaf_init(S, L); if (!L.nw) { z.nonw++; continue; } D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D c = (S.lo[t] + S.hi[t]) / 2, w = (S.hi[t] - S.lo[t]) * 1e-7; lo[t] = c - w; hi[t] = c + w; }
    Box B; box_init(B, lo, hi, S.c->eU); if (S.c->A0 == -99 && S.c->E0 == 1) B.Up[1] = gmul(gpar(0), gpar(1)); if (S.c->A0 == -98) { B.Up[1] = gcst(1); B.Rp[1] = gcst(1); } if (S.c->half) { D u0 = B.c[0]; G r = gsq(gpar(0), 1 / sqrt(u0), 0); B.eU = S.c->eU / 2; B.Up[1] = r; } G env[9]; TubeI I; tube(S, L, lo, hi, env, I);
    static std::vector<G> v; Inp in = mkInp(*S.c, env, S.s, v); Fl F; memset(&F, 0, sizeof F); Ed E = edges(in, F, false); cd m[5]; bool ok[5]; for (int n = 0; n < 5; n++) { Fl Fn = F; Fn.mu = n; Fn.la = Fn.y1 = 0; Ms M = masses(E, Fn, true); ok[n] = !M.mu.a.bad; D s = pow(B.c[0], (D)M.mu.p / B.eU) * pow(B.c[1], (D)M.mu.q); if (S.c->half) s = pow(sqrt(B.c[0]), (D)M.mu.p / B.eU) * pow(B.c[1], (D)M.mu.q); m[n] = cd(M.mu.a.x[0], M.mu.a.y[0]) * s; if (ok[n] && gdev(M.mu.a) > .01 * gab(M.mu.a)) ok[n] = false; }
    int b = -1; for (int n = 0; n < 5; n++) if (ok[n]) { b = n; break; } if (b < 0) { z.bad++; continue; } z.n++; for (int n = 0; n < 5; n++) if (ok[n]) z.mx = std::max(z.mx, std::abs(m[n] - m[b]) / std::abs(m[b])); }
  O.tube = t0; for (auto &q : Z) printf("CHK5 %s sides %d largest relative difference of the mass formulas %.2e  no sharp formula %d  no Newton %d\n", q.first.c_str(), q.second.n, q.second.mx, q.second.bad, q.second.nonw); return 0; }
// ---------- state of the leaf's own certificate in the engine: Newton (nw), slope matrix (mok), largest weighted row sum of M over the whole leaf
static int chk6(const std::vector<Side> &SS) { std::map<std::string, std::array<long, 6>> Z; int n = SS.size(); std::vector<std::array<int, 3>> q(n);
#pragma omp parallel for schedule(dynamic, 16)
  for (int i = 0; i < n; i++) { LeafS L; leaf_init(SS[i], L); D m = 0; if (L.nw) for (int a = 0; a < 6; a++) { D s = 0; for (int b = 0; b < 6; b++) s += L.M[a][b] * L.g[b]; s /= L.g[a]; if (!(s <= m)) m = s; } q[i] = {L.nw, L.nw && L.mok, !(m < 1e9) ? 4 : m < .5 ? 0 : m < 1 ? 1 : m < 4 ? 2 : 3}; }
  for (int i = 0; i < n; i++) { auto &z = Z[SS[i].tag]; z[0]++; if (!q[i][0]) z[1]++; else if (!q[i][1]) z[2]++; if (q[i][0]) { if (q[i][2] >= 1 && q[i][1]) z[3]++; if (q[i][2] == 2) z[4]++; if (q[i][2] >= 3) z[5]++; } }
  long a[6] = {0}; for (auto &z : Z) for (int k = 0; k < 6; k++) a[k] += z.second[k]; printf("CHK6 all %ld: Newton failed %ld, slope matrix refused %ld, accepted with row sum above .5 %ld, row sum 1 to 4 %ld, above 4 %ld\n", a[0], a[1], a[2], a[3], a[4], a[5]);
  for (auto &z : Z) printf("  %-34s %6ld  Newton failed %ld  refused %ld  | row sum 1..4 %ld  >4 %ld\n", z.first.c_str(), z.second[0], z.second[1], z.second[2], z.second[4], z.second[5]); return 0; }
// ---------- at the place where the search of an open side stops: which size of box closes there?  k = smallest number of halvings of all three widths of the leaf box; 99: none up to 2^-44
static int chk7(const std::vector<Side> &SS) { int n = SS.size(); struct Q { int open = 0, k = 99, nop = 0; char why[24]; D rq = 0, c[3]; int faces = 0; }; std::vector<Q> q(n);
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < n; i++) { Out o; const Side &S = SS[i]; side_run(S, o); if (o.boxes > 0) continue; Q &z = q[i]; z.open = 1; LeafS L; leaf_init(S, L); D c[3]; for (int t = 0; t < 3; t++) { c[t] = (o.fl[t] + o.fh[t]) / 2; z.c[t] = c[t]; } if (o.fl[0] <= 0) z.faces |= 1; if (o.fh[2] >= 1) z.faces |= 2;
    for (int k = 0; k <= 44; k++) { D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D w = (S.hi[t] - S.lo[t]) / 2 * pow(2., -k); lo[t] = std::max(S.lo[t], c[t] - w); hi[t] = std::min(S.hi[t], c[t] + w); } Res r; run_box(S, L, lo, hi, r); snprintf(z.why, sizeof z.why, "%s", r.why); z.nop = r.nopen; z.rq = r.rq; if (r.ok) { z.k = k; break; } } }
  std::map<std::string, std::map<int, int>> H; std::map<int, int> A; std::map<std::string, std::map<std::string, int>> Wh; int no = 0;
  for (int i = 0; i < n; i++) if (q[i].open) { no++; int b = q[i].k >= 99 ? 99 : q[i].k / 4 * 4; H[SS[i].tag][b]++; A[b]++; if (q[i].k >= 99) Wh[SS[i].tag][q[i].why]++; }
  printf("CHK7 sides %d open %d; halvings needed at the stopping place (99 = no size closes):", n, no); for (auto &a : A) printf("  %d: %d", a.first, a.second); printf("\n");
  for (auto &h : H) { printf("  %-32s", h.first.c_str()); for (auto &a : h.second) printf("  %d: %d", a.first, a.second); if (Wh.count(h.first)) { printf("   | never:"); for (auto &a : Wh[h.first]) printf(" %s %d", a.first.c_str(), a.second); } printf("\n"); }
  int m = 0; for (int i = 0; i < n && m < abs(O.nd); i++) if (q[i].open && q[i].k >= 99) { m++; printf("    never: %s %s %d at %.9g %.9g %.9g  %s rq %.2g\n", SS[i].tag.c_str(), SS[i].s > 0 ? "S" : "N", SS[i].leaf, q[i].c[0], q[i].c[1], q[i].c[2], q[i].why, q[i].rq); }
  return 0; }
static void side_part2(const Side &S, Out &o) { D b0 = O.bud, f0 = O.fea; int p0 = O.pdep, a0 = O.aff; side_part(S, o); (void)b0; (void)f0; (void)p0; (void)a0; }
// ---------- 2026-12-24: the search with affine boxes: one evaluation of the mass gives Im mu = m0 + m.q + rest, so an admissible point (mu real) lies in the slab |m0 + m.q| <= rest: contraction to a tilted box, then the end test there
struct AB { D c[3], A[3][3]; int dep, con, al; };
static std::atomic<long> NGVB{0}, NLVB{0};
static int run_aff(const Side &S, const LeafS &L, const AB &b, Res &R) { D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D w = 0; for (int u = 0; u < 3; u++) w += fabs(b.A[t][u]); lo[t] = b.c[t] - w; hi[t] = b.c[t] + w; } AFC = b.c; AFM = b.A; MUG = gbad(); ZOK = false; run_box(S, L, lo, hi, R); AFC = nullptr; AFM = nullptr; return 0; }
struct AR { int ev = 0, nm = 0, nz = 0, np = 0, nc = 0, na = 0, md = 0, op = 0, parts = 0; D K = 0; std::map<std::string, int> why; };
// one part: matrix, cubics and slope table of the part; tree of affine boxes, each with its own certified radii
static bool part_aff(const Side &S, AR &o, int bud, FILE *dbg) {
  static thread_local T7 T; LeafS L; leaf_init(S, L); if (!L.nw) { o.why["newton"]++; return false; } leaf7(S, L, T); if (!T.mok) { o.why["slopes"]++; return false; } L.t7 = &T;
  std::vector<AB> st; AB b; memset(&b, 0, sizeof b); for (int t = 0; t < 3; t++) { b.c[t] = (S.lo[t] + S.hi[t]) / 2; b.A[t][t] = (S.hi[t] - S.lo[t]) / 2; } st.push_back(b); int ev = 0;
  while (!st.empty()) { b = st.back(); st.pop_back(); if (ev >= bud || b.dep > O.dep) { o.op += 1 + st.size(); o.ev += ev; if (getenv("AFFAIL")) { Res R; run_aff(S, L, b, R); fprintf(stderr, "FAIL %s %s %d %s ev %d dep %d why %s | x %.6f %.6f %.6f rel %.3f %.3f %.3f | mu %.4g%+.4gi rem %.2g bad %d ;", S.tag.c_str(), S.s > 0 ? "S" : "N", S.leaf, S.kt.c_str() + 16, ev, b.dep, R.why, b.c[0], b.c[1], b.c[2], (b.c[0] - S.lo[0]) / (S.hi[0] - S.lo[0]), (b.c[1] - S.lo[1]) / (S.hi[1] - S.lo[1]), (b.c[2] - S.lo[2]) / (S.hi[2] - S.lo[2]), MUG.x[0], MUG.y[0], MUG.e + MUG.f, (int)MUG.bad); if (ZOK) for (int n = 0; n < 5; n++) { const G &z = ZB[n].a; fprintf(stderr, " n%d Z %.2g%+.2gi lin %.1g rest %.1g D2 %.2g..;", n, z.x[0], z.y[0], fabs(z.y[1]) + fabs(z.y[2]) + fabs(z.y[3]), z.f, DB[n].a.x[0]); } fprintf(stderr, "\n"); } return false; } o.md = std::max(o.md, b.dep); Res R; run_aff(S, L, b, R); ev++; o.K += O.prt;
    if (dbg && ev <= O.nd) { const G &m = MUG; D q = m.f; for (int k = 4; k < 10; k++) q += fabs(m.y[k]); fprintf(dbg, "ev %d dep %d con %d ok %d dm %d why %s rq %.3g own %d ref %.3g | c %.5f %.5f %.5f A %.2g %.2g %.2g ; %.2g %.2g %.2g | mu %.4g%+.4gi re lin %.2g %.2g %.2g im lin %.3g %.3g %.3g quad+rem %.3g rem %.3g bad %d sm %.2g %.2g %.2g\n", ev, b.dep, b.con, R.ok, R.dm, R.why, R.rq, R.own, R.ref, b.c[0], b.c[1], b.c[2], b.A[1][0], b.A[1][1], b.A[1][2], b.A[2][0], b.A[2][1], b.A[2][2], m.x[0], m.y[0], m.x[1], m.x[2], m.x[3], m.y[1], m.y[2], m.y[3], q, m.f, m.bad, R.sm[0], R.sm[1], R.sm[2]); }
    if (R.ok) { if (R.dm >= 64) { o.nz++; o.K += O.prz; } else if (R.dm >= 0) { o.nm++; o.K += O.prm; } else { o.np++; o.K += O.prp + .6 * O.prp * std::max(0, R.nseg - 6) / 6.; } continue; }
    int bn = -1, bu = 1; D br = 1e9; if (R.ref == 0) { if (O.aff >= 2 && ZOK) { for (int n = 0; n < 5; n++) { const G &m = ZB[n].a; if (m.bad) continue; D q = m.f; for (int k = 4; k < 10; k++) q += fabs(m.y[k]); for (int u = 1; u < 3; u++) { D e = 1.002 * q / std::max(fabs(m.y[1 + u]), 1e-300); if (e < br) { br = e; bn = n; bu = u; } } } } else if (!MUG.bad) { ZB[0].a = MUG; const G &m = MUG; D q = m.f; for (int k = 4; k < 10; k++) q += fabs(m.y[k]); for (int u = 1; u < 3; u++) { D e = 1.002 * q / std::max(fabs(m.y[1 + u]), 1e-300); if (e < br) { br = e; bn = 0; bu = u; } } } }
    if (bn >= 0 && br < O.crat && b.con < O.cmax) { const G &m = ZB[bn].a; int u = bu; D mu = m.y[1 + u], ce = m.y[0] / mu; AB n = b; for (int t = 0; t < 3; t++) { D a = b.A[t][u]; n.c[t] = b.c[t] - ce * a; for (int s = 0; s < 3; s++) if (s != u) n.A[t][s] = b.A[t][s] - a * m.y[1 + s] / mu; n.A[t][u] = a * br; } n.con = b.con + 1; o.nc++; o.K += O.prm; st.push_back(n); continue; }      // q_u = - ce - sum (m_s / mu) q_s + br q'
    if (O.ali && R.ref == 0 && b.con > 0 && b.al < O.ali) { int q = -1; D bw = 0; G m; bool have = false; if (!MUG.bad) { m = MUG; have = true; } if (have) { for (int u = 1; u < 3; u++) { if (fabs(m.x[1 + u]) > bw) { bw = fabs(m.x[1 + u]); q = u; } } D a0 = m.x[1], a1 = q > 0 ? m.x[1 + q] : 0, rh = q > 0 && a1 != 0 ? a0 / a1 : 1e9; if (fabs(rh) > .1 && fabs(rh) < O.alm) { AB n = b; for (int t = 0; t < 3; t++) { n.A[t][0] = b.A[t][0] - rh * b.A[t][q]; n.A[t][q] = b.A[t][q] * (1 + fabs(rh)); } n.al = b.al + 1; n.con = std::max(0, b.con - 1); o.na++; st.push_back(n); continue; } } }
    o.why[R.why]++; int k = 0; D w = -1; if (R.ref == 0) for (int t = 0; t < 3; t++) { D v = R.sm[t]; if (v > w) { w = v; k = t; } } if (!(w > 0)) { D e = -1; for (int t = 0; t < 3; t++) { D v = 0; for (int q = 0; q < 3; q++) v = std::max(v, fabs(b.A[q][t]) / std::max(1e-300, S.hi[q] - S.lo[q])); if (v > e) { e = v; k = t; } } }
    AB x = b, y = b; for (int t = 0; t < 3; t++) { D a = b.A[t][k] / 2; x.c[t] = b.c[t] - a; y.c[t] = b.c[t] + a; x.A[t][k] = y.A[t][k] = a; } x.dep = y.dep = b.dep + 1; x.con = y.con = std::max(0, b.con - 1); x.al = y.al = b.al; st.push_back(x); st.push_back(y); }
  o.ev += ev; o.parts++; return true; }
static bool rec_aff(const Side &S, AR &o, int dep, FILE *dbg) {
  AR z = o; if (part_aff(S, z, O.bud, dbg)) { o = z; return true; } o.ev = z.ev; o.why = z.why; if (dep >= O.pdep) { o.op++; return false; }
  D best = 1e300; int ax = -1; D ct = 0; for (int t = 0; t < 3; t++) { if (!(S.hi[t] > S.lo[t])) continue; D m = std::floor((S.lo[t] + S.hi[t]) / 2 * S80 + .5) / S80; Side a = S, b = S; a.hi[t] = b.lo[t] = m; T7 T2; D q = std::max(rho7(a, T2), rho7(b, T2)); if (q < best) { best = q; ax = t; ct = m; } } if (ax < 0) return false;
  Side l = S, r = S; l.hi[ax] = r.lo[ax] = ct; return rec_aff(l, o, dep + 1, dbg) && rec_aff(r, o, dep + 1, dbg); }

// ---------- tilted regions: x0 = y0, x_s = al (y0 - c0) + be y_s + cs, x_d = ga (y0 - c0) + de y_s + ep y_d + cd  (|y_s|, |y_d| <= 1); y1 = y_s, y2 = y_d.  The region is a leaf of the chart with the variables substituted
struct RG { D c0, h0, cs, cd, al, be, ga, de, ep; int s, d, dep, con, ali; };
static int addn(Dag &d, char o, int a, int b, D x = 0) { Nd n; n.o = o; n.a = a; n.b = b; n.x = x; n.y = 0; d.n.push_back(n); return d.n.size() - 1; }
static Dag affdag(const Dag &q, const RG &r) { Dag o; int v0 = addn(o, 'v', 0, 0), v1 = addn(o, 'v', 1, 0), v2 = addn(o, 'v', 2, 0);
  auto lin = [&](D c, D a, D b, D e, bool dd) { int z = addn(o, 'a', addn(o, 'c', 0, 0, c), addn(o, 'm', addn(o, 'c', 0, 0, b), v1)); if (a != 0) z = addn(o, 'a', z, addn(o, 'm', addn(o, 'c', 0, 0, a), v0)); if (dd) z = addn(o, 'a', z, addn(o, 'm', addn(o, 'c', 0, 0, e), v2)); return z; };
  int xs = lin(r.cs - r.al * r.c0, r.al, r.be, 0, false), xd = lin(r.cd - r.ga * r.c0, r.ga, r.de, r.ep, true); std::vector<int> m(q.n.size());
  for (size_t k = 0; k < q.n.size(); k++) { Nd n = q.n[k]; if (n.o == 'v') { if (n.a == 0) { m[k] = v0; continue; } if (n.a < 3) { m[k] = n.a == r.s ? xs : xd; continue; } } else if (n.o == 'n') n.a = m[n.a]; else if (n.o != 'c') { n.a = m[n.a]; n.b = m[n.b]; } o.n.push_back(n); m[k] = o.n.size() - 1; }
  for (int z : q.out) o.out.push_back(m[z]); return o; }
static void mkside(const Side &S, const RG &r, Side &T, Chart &C) { C = *S.c; C.P = affdag(S.c->P, r); C.F = affdag(S.c->F, r); T = S; T.c = &C; D p[3]; p[0] = r.c0; p[r.s] = r.cs; p[r.d] = r.cd; T.pc[0] = r.c0; T.pc[1] = T.pc[2] = 0; T.h[0] = r.h0; T.h[1] = T.h[2] = 1; T.lo[0] = r.c0 - r.h0; T.hi[0] = r.c0 + r.h0; T.lo[1] = T.lo[2] = -1; T.hi[1] = T.hi[2] = 1;
  for (int j = 0; j < 12; j++) { D &c = j < 6 ? T.cR[j] : T.cI[j - 6]; c = j < 6 ? S.cR[j] : S.cI[j - 6]; for (int t = 0; t < 3; t++) c += S.V[j][t] * (p[t] - S.pc[t]); T.V[j][0] = S.V[j][0] + S.V[j][r.s] * r.al + S.V[j][r.d] * r.ga; T.V[j][1] = S.V[j][r.s] * r.be + S.V[j][r.d] * r.de; T.V[j][2] = S.V[j][r.d] * r.ep; } }
static std::atomic<long> KN[2][4];
static void kcount(const Res &R, bool hv) { if (R.dm >= 0) return; bool f = R.xr[0].kind == 1, x = R.xr[1].kind >= 2 || R.xr[2].kind >= 2; KN[hv ? 1 : 0][(f ? 2 : 0) + (x ? 1 : 0)]++; }
struct A3 { int nown = 0, cown = 0; int nhp = 0, nhv = 0, out = 0, fits = 0, reg = 0, con = 0, fin = 0, nm = 0, open = 0, evs = 0, sizeb = 0; D K = 0; std::map<std::string, int> why; };
static thread_local G Z5[5];
// one evaluation of a region: 1 closed (one box), 0 not; ZB, MUG set when the tube exists
static int probe(const Side &T, T7 &t7, Res &R) { LeafS L; leaf_init(T, L); if (!L.nw) return -1; leaf7(T, L, t7); if (!t7.mok) return -2; L.t7 = &t7; ZOK = false; MUG = gbad(); D ac[3], aa[3][3]; memset(aa, 0, sizeof aa); for (int t = 0; t < 3; t++) { ac[t] = (T.lo[t] + T.hi[t]) / 2; aa[t][t] = (T.hi[t] - T.lo[t]) / 2; } AFC = ac; AFM = aa; run_box(T, L, T.lo, T.hi, R); AFC = nullptr; AFM = nullptr; return R.ok ? 1 : 0; }
static D bestratio(int &bn) { bn = -1; D br = 1e9; if (ZOK) for (int n = 0; n < (ZSOK ? 6 : 5); n++) { const G &m = ZN(n); if (m.bad) continue; D q = (n == 5 ? std::max(MGE, 1.) : 1.) * m.f; for (int k2 = 4; k2 < 10; k2++) q += fabs(m.y[k2]); D e = 1.002 * q / std::max(fabs(m.y[3]), 1e-300); if (e < br) { br = e; bn = n; } } return br; }
static void cutrg(const RG &r, int k, RG &a, RG &b) { a = r; b = r; a.dep = b.dep = r.dep + 1; a.ali = b.ali = std::max(0, r.ali - 1);
  if (k == 0) { D h = r.h0 / 2; for (RG *z : {&a, &b}) { D e = z == &a ? -h : h; z->c0 = r.c0 + e; z->h0 = h; z->cs = r.cs + r.al * e; z->cd = r.cd + r.ga * e; } }
  else if (k == 1) { for (RG *z : {&a, &b}) { D e = z == &a ? -.5 : .5; z->cs = r.cs + r.be * e; z->cd = r.cd + r.de * e; z->be = r.be / 2; z->de = r.de / 2; } }
  else { a.cd = r.cd - r.ep / 2; b.cd = r.cd + r.ep / 2; a.ep = b.ep = r.ep / 2; } }
static void setx2(const RG &r) { X2F = true; if (r.s == 2) { X2C[0] = r.cs - r.al * r.c0; X2C[1] = r.al; X2C[2] = r.be; X2C[3] = 0; } else { X2C[0] = r.cd - r.ga * r.c0; X2C[1] = r.ga; X2C[2] = r.de; X2C[3] = r.ep; } }
// a frame: one fit (matrix, cubics, slope table) on a tilted region; smaller tilted boxes inside it are tested with their own certified radii, without a new fit
struct FR { RG r; Chart C; Side T; LeafS L; T7 t7; int st = 0; };
static std::shared_ptr<FR> mkframe(const Side &S, const RG &r, A3 &o) { auto f = std::make_shared<FR>(); f->r = r; mkside(S, r, f->T, f->C); f->T.c = &f->C; o.fits++; leaf_init(f->T, f->L); if (!f->L.nw) { f->st = -1; o.why["newton"]++; return f; } leaf7(f->T, f->L, f->t7); if (!f->t7.mok) { f->st = -2; o.why["slopes"]++; return f; } f->L.t7 = &f->t7; f->st = 1; return f; }
static int evalr(FR &f, const RG &r, Res &R, A3 &o) { o.evs++; AB b; const RG &g = f.r; memset(&b, 0, sizeof b); b.c[0] = r.c0; b.A[0][0] = r.h0;
  b.c[1] = (r.cs - g.cs - g.al * (r.c0 - g.c0)) / g.be; b.A[1][0] = (r.al - g.al) * r.h0 / g.be; b.A[1][1] = r.be / g.be;
  b.c[2] = (r.cd - g.cd - g.ga * (r.c0 - g.c0) - g.de * b.c[1]) / g.ep; b.A[2][0] = ((r.ga - g.ga) * r.h0 - g.de * b.A[1][0]) / g.ep; b.A[2][1] = (r.de - g.de * b.A[1][1]) / g.ep; b.A[2][2] = r.ep / g.ep;
  X2F = true; { D q0, q1, q2, q3; if (g.s == 2) { q0 = g.cs - g.al * g.c0; q1 = g.al; q2 = g.be; q3 = 0; } else { q0 = g.cd - g.ga * g.c0; q1 = g.ga; q2 = g.de; q3 = g.ep; } X2C[0] = q0; X2C[1] = q1; X2C[2] = q2; X2C[3] = q3; }
  run_aff(f.T, f.L, b, R); if (!R.ok && O.gv == 2 && !(O.lvp > 0) && R.ref == 0 && ZOK) { Res Rg; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; GVF = 2; run_aff(f.T, f.L, b, Rg); GVF = 0; if (Rg.ok) { R = Rg; NGVB++; } else { memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; } } if (!R.ok && O.lvp > 0 && R.ref == 0 && ZOK) for (int g_ = O.gv; g_ >= 0; g_ -= 2) { Res Rg; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; GVF = g_; LVM = 1; MGH = O.mgl; run_aff(f.T, f.L, b, Rg); LVM = 0; GVF = 0; MGH = 1; if (Rg.ok) { R = Rg; NLVB++; LTB = true; break; } memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; if (!strcmp(Rg.why, "no light")) break; } if (!R.ok && O.hvp > 0 && R.ref == 0 && ZOK) { bool any = false; for (int n = 0; n < 5; n++) if (!ZB[n].a.bad) any = true; if (any) { Res R2; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; HVM = 1; run_aff(f.T, f.L, b, R2); HVM = 0; if (R2.ok) { if (MSF || SZN >= 0 || ZKD) { R2.ok = false; } }
    if (R2.ok) { R = R2; o.nhp++; kcount(R2, true); return 1; } if (strcmp(R2.why, "no heavy")) { R = R2; } memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; } } if (R.ok) kcount(R, false); return R.ok ? 1 : R.ref > 0 ? -1 : 0; }
static D boxK(const Res &R) { return R.dm >= 64 ? O.prz : R.dm >= 0 ? O.prm : O.prp + .6 * O.prp * std::max(0, R.nseg - 6) / 6.; }
// the region does not meet the box of the side: nothing to show
static bool outside(const Side &S, const RG &r) { D ws = fabs(r.al) * r.h0 + fabs(r.be), wd = fabs(r.ga) * r.h0 + fabs(r.de) + fabs(r.ep); if (r.cs - ws > S.hi[r.s] || r.cs + ws < S.lo[r.s] || r.cd - wd > S.hi[r.d] || r.cd + wd < S.lo[r.d]) return true;
  // x_s = al (x0 - c0) + be y_s + cs inside the side: y_s range; then x_d
  D a = -1, b = 1; if (r.be > 0) { D e = fabs(r.al) * r.h0; a = std::max(a, (S.lo[r.s] - r.cs - e) / r.be); b = std::min(b, (S.hi[r.s] - r.cs + e) / r.be); if (a > b) return true; } D m = (a + b) / 2, w = (b - a) / 2, c = r.cd + r.de * m, v = fabs(r.ga) * r.h0 + fabs(r.de) * w + fabs(r.ep); return c - v > S.hi[r.d] || c + v < S.lo[r.d]; }
static void reg4(const Side &S, RG r, std::shared_ptr<FR> f, A3 &o, FILE *dbg, D par) {
  if (outside(S, r)) { o.out++; return; }
  if (o.evs > O.pbud) { o.open++; return; } Res R; D mu0 = 0, mu1 = 0; bool hm = false; int bn = -1; D br = 1e9; int k = 0; bool fresh = false;
  for (int it = 0; it < 14; it++) { k = f->st == 1 ? evalr(*f, r, R, o) : -1; bool small = r.h0 < .6 * f->r.h0 || r.be < .6 * f->r.be || r.ep < .6 * f->r.ep;
    if (k == 1) { o.K += O.prt + boxK(R); o.fin++; if (R.dm == 99) o.nhv++; else if (R.dm >= 64) o.sizeb++; else if (R.dm >= 0) o.nm++; return; }
    if (k == 0) br = bestratio(bn); else { br = 1e9; bn = -1; }
    if (k < 0) { if (small) { f = mkframe(S, r, o); o.K += O.prP; fresh = true; if (f->st == 1) continue; } break; }
    // is the error of the fit the larger part?  then a new fit
    { const G &m = bn >= 0 ? ZB[bn].a : MUG; if (small && !fresh && (bn >= 0 || !MUG.bad)) { D q = 0; for (int k2 = 4; k2 < 10; k2++) q += fabs(m.y[k2]); if (m.f > O.frt * q && r.dep - f->r.dep >= 2) { f = mkframe(S, r, o); o.K += O.prP; fresh = true; continue; } } }
    if (!MUG.bad) { hm = true; mu0 = MUG.x[1]; mu1 = MUG.x[2]; }
    if (bn >= 0 && br < O.crat) { const G &m = ZB[bn].a; D mu = m.y[3], ce = m.y[0] / mu, a0 = m.y[1] / mu, a1 = m.y[2] / mu; RG n = r; n.cd = r.cd - r.ep * ce; n.ga = r.ga - r.ep * a0 / r.h0; n.de = r.de - r.ep * a1; n.ep = r.ep * br; n.con = 1; r = n; o.con++; o.K += O.prt + O.prm; if (outside(S, r)) { o.out++; return; } continue; }
    if (O.ali && r.ali < O.ali && r.con && hm && fabs(mu1) > 0) { D rh = mu0 / mu1; if (fabs(rh) > .15 && fabs(rh) < O.alm) { RG n = r; n.al = r.al - rh * r.be / r.h0; n.ga = r.ga - rh * r.de / r.h0; n.be = r.be * (1 + fabs(rh)); n.de = r.de * (1 + fabs(rh)); n.ali++; r = n; continue; } }
    break; }
  if (k == 0 && r.con && !fresh && r.dep - f->r.dep >= O.rfd) { auto f2 = mkframe(S, r, o); o.K += O.prP; if (f2->st == 1) { f = f2; int q = evalr(*f, r, R, o); if (q == 1) { o.K += O.prt + boxK(R); o.fin++; if (R.dm == 99) o.nhv++; else if (R.dm >= 64) o.sizeb++; else if (R.dm >= 0) o.nm++; return; } } }
  if (r.dep >= O.rdep) { o.open++; o.why[R.why]++; if (getenv("AFDH") && f->st == 1) { static int cnt = 0; if (cnt++ < atoi(getenv("AFDH"))) { fprintf(stderr, "DETAIL heavy %s %s %d\n", S.tag.c_str(), S.s > 0 ? "S" : "N", S.leaf); AB b; const RG &g = f->r; memset(&b, 0, sizeof b); b.c[0] = r.c0; b.A[0][0] = r.h0; b.c[1] = (r.cs - g.cs - g.al * (r.c0 - g.c0)) / g.be; b.A[1][0] = (r.al - g.al) * r.h0 / g.be; b.A[1][1] = r.be / g.be; b.c[2] = (r.cd - g.cd - g.ga * (r.c0 - g.c0) - g.de * b.c[1]) / g.ep; b.A[2][0] = ((r.ga - g.ga) * r.h0 - g.de * b.A[1][0]) / g.ep; b.A[2][1] = (r.de - g.de * b.A[1][1]) / g.ep; b.A[2][2] = r.ep / g.ep; Res R3; HVM = 1; DBG = stderr; EDB = stderr; run_aff(f->T, f->L, b, R3); DBG = nullptr; EDB = nullptr; HVM = 0; fprintf(stderr, "\n   nu %.3g .. %.3g why %s frame dep %d rho %.3g\n", HVL, HVU, R3.why, f->r.dep, f->t7.rho); } } if (getenv("AFFAIL")) fprintf(stderr, "OPEN %s %s %d %s dep %d why %s x0 %.6f+-%.2g cs %.6f be %.2g cd %.6f ep %.2g s %d mu %.4g%+.3gi bad %d ratio %.3g con %d rq %.2g\n", S.tag.c_str(), S.s > 0 ? "S" : "N", S.leaf, S.kt.c_str() + 16, r.dep, R.why, r.c0, r.h0, r.cs, r.be, r.cd, r.ep, r.s, MUG.x[0], MUG.y[0], (int)MUG.bad, br, r.con, R.rq); return; }
  int c = 0; if (k < 0) { D e = -1, v[3] = {r.h0 / (S.hi[0] - S.lo[0]), r.be / (S.hi[r.s] - S.lo[r.s]), r.ep / (S.hi[r.d] - S.lo[r.d])}; for (int t = 0; t < 3; t++) if (v[t] > e) { e = v[t]; c = t; } }
  else if (r.con == 0 && O.tri) { D best = 1e300; D sm[3] = {R.sm[0], R.sm[1], R.sm[2]}; for (int t = 0; t < 3; t++) { RG a, b; cutrg(r, t, a, b); D s = 0; for (RG *z : {&a, &b}) { Res R2; int q = evalr(*f, *z, R2, o); int bq; D e = q == 1 ? 0 : q < 0 ? 40 : std::min(20., bestratio(bq)); s += e < O.crat ? .3 * e : e; } s *= 1 - 1e-3 * sm[t] / (1e-9 + sm[0] + sm[1] + sm[2]); if (s < best) { best = s; c = t; } } }
  else { D w = -1; for (int t = 0; t < (r.con ? 2 : 3); t++) { D v = R.sm[t]; if (v > w) { w = v; c = t; } } if (!(w > 0)) c = r.dep % (r.con ? 2 : 3); }
  RG a, b; cutrg(r, c, a, b); reg4(S, a, f, o, dbg, br); reg4(S, b, f, o, dbg, br); }
static void side_aff(const Side &S, FILE *g) { A3 o, z; auto T0 = std::chrono::steady_clock::now(); FILE *dbg = getenv("AFDBG") ? stderr : nullptr; int bd = 0; for (int d = 2; d >= 1; d--) { RG r; r.d = d; r.s = 3 - d; r.c0 = (S.lo[0] + S.hi[0]) / 2; r.h0 = (S.hi[0] - S.lo[0]) / 2; r.cs = (S.lo[r.s] + S.hi[r.s]) / 2; r.be = (S.hi[r.s] - S.lo[r.s]) / 2; r.cd = (S.lo[d] + S.hi[d]) / 2; r.ep = (S.hi[d] - S.lo[d]) / 2; r.al = r.ga = r.de = 0; r.dep = r.con = r.ali = 0; z = A3(); if (dbg) fprintf(dbg, "== d %d\n", d); { auto f = mkframe(S, r, z); z.K += O.prP; reg4(S, r, f, z, dbg, 1e9); } if (d == 2 || (z.open == 0 && (o.open > 0 || z.K < o.K)) || (o.open > 0 && z.open < o.open)) { o = z; bd = d; } }
  double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - T0).count(); std::string w; for (auto &p : o.why) w += " " + p.first + ":" + std::to_string(p.second);
#pragma omp critical
  { fprintf(g, "%s\t%s\t%s\t%d\t%s\tK %.1f\td %d\tfinal %d\tsize %d\tmass %d\tcontract %d\topen %d\tevs %d\tfits %d\theavy %d+%d\tms %.0f\t%s\n", S.kt.c_str(), S.tag.c_str(), S.s > 0 ? "S" : "N", S.leaf, o.open ? "OPEN" : "closed", o.K, bd, o.fin, o.sizeb, o.nm, o.con, o.open, o.evs, o.fits, o.nhv, o.nhp, ms, w.c_str()); fflush(g); }
}

// ---------- 2026-12-24: every region with its own fit, and the certificate as text for Q2AF.RootAV1 (gen_af.py reads it)
// coordinates of the Lean record: y0 = x0, y1 = y_s / 2, y2 = y_d / 2 (boxes [-1/2, 1/2]), centre of parameter 0 = the centre of the leaf
static void rerec5(const Side &S, const RG &r, Side &T) { const Cert &c = *S.q; auto r80 = [](D x) { return std::floor(x * S80 + .5) / S80; }; D H[3], X0[3], XL[3][3] = {{0}}; for (int t = 0; t < 3; t++) { D a = r80((T.lo[t] + T.hi[t]) / 2); H[t] = std::max(T.hi[t] - a, a - T.lo[t]); T.pc[t] = a; T.h[t] = H[t]; }
  X0[0] = T.pc[0]; XL[0][0] = H[0]; X0[r.s] = r.cs + r.al * (T.pc[0] - r.c0) + 2 * r.be * T.pc[1]; XL[r.s][0] = r.al * H[0]; XL[r.s][1] = 2 * r.be * H[1]; X0[r.d] = r.cd + r.ga * (T.pc[0] - r.c0) + 2 * r.de * T.pc[1] + 2 * r.ep * T.pc[2]; XL[r.d][0] = r.ga * H[0]; XL[r.d][1] = 2 * r.de * H[1]; XL[r.d][2] = 2 * r.ep * H[2];
  static const int QI[3][3] = {{0, 1, 2}, {1, 3, 4}, {2, 4, 5}}; T3m R[35]; R[0] = T3m{1, {0, 0, 0}, {0, 0, 0, 0, 0, 0}, 0}; D nx[3]; for (int t = 0; t < 3; t++) nx[t] = fabs(XL[t][0]) + fabs(XL[t][1]) + fabs(XL[t][2]);
  for (int m = 1; m < 35; m++) { const int *e = MO[m]; int t = e[2] ? 2 : e[1] ? 1 : 0, f[3] = {e[0], e[1], e[2]}, k = 0; f[t]--; while (MO[k][0] != f[0] || MO[k][1] != f[1] || MO[k][2] != f[2]) k++; const T3m &p = R[k]; T3m &z = R[m]; D qn = 0; z.c = p.c * X0[t]; for (int u = 0; u < 3; u++) z.l[u] = p.l[u] * X0[t] + p.c * XL[t][u]; for (int u = 0; u < 6; u++) { z.q[u] = p.q[u] * X0[t]; qn += fabs(p.q[u]); } for (int u = 0; u < 3; u++) for (int v = 0; v < 3; v++) z.q[QI[u][v]] += p.l[u] * XL[t][v]; z.e = p.e * (fabs(X0[t]) + nx[t]) + qn * nx[t]; }
  for (int a = 0; a < 6; a++) for (int im = 0; im < 2; im++) { D x0 = 0, l[3] = {0, 0, 0}, q[6] = {0, 0, 0, 0, 0, 0}, w = std::max(c.er[a][0], c.er[a][1]); for (int m = 0; m < 35; m++) { const D p = c.P[a][im][m]; x0 += p * R[m].c; for (int u = 0; u < 3; u++) l[u] += p * R[m].l[u]; for (int u = 0; u < 6; u++) q[u] += p * R[m].q[u]; w += fabs(p) * R[m].e; } for (int u = 0; u < 6; u++) w += fabs(q[u]); w = w * RCM + 1e-15; (im ? T.cI : T.cR)[a] = r80(x0); (im ? T.rI : T.rR)[a] = r80(w); for (int t = 0; t < 3; t++) T.V[a + 6 * im][t] = H[t] > 0 ? r80(l[t] / H[t]) : 0; } }
static D PC0(const Side &S) { return S.q ? 0 : S.pc[0]; }
static void mkside5(const Side &S, const RG &r, Side &T, Chart &C) { RG g = r; g.be = 2 * r.be; g.de = 2 * r.de; g.ep = 2 * r.ep; C = *S.c; C.P = affdag(S.c->P, g); C.F = affdag(S.c->F, g); T = S; T.c = &C; D e0 = S.pc[0] - r.c0, p[3]; p[0] = S.pc[0]; p[r.s] = r.cs + r.al * e0; p[r.d] = r.cd + r.ga * e0;
  T.pc[1] = T.pc[2] = 0; T.h[1] = T.h[2] = .5; T.lo[0] = r.c0 - r.h0; T.hi[0] = r.c0 + r.h0; T.lo[1] = T.lo[2] = -.5; T.hi[1] = T.hi[2] = .5;
  for (int j = 0; j < 12; j++) { D &c = j < 6 ? T.cR[j] : T.cI[j - 6]; c = j < 6 ? S.cR[j] : S.cI[j - 6]; for (int t = 1; t < 3; t++) c += S.V[j][t] * (p[t] - S.pc[t]); T.V[j][0] = S.V[j][0] + S.V[j][r.s] * r.al + S.V[j][r.d] * r.ga; T.V[j][1] = S.V[j][r.s] * g.be + S.V[j][r.d] * g.de; T.V[j][2] = S.V[j][r.d] * g.ep; } }
static std::shared_ptr<FR> mkframe5(const Side &S, const RG &r, A3 &o) { auto f = std::make_shared<FR>(); f->r = r; mkside5(S, r, f->T, f->C); f->T.c = &f->C; if (S.q) rerec5(S, r, f->T); o.fits++; leaf_init(f->T, f->L); if (!f->L.nw) { f->st = -1; o.why["newton"]++; return f; } leaf7(f->T, f->L, f->t7); if (!f->t7.mok) { f->st = -2; o.why["slopes"]++; return f; } f->L.t7 = &f->t7; f->st = 1; return f; }
static AB ab5(const RG &r) { AB b; memset(&b, 0, sizeof b); b.c[0] = r.c0; b.A[0][0] = r.h0; b.A[1][1] = b.A[2][2] = .5; return b; }
struct EV { int xr = -1, xm = 0; int sz = -1, ms = 0; int k = 0; bool lt = false; bool hv = false, zd = false, own = false; int hb = 0; D hl = 0, hu = 0; D X[6]; };
static thread_local bool V1BAD = false; static std::atomic<long> NXR{0}; static int r_dep(const FR &f) { return f.r.dep; } static std::atomic<long> NV1{0};
static void eval5(FR &f, Res &R, EV &v, A3 &o) { o.evs++; ZSOK = false; ZOK = false; AB b = ab5(f.r); v = EV(); LTB = false; X2F = false; run_aff(f.T, f.L, b, R); if (R.ok && V1BAD && R.dm < 0 && !ZKD && R.xr[0].kind) { R.ok = false; snprintf(R.why, sizeof R.why, "mirror"); NV1++; } if (!R.ok && O.gv == 2 && !(O.lvp > 0) && R.ref == 0 && ZOK) { Res Rg; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; GVF = 2; run_aff(f.T, f.L, b, Rg); GVF = 0; if (Rg.ok) { R = Rg; NGVB++; } else { memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; } } v.zd = R.ok && ZKD; v.sz = R.ok ? SZN : -1; v.ms = R.ok && !ZKD && SZN < 0 && MSF; if (R.ok && !ZKD) kcount(R, false);
  if (!R.ok && O.lvp > 0 && R.ref == 0 && ZOK) for (int g_ = O.gv; g_ >= 0; g_ -= 2) { Res Rg; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; GVF = g_; LVM = 1; MGH = O.mgl; run_aff(f.T, f.L, b, Rg); LVM = 0; GVF = 0; MGH = 1; if (Rg.ok) { R = Rg; NLVB++; LTB = true; break; } memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; if (!strcmp(Rg.why, "no light")) break; } if (LTB) { v.lt = true; v.hb = HVB; v.hl = HVL; v.hu = HVU; } if (!R.ok && O.hvp > 0 && R.ref == 0 && ZOK) { bool any = false; for (int n = 0; n < 5; n++) if (!ZB[n].a.bad) any = true; if (any) { Res R2; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; HVM = 1; MGH = O.mgh; run_aff(f.T, f.L, b, R2); HVM = 0; MGH = 1; if (R2.ok) { if (MSF || SZN >= 0 || ZKD) { R2.ok = false; } }
    if (R2.ok) { R = R2; o.nhp++; kcount(R2, true); v.hv = true; v.hb = HVB; v.hl = HVL; v.hu = HVU; } else if (strcmp(R2.why, "no heavy")) R = R2; if (!R2.ok) { memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; } } }
  if (!R.ok && O.rk && R.ref == 0 && ZOK && (r_dep(f) >= O.rkd)) for (int rl = 0; rl < 3 && !R.ok; rl++) for (int md = 0; md < 3 && !R.ok; md++) { const int m_ = md == 0 ? 0 : md == 1 ? 2 : 1; if (rl && m_ == 0) continue; Res R2; W zs[5], ds[5]; memcpy(zs, ZB, sizeof zs); memcpy(ds, DB, sizeof ds); G mg = MUG; FVM = m_ == 0; LVM = m_ == 2; HVM = m_ == 1; REF = rl == 0; RNF = rl; MGH = O.mgw; run_aff(f.T, f.L, b, R2); FVM = LVM = HVM = 0; REF = RNF = 0; MGH = 1;
    if (R2.ok && !(MSF || SZN >= 0 || ZKD)) { R = R2; v.xr = rl; v.xm = m_; v.hb = HVB; v.hl = HVL; v.hu = HVU; v.zd = false; v.sz = -1; v.ms = 0; v.hv = v.lt = false; NXR++; } else { memcpy(ZB, zs, sizeof zs); memcpy(DB, ds, sizeof ds); MUG = mg; ZOK = true; } }
  if (v.hv && getenv("AF5D")) { fprintf(stderr, "HEAVY %s %s %d region cs %.12g be %.6g cd %.12g ep %.6g c0 %.12g h0 %.6g nu %.12g %.12g\n", f.T.tag.c_str(), f.T.s > 0 ? "S" : "N", f.T.leaf, f.r.cs, f.r.be, f.r.cd, f.r.ep, f.r.c0, f.r.h0, v.hl, v.hu); Res R9; HVM = 1; DBG = stderr; EDB = stderr; run_aff(f.T, f.L, b, R9); DBG = nullptr; EDB = nullptr; HVM = 0; fprintf(stderr, "\n"); }
  v.k = R.ok ? 1 : R.ref > 0 ? -1 : 0; v.own = R.ok && (R.ref > 0 || OWN7); if (R.ref == 0 && !OWN7) { D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D w = 0; for (int u = 0; u < 3; u++) w += fabs(b.A[t][u]); lo[t] = b.c[t] - w; hi[t] = b.c[t] + w; } AFC = b.c; AFM = b.A; if (!radii7(f.T, f.t7, lo, hi, v.X)) v.k = -1; AFC = nullptr; AFM = nullptr; } }
static std::string n80(D v) { char b[80]; snprintf(b, sizeof b, " %.0f", std::floor(v * S80 + .5)); return b; }
static std::string ptxt5(const FR &f, const EV &v) { if (v.own) return " W"; std::string s = " V"; char b[64]; for (int i = 0; i < 72; i++) { snprintf(b, sizeof b, " %lld", f.t7.Yi[i]); s += b; } for (int d = 0; d < 4; d++) { snprintf(b, sizeof b, " %d", f.t7.sh[d]); s += b; } for (int i = 0; i < 240; i++) { snprintf(b, sizeof b, " %lld", f.t7.n[i]); s += b; } s += " |"; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { snprintf(b, sizeof b, " %lld", f.t7.Mi[i][k]); s += b; } s += " t"; for (int k = 0; k < 6; k++) { snprintf(b, sizeof b, " %.0f", v.X[k] * 4503599627370496.); s += b; } return s; }
static std::string fl5(const Fl &F) { char b[16]; snprintf(b, sizeof b, " %d%d%d%d%d", F.u2, F.w3, F.u3, F.xx, F.yy); return b; }
static std::string rg5(const Side &S, const RG &r) { D e0 = PC0(S) - r.c0; return " [" + n80(r.cs + r.al * e0) + n80(r.al) + n80(2 * r.be) + n80(r.cd + r.ga * e0) + n80(r.ga) + n80(2 * r.de) + n80(2 * r.ep) + n80(r.c0 - r.h0) + n80(r.c0 + r.h0); }
// a direction u with Re u <= 0 and Re (u Z) > 0 on the box
static bool udir5(const W &Z, D &ur, D &ui) { const G &g = Z.a; D best = 0; int bk = -1; for (int k = 384; k <= 1152; k++) { D c = k == 384 || k == 1152 ? 0 : cos(2 * M_PI * k / 1536), s = sin(2 * M_PI * k / 1536); W t = wv(gcst(c, s)) * Z; if (t.a.bad) continue; D l = t.a.x[0] - 1.004 * (nl(t.a.x) + nq(t.a.x) + MGE * t.a.e); (void)g; if (l > best) { best = l; bk = k; ur = c; ui = s; } } return bk >= 0; }
static std::string leaf5(const FR &f, const Res &R, const EV &v) { char b[200]; if (v.zd) { int n = R.dm - 1; D ur = 0, ui = 0; if (!udir5(ZB[n], ur, ui)) return ""; snprintf(b, sizeof b, " %d", n); return " d" + fl5(R.F) + b + n80(ur) + n80(ui); }
  if (v.ms) { snprintf(b, sizeof b, " m %d%d%d%d%d.%d%d%d.%d%d %d", R.F.u2, R.F.w3, R.F.u3, R.F.xx, R.F.yy, R.F.mu, R.F.la, R.F.y1, R.F.net, R.F.uU, R.dm); return b; }
  if (v.sz >= 0) { snprintf(b, sizeof b, " %d %d", v.sz, R.dm - 64); return " Z" + fl5(R.F) + b; }
  Out q; Tn z; memset(&z.F, 0, sizeof z.F); z.ax = -1; z.c = 0; z.l = z.r = -1; z.F = R.F; z.dm = R.dm; z.tub = 0; tnh(z, R); q.t.push_back(z); std::string s = ptree_s(q); if (v.hv || v.lt) { snprintf(b, sizeof b, " %d %.0f %.0f", v.hb, v.hl > 0 ? std::floor(v.hl * S80) : 0., std::ceil(v.hu * S80)); s = std::string(v.lt ? " y" : " h") + b + s; } if (v.xr >= 0) { snprintf(b, sizeof b, " j %d %d %d %.0f %.0f", v.xr, v.xm, v.hb, v.xm == 0 ? S80 : v.hl > 0 ? std::floor(v.hl * S80) : 0., v.xm == 0 ? S80 : std::ceil(v.hu * S80)); s = b + s; } return s; }
static bool notreal() { if (!ZSOK || !ZOK) return false; const G &m = ZSH.a; if (m.bad) return false; D q = std::max(MGE, 1.) * m.f; for (int k2 = 1; k2 < 10; k2++) q += fabs(m.y[k2]); return fabs(m.y[0]) > 1.01 * q; }      // the sharp exact mass is not real on the box: leaf i
static void reg5(const Side &S, RG r, A3 &o, std::string &tx) {
  Res R; EV v; int k = 0; std::shared_ptr<FR> f; D mu0 = 0, mu1 = 0; bool hm = false; int bn = -1; D br = 1e9;
  for (int it = 0; it < 16; it++) { tx += rg5(S, r); if (outside(S, r)) { o.out++; tx += " O"; return; } if (o.evs > O.pbud) { o.open++; tx += " X"; return; } f = mkframe5(S, r, o);
    if (O.ocr > 0 && f->L.nw) { OWN7 = true; Res R0; EV v0; eval5(*f, R0, v0, o); OWN7 = false; if (v0.k == 1) { std::string l = leaf5(*f, R0, v0); const bool hb_ = v0.hv && (l.find(" M") != std::string::npos || l.find(" b ") != std::string::npos || l.find(" r ") != std::string::npos); if (!hb_ && !l.empty() && l.find('?') == std::string::npos && l.find(" x") == std::string::npos) { o.K += .2 + (v0.zd ? O.prm : boxK(R0)); o.fin++; o.nown++; if (R0.dm >= 64) o.sizeb++; else if (R0.dm >= 0) o.nm++; tx += " F" + rectxt(f->T) + ptxt5(*f, v0) + l; return; } }
      else if (notreal()) { v0.own = true; o.K += .2 + O.prm; o.fin++; o.nown++; o.nm++; tx += " F" + rectxt(f->T) + ptxt5(*f, v0) + " i"; return; }
      else if (ZOK) { int b0 = -1; const D r0 = 1.03 * bestratio(b0); if (b0 >= 0 && r0 < O.ocr) { v0.own = true; if (b0 == 5) NSHM++; const G &m = ZN(b0); D mu = m.y[3], ce = m.y[0] / mu, a0 = m.y[1] / mu, a1 = m.y[2] / mu; RG n = r; n.cd = r.cd - r.ep * ce; n.ga = r.ga - r.ep * a0 / r.h0; n.de = r.de - r.ep * a1; n.ep = r.ep * r0; n.con = 1; char b[60]; snprintf(b, sizeof b, " %d", b0);
          tx += " K" + rectxt(f->T) + ptxt5(*f, v0) + fl5(R0.F) + b + n80(1 / (2 * mu)) + n80(-ce / 2 + a0 * (r.c0 - PC0(S)) / (2 * r.h0)) + n80(-a0 / (2 * r.h0)) + n80(-a1) + n80(r0 / 2 * (1 + 1e-7) + 1e-20); r = n; o.con++; o.cown++; o.K += .2 + O.prm; continue; } } }
    if (f->st != 1) { k = -1; break; } eval5(*f, R, v, o); k = v.k;
    if (k == 1) { std::string l = leaf5(*f, R, v); if (!O.mrk && (v.hv || v.lt) && (l.find(" M") != std::string::npos || l.find(" b ") != std::string::npos || l.find(" r ") != std::string::npos)) { k = 0; o.why["text-heavy"]++; } else if (l.empty() || l.find('?') != std::string::npos || l.find(" x") != std::string::npos) { k = 0; o.why[l.empty() ? "text-zd" : l.find('?') != std::string::npos ? "text-rule" : "text-open"]++; if (getenv("TXD")) fprintf(stderr, "TXT %s\n", l.c_str()); } else { o.K += (v.own ? .2 : O.prP + O.prt) + (v.zd ? O.prm : boxK(R)); o.fin++; if (R.dm >= 64) o.sizeb++; else if (R.dm >= 0) o.nm++; tx += " F" + rectxt(f->T) + ptxt5(*f, v) + l; return; } }
    if (k < 0) break; if (notreal()) { o.K += (v.own ? .2 : O.prP + O.prt) + O.prm; o.fin++; o.nm++; tx += " F" + rectxt(f->T) + ptxt5(*f, v) + " i"; return; } br = 1.03 * bestratio(bn); if (!MUG.bad) { hm = true; mu0 = MUG.x[1]; mu1 = MUG.x[2]; }
    if (bn >= 0 && br < O.crat) { const G &m = ZN(bn); D mu = m.y[3], ce = m.y[0] / mu, a0 = m.y[1] / mu, a1 = m.y[2] / mu; if (bn == 5) NSHM++; RG n = r; n.cd = r.cd - r.ep * ce; n.ga = r.ga - r.ep * a0 / r.h0; n.de = r.de - r.ep * a1; n.ep = r.ep * br; n.con = 1; char b[60]; snprintf(b, sizeof b, " %d", bn);
      tx += " K" + rectxt(f->T) + ptxt5(*f, v) + fl5(R.F) + b + n80(1 / (2 * mu)) + n80(-ce / 2 + a0 * (r.c0 - PC0(S)) / (2 * r.h0)) + n80(-a0 / (2 * r.h0)) + n80(-a1) + n80(br / 2 * (1 + 1e-7) + 1e-20); r = n; o.con++; o.K += O.prP + O.prt + O.prm; continue; }
    if (O.ali && r.ali < O.ali && r.con && hm && fabs(mu1) > 0) { D rh = mu0 / mu1; if (fabs(rh) > .15 && fabs(rh) < O.alm) { RG n = r; n.al = r.al - rh * r.be / r.h0; n.ga = r.ga - rh * r.de / r.h0; n.be = r.be * (1 + fabs(rh)); n.de = r.de * (1 + fabs(rh)); n.ali++; r = n; tx += " A"; continue; } }
    break; }
  if (r.dep >= O.rdep && getenv("XTDN")) { static int c_ = 0; if (c_++ < atoi(getenv("XTDN"))) { XTD = 1; EV v_; Res Rq; const int fw_ = O.fw; if (getenv("XTL")) { O.fw = 7; DBG = stderr; } fprintf(stderr, "== open box c0 %.5f h0 %.3g cs %.5f be %.3g cd %.5f ep %.3g why %s\n", f->r.c0, f->r.h0, f->r.cs, f->r.be, f->r.cd, f->r.ep, R.why); eval5(*f, Rq, v_, o); XTD = 0; O.fw = fw_; DBG = nullptr; } }
  if (r.dep >= O.rdep) { o.open++; o.why[R.why]++; tx += " X"; return; }
  const bool nov = O.xsh && !O.xsv && isX(*S.c) && r.d == 2 && r.con;      // fold29: only after a contraction; before it (frame fails, ratio too large) the height may be cut like the others
  //      // the third axis (v) is left to the contraction by the sharp mass
  const D qa_ = r.h0 / (S.hi[0] - S.lo[0]), qb_ = r.be / (S.hi[r.s] - S.lo[r.s]); auto thin = [&](int t) { return O.xan > 0 && ((t == 0 && qa_ * O.xan < qb_) || (t == 1 && qb_ * O.xan < qa_)); };      // xan: no cut of an axis that is already xan times shorter than the other
  int c = 0; if (k < 0) { D e = -1, q[3] = {r.h0 / (S.hi[0] - S.lo[0]), r.be / (S.hi[r.s] - S.lo[r.s]), r.ep / (S.hi[r.d] - S.lo[r.d])}; if (O.xsh && isX(*S.c)) { q[0] = r.h0; q[1] = r.be; q[2] = r.ep * O.xvw; } for (int t = 0; t < (nov ? 2 : 3); t++) if (q[t] > e) { e = q[t]; c = t; } }
  else if (k == 0 && O.trs && (!strncmp(R.why, "open", 4) || !strncmp(R.why, "mirror", 6))) { D best = 1e300; const D q0[3] = {r.h0 / (S.hi[0] - S.lo[0]), r.be / (S.hi[r.s] - S.lo[r.s]), r.ep / (S.hi[r.d] - S.lo[r.d])}; for (int t = 0; t < (nov ? 2 : 3); t++) { if (thin(t)) continue; RG a, b; cutrg(r, t, a, b); D s = 0; for (RG *z : {&a, &b}) { Res R2; EV v2; auto f2 = mkframe5(S, *z, o); int q = -1; if (f2->st == 1) { eval5(*f2, R2, v2, o); q = v2.k; } s += q == 1 ? 0 : q < 0 ? 30 : std::min(25., std::max(0., R2.score)); } s -= 1e-3 * log2(q0[t] + 1e-30); if (s < best) { best = s; c = t; } } }
  else if (r.con == 0 && O.tri) { D best = 1e300; D sm[3] = {R.sm[0], R.sm[1], R.sm[2]}; for (int t = 0; t < 3; t++) { RG a, b; cutrg(r, t, a, b); D s = 0; for (RG *z : {&a, &b}) { Res R2; EV v2; auto f2 = mkframe5(S, *z, o); int q = -1; if (f2->st == 1) { eval5(*f2, R2, v2, o); q = v2.k; } int bq; D e = q == 1 ? 0 : q < 0 ? 40 : std::min(20., bestratio(bq)); s += e < O.crat ? .3 * e : e; } s *= 1 - 1e-3 * sm[t] / (1e-9 + sm[0] + sm[1] + sm[2]); if (s < best) { best = s; c = t; } } }
  else { D w = -1; for (int t = 0; t < (r.con || nov ? 2 : 3); t++) { if (thin(t)) continue; D q = R.sm[t]; if (q > w) { w = q; c = t; } } if (!(w > 0)) c = r.dep % (r.con || nov ? 2 : 3); }
  RG a, b; cutrg(r, c, a, b); char q[40]; snprintf(q, sizeof q, " C %d", c); tx += q; reg5(S, a, o, tx); reg5(S, b, o, tx); }
static std::vector<std::array<D, 9>> REGV; static int REGD = 2;
static void side5(const Side &S, FILE *g) { V1BAD = S.q && S.q->pc[2] < S.q->hh[2]; A3 o, z; std::string to; auto T0 = std::chrono::steady_clock::now(); int bd = 0; for (int d = 2; d >= 1; d--) { if (d == 1 && O.xsh && !O.xsv && isX(*S.c)) break; RG r; r.d = d; r.s = 3 - d; r.c0 = (S.lo[0] + S.hi[0]) / 2; r.h0 = (S.hi[0] - S.lo[0]) / 2; r.cs = (S.lo[r.s] + S.hi[r.s]) / 2; r.be = (S.hi[r.s] - S.lo[r.s]) / 2; r.cd = (S.lo[d] + S.hi[d]) / 2; r.ep = (S.hi[d] - S.lo[d]) / 2; r.al = r.ga = r.de = 0; r.dep = r.con = r.ali = 0; if (!REGV.empty()) { if (d != REGD) continue; const auto &q = REGV.at(S.leaf); r.al = q[1] / S80; r.ga = q[4] / S80; r.c0 = (q[7] + q[8]) / 2 / S80; r.h0 = (q[8] - q[7]) / 2 / S80; r.cs = q[0] / S80 + r.al * r.c0; r.be = q[2] / 2 / S80; r.cd = q[3] / S80 + r.ga * r.c0; r.de = q[5] / 2 / S80; r.ep = q[6] / 2 / S80; r.con = 1; }      /* start region number S.leaf of the file reg= (printed form, units 2^-80) */ z = A3(); std::string t = d == 1 ? "1" : "0"; reg5(S, r, z, t);
      if (d == 2 || !REGV.empty() || (z.open == 0 && (o.open > 0 || z.K < o.K)) || (o.open > 0 && z.open < o.open)) { o = z; to = t; bd = d; } }
  double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - T0).count(); std::string w; for (auto &p : o.why) w += " " + p.first + ":" + std::to_string(p.second);
#pragma omp critical
  { fprintf(g, "%s\t%s\t%s\t%d\t%s\tK %.1f\td %d\tfinal %d\tsize %d\tmass %d\tcontract %d\topen %d\tevs %d\tfits %d own %d %d\theavy %d\tms %.0f\t%s\t%s\n", S.kt.c_str(), S.tag.c_str(), S.s > 0 ? "S" : "N", S.leaf, o.open ? "OPEN" : "closed", o.K, bd, o.fin, o.sizeb, o.nm, o.con, o.open, o.evs, o.fits, o.nown, o.cown, o.nhp, ms, w.c_str(), o.open ? "" : to.c_str()); fflush(g); }
}
int main(int ac, char **av) {
  for (int i = 4; i < ac; i++) { std::string a = av[i]; auto e = a.find('='); std::string k = a.substr(0, e); D v = atof(a.c_str() + e + 1);
#define OP(n) if (k == #n) O.n = v;
    OP(cen) OP(cap2) OP(rsv) OP(gv) OP(mrk) OP(rd) OP(sq) OP(sqe) OP(trs) OP(mgl) OP(mgh) OP(mgf) OP(mgw) OP(rk) OP(rkd) OP(kwn) OP(xiv) OP(xsh) OP(xsv) OP(xsm) OP(xan) OP(xvw) OP(ycl) OP(xcp) OP(lvp) OP(per) OP(nit) OP(mir) OP(r4) OP(uni) OP(uk) OP(ukm) if (k == "lean" && v) { O.eps = 0; O.e2 = 0; O.tau1 = 0; O.rl = 0; O.laf = 0; O.mir = 4; O.r4 = 1; O.uk = 1; O.uni = 1; O.top = .85; O.prog = 4; O.crit = 1; } OP(tube) OP(bud) OP(m8) OP(own8) OP(fea) OP(dep) OP(rcp) OP(verb) OP(cap) OP(mar) OP(tree) OP(prog) OP(eps) OP(nd) OP(mass) OP(fw) OP(shift) OP(top) if (k == "mgn") MGN = v; if (k == "mgq") MGQ = v; if (k == "mgd") MGDZ = v; if (k == "mge") MGE = v; if (k == "fcm") FCM = v; if (k == "fmm") FMM = v; OP(ph1) OP(sc) OP(slo) OP(dir) OP(drop) OP(rmin) OP(siz) OP(hv) OP(aff) OP(crat) OP(cmax) OP(ali) OP(alm) OP(prP) OP(inr) OP(rdep) OP(tri) OP(frt) OP(hvy) OP(rfd) OP(hvp) OP(efb) OP(ocr) OP(prz) OP(sw) OP(yown) OP(pp) OP(pdep) OP(pbud) OP(prt) OP(prm) OP(prp) OP(geo) OP(part) OP(crit) OP(mlf) OP(cutl) OP(tau1) OP(e2) OP(zr) OP(spv) OP(y1f) OP(bal) OP(r5f) OP(uel) OP(laf) OP(rl) OP(cc) }
  init3(); init_dir(); init7(); if (getenv("YFILE")) { std::ifstream f(getenv("YFILE")); std::string a, b; while (f >> a >> b) { std::array<D, 72> v; for (auto &x : v) f >> x; YM[a + " " + b] = v; } fprintf(stderr, "Y of %zu leaves\n", YM.size()); } std::map<std::string, Chart> CH;
  { std::ifstream f(av[1]); std::string w; while (f >> w) { if (w != "CHART") { fprintf(stderr, "chart file: %s\n", w.c_str()); return 2; } Chart c; f >> c.tag >> c.cls >> c.eU >> c.A0 >> c.nA >> c.wo >> c.kp >> c.E0 >> c.nE >> c.S0 >> c.S1 >> c.nS >> c.D1 >> c.D2 >> c.D3; if (!isG(c)) for (int z : {c.D1, c.D2, c.D3, c.A0, c.E0, c.S0}) if ((3 * z) % c.eU) c.half = true; c.P = rdag(f, isG(c) ? 10 : 7); c.F = rdag(f, 6); CH[c.tag] = c; } }
  static std::map<std::string, uk::Chart> UM; { bool g = false; for (auto &c : CH) g = g || isG(c.second) || isK(c.second); if (!g) uk::read_charts(av[1], UM); } for (auto &c : CH) { const std::string &t = c.first; auto has = [&](const char *x) { return t.find(x) != std::string::npos; }; c.second.z3 = has("face_GZ3_") || has("face_MZ3_"); auto it = UM.find(t);
    if (it != UM.end() && !c.second.half && (has("face_G3_") || has("face_GZ_") || has("face_GZ1_") || has("face_GZ3_"))) { c.second.ukp = &it->second; c.second.ukr = has("face_GZ3_") || has("face_GZ1_"); } }
  std::vector<Side> SS; { std::ifstream f(av[2]); std::string ln; while (std::getline(f, ln)) { std::istringstream g(ln); Side s; std::string sd; g >> s.kt >> s.tag >> sd >> s.leaf; s.s = sd == "S" ? 1 : -1; auto rd = [&](D *p, int n) { for (int i = 0; i < n; i++) { std::string t; g >> t; p[i] = strtod(t.c_str(), 0) / S80; } };
      rd(s.pc, 3); rd(s.h, 3); rd(s.cR, 6); rd(s.cI, 6); rd(s.rR, 6); rd(s.rI, 6); rd(&s.V[0][0], 36); rd(s.lo, 3); rd(s.hi, 3); if (!g) continue; auto it = CH.find(s.tag); if (it == CH.end()) continue; s.c = &it->second; SS.push_back(s); } }
  // certificate file (argument cert=FILE): name side cls nu m leaf | pc 3 | hh 3 | lo 3 hi 3 | per unknown re 35 im 35 rr ri (numbers at 2^-64)
  for (int i = 4; i < ac; i++) { if (!strncmp(av[i], "zonef=", 6)) { std::ifstream f(av[i] + 6); int k; std::array<D, 6> z; while (f >> k) { for (D &x : z) f >> x; if (k == 1 || k == 2) ZNF[k].push_back(z); } } if (!strncmp(av[i], "cellf=", 6)) { std::ifstream f(av[i] + 6); std::string nm; std::array<D, 6> z; while (f >> nm) { for (D &x : z) { f >> x; x /= S80; } CBF[nm] = z; } } } if (O.drop) printf("region: zones %zu + %zu, cells of %zu certificates\n", ZNF[1].size(), ZNF[2].size(), CBF.size());
  for (int i = 4; i < ac; i++) { if (!strncmp(av[i], "reg=", 4)) { std::ifstream f(av[i] + 4); std::array<D, 9> q; while (true) { bool ok = true; for (D &x : q) if (!(f >> x)) ok = false; if (!ok) break; REGV.push_back(q); } fprintf(stderr, "start regions %zu\n", REGV.size()); } if (!strncmp(av[i], "regd=", 5)) REGD = atoi(av[i] + 5); }
  init_mo(); if (getenv("RCM")) RCM = atof(getenv("RCM")); CPX = O.xcp; if (getenv("REFN")) REFN = atoi(getenv("REFN")); static std::vector<Cert> CC; static std::vector<Chart> KC; for (int i = 4; i < ac; i++) if (!strncmp(av[i], "cert=", 5)) { std::ifstream f(av[i] + 5); std::string ln; std::vector<Side> S2; const D S64 = 18446744073709551616.0; std::vector<std::string> LL; while (std::getline(f, ln)) LL.push_back(ln); CC.resize(LL.size()); KC.resize(LL.size()); size_t nc = 0;
    for (auto &l : LL) { std::istringstream g(l); Side s; std::string sd; Cert &c = CC[nc]; int cls; g >> s.kt >> sd >> cls >> c.nu >> c.m >> s.leaf; s.s = sd == "S" ? 1 : -1; for (D &x : c.pc) { g >> x; x /= S64; } for (D &x : c.hh) { g >> x; x /= S64; } for (D &x : s.lo) { g >> x; x = std::floor(x * 1048576) / 1048576; } for (D &x : s.hi) { g >> x; x = std::ceil(x * 1048576) / 1048576; } for (int a = 0; a < c.nu; a++) { for (int im = 0; im < 2; im++) for (D &x : c.P[a][im]) { g >> x; x /= S64; } for (D &x : c.er[a]) { g >> x; x /= S64; } } if (!g || (c.nu != 6 && (c.nu != 11 || s.leaf != 0))) continue;
      const Chart &b = CH[std::string(s.kt.rfind("KX.", 0) == 0 ? "X" : "K") + (cls == 1 ? "1" : "3")]; Chart &k = KC[nc]; k = b; k.tag = s.tag = b.tag; k.cls = cls; auto pre = [&](Dag &d) { d.n.clear(); for (int t = 0; t < 3; t++) { int o = 5 * t; d.n.push_back({'c', 0, 0, c.pc[t], 0}); d.n.push_back({'c', 0, 0, c.hh[t], 0}); d.n.push_back({'v', t, 0, 0, 0}); d.n.push_back({'m', o + 1, o + 2, 0, 0}); d.n.push_back({'a', o, o + 3, 0, 0}); } }; pre(k.P); k.P.out = {4, 9, 14, 0, 0, 0, 0};
      pre(k.F); std::vector<int> mp; for (const Nd &x : b.F.n) { if (x.o == 'v' && x.a < 3) { mp.push_back(5 * x.a + 4); continue; } Nd y = x; if (y.o != 'c' && y.o != 'v') { y.a = mp[y.a]; if (y.o != 'n') y.b = mp[y.b]; } mp.push_back(k.F.n.size()); k.F.n.push_back(y); } k.F.out.clear(); for (int x : b.F.out) k.F.out.push_back(mp[x]); s.c = &k; s.q = &c; rerec(s); nc++; S2.push_back(s); } SS = S2; }
  int n = SS.size(); std::vector<Out> R(n); PER = O.per; MLF = O.mlf; ZR0 = O.zr; SPV = O.spv; Y1F = O.y1f; R5F = O.r5f; UEL = O.uel; LAF = O.laf; if (O.verb == 7) { LFC = stdout; LAF = 2; } if (O.verb == 8 || O.verb == 7) { O.mass = 0; R5C = stdout; for (int i = 0; i < n; i += std::max(1, n / 40)) { const Side &s = SS[i]; LeafS L; leaf_init(s, L); D l[3], h[3]; for (int k = 0; k < 3; k++) { D c = (s.lo[k] + s.hi[k]) / 2, w = (s.hi[k] - s.lo[k]) * 1e-7; l[k] = c - w; h[k] = c + w; } MLS = log2((l[0] + h[0]) / 2) / s.c->eU; MLR = log2((l[1] + h[1]) / 2); printf("%s: ", s.tag.c_str()); Res r; run_box(s, L, l, h, r); printf("\n"); } return 0; }
  if (O.verb == 5) return chk5(SS);
  if (O.verb == 6) return chk6(SS);
  if (O.verb == 7) return chk7(SS);
  EFB = O.efb; if (O.aff) { const bool a3_ = O.aff == 3; FILE *g = fopen(av[3], "w");
#pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < n; i++) { if (O.aff == 3) side5(SS[i], g); else side_aff(SS[i], g); }
    fclose(g); fprintf(stderr, "RELATION D used %ld, sharper segments %ld, cone rule %ld\n", NRD.load(), NSQ.load(), NSE.load()); fprintf(stderr, "plain boxes with mirror refused (tau may pass 1) %ld\n", NV1.load()); fprintf(stderr, "labels covered twice (rounding of the kernel) %ld, refused the second time %ld\n", (long)NXC, (long)NXF); fprintf(stderr, "boxes with relation K or N %ld (labels K %ld N %ld)\n", NXR.load(), NRK.load(), NRN.load()); fprintf(stderr, "KINDS normal pair %ld cross %ld face %ld crossF %ld | heavy pair %ld cross %ld face %ld crossF %ld\n", KN[0][0].load(), KN[0][1].load(), KN[0][2].load(), KN[0][3].load(), KN[1][0].load(), KN[1][1].load(), KN[1][2].load(), KN[1][3].load()); return 0; }
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < n; i++) if (O.tube == 7) { if (O.pp) side_part(SS[i], R[i]); else if (O.m8) side_run8(SS[i], R[i]); else side_run7(SS[i], R[i]); } else side_runP(SS[i], R[i]);
  FILE *g = fopen(av[3], "w"); long nc = 0, nb = 0, ne = 0, nm = 0, nall = 0; D us = 0;
  for (int i = 0; i < n; i++) { const Out &o = R[i]; const Side &s = SS[i]; fprintf(g, "%s\t%s\t%s\t%d\t%d\t%d\t%d\t%s\t%.3g %.3g %.3g\t%.3g %.3g %.3g\t%.0f\t%.2f\t%d%d%d%d%d.%d%d%d.%d%d", s.kt.c_str(), s.tag.c_str(), s.s > 0 ? "S" : "N", s.leaf, o.boxes, o.evals, o.maxd, o.why[0] ? o.why : "-", s.lo[0], s.lo[1], s.lo[2], s.hi[0], s.hi[1], s.hi[2], o.us, o.sc0, o.f0[0], o.f0[1], o.f0[2], o.f0[3], o.f0[4], o.f0[5], o.f0[6], o.f0[7], o.f0[8], o.f0[9]);
    if (O.verb == 4) for (auto &b : o.bx) fprintf(g, "\t%.17g %.17g %.17g %.17g %.17g %.17g", b[0], b[1], b[2], b[3], b[4], b[5]); fprintf(g, "\tM=%d", o.nM); if (O.tube == 7) fprintf(g, "\tT=%d,%.3f", o.nT, o.rho); if (o.boxes < 0) fprintf(g, "\tS=%.17g %.17g %.17g %.17g %.17g %.17g", o.fl[0], o.fl[1], o.fl[2], o.fh[0], o.fh[1], o.fh[2]); if (O.pp) { if (NDR != NDR) fprintf(g, "\tND=%d", NDR); fprintf(g, "\tK=%.2f\tP=%d\t%s", o.sc0, o.np, o.ptxt.c_str()); } else if (O.verb == 2) { fprintf(g, "\t"); ptree(g, o, 0); if (O.tube == 7) fprintf(g, "\t%s", o.td.c_str()); } fprintf(g, "\n"); if (o.boxes > 0) { nc++; nb += o.boxes; nm += o.nM; if (o.nM == o.boxes) nall++; } ne += o.evals; us += o.us; }
  if (O.verb == 3) { DBG = stdout; int m = 0; for (int i = 0; i < n && m < abs(O.nd); i++) if (R[i].boxes < 0 && (O.fw != 1 || !strcmp(R[i].why, "mass"))) { m++; const Side &s = SS[i]; printf("## %s %s %d %s\n", s.tag.c_str(), s.s > 0 ? "S" : "N", s.leaf, R[i].why); LeafS L; leaf_init(s, L); Res r; D l[3], h[3]; for (int t = 0; t < 3; t++) { l[t] = R[i].fl[t]; h[t] = R[i].fh[t]; if (O.nd < 0) { D c = (l[t] + h[t]) / 2, w = (h[t] - l[t]) * 1e-7; l[t] = c - w; h[t] = c + w; } } run_box(s, L, l, h, r); } DBG = nullptr; }
  printf("runs: mirror (mir=%d) boxes %ld covered %ld refused %ld | further choices (r4=%d) boxes %ld, big %ld, run %ld (covered %ld, refused %ld), undecided %ld\n", O.mir, (long)RNMB, (long)RNMOK, (long)RNMF, O.r4, (long)RN4B, (long)RN4G, (long)RN4R, (long)RN4OK, (long)RN4F, (long)RN4U);
  printf("size rule %ld; ", (long)NSZ); printf("box rules: unit d15 %ld, d35 %ld, d25 %ld, phase rule %ld\n", (long)NU[0], (long)NU[1], (long)NU[2], (long)NUK);
  printf("labels closed by the cover with shifted weights %ld, by rule W %ld; rule T %ld, rule E %ld, cubed %ld, rule L %ld, relation C %ld; leaves in parts %ld, parts %ld\n", NSH, NPH, NT1, NE2, NE3, NRL, NCC, NLP, NPA); fclose(g); printf("program with body 5 eliminated: %ld, light body 5 with exact weight: %ld\n", (long)NGVB, (long)NLVB); printf("sides %d closed %ld (by the mass alone %ld) boxes %ld, of them by the mass %ld (%.2f per closed side, without mass boxes %.2f) evaluations %ld  time per side %.1f ms, per evaluation %.1f us\n", n, nc, nall, nb, nm, nc ? (D)nb / nc : 0., nc ? (D)(nb - nm) / nc : 0., ne, us / 1000 / n, us / ne); return 0;
}
