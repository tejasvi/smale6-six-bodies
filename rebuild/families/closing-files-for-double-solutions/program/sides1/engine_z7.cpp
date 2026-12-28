#include <array>
#include <atomic>
#include <algorithm>
#include <vector>
#include <cstring>
#include <string>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#ifndef NDR
#define NDR 48   // : number of directions of the half plane tests (48 = p15z unchanged)
#endif
#include <memory>
#include <atomic>
// : patch_unit_v3.py (option per = 0, 1, 2, see there). COUNTING ONLY.
// engine.cpp : search for hD's kill node: boxes, axes, formula flags, root hints, segments.
// engine CHARTS SIDES OUT [key=value ..] (threads by OMP_NUM_THREADS)
#include "node_prog.h"
#include "prog2.h"
#include "prog3.h"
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
static bool ANYZ = false;
struct Opt { int lig = 0; D rsv = .012; int fb2 = 1, en4 = 1, fcut = 0; int rf = 1, hv = 1, mob = 160; int r4n = 0; int spl = 0; int e1 = 0; D te = .95; D lm = 90; int pfix = 24, mo6 = 400; D pacc = 1.25; int sw = 0, yown = 0, pp = 0, pdep = 9, pbud = 60000; int ef = 1, rho = 1, rpx = 1; int eh = 0; int flt = 0; int uni = 0, uk = 0; D ukm = .95, pq = .9; int gv = 0; int mir = 1, r4 = 1, nit = 12, per = 0; int tube = 3, m8 = 2, own8 = 1, fea = 500, imp = 400, bud = 400, dep = 16, rcp = 0, verb = 0, dirs = 48; D cap = 1.4, mar = 1e-6; int tree = 1; int prog = 1; int eps = 1; int nd = 12; int mass = 1; int fw = 0; int shift = 1; int ph1 = 1; int sc = 1; int geo = 1; int part = 1; int crit = 1; int mlf = 1; int cutl = 1; int tau1 = 1; int e2 = 1; int zr = 1; int spv = 1; int y1f = 1; int bal = 6; int r5f = 1; int uel = 1; int laf = 1; int rl = 0; int cc = 1;  D top = .85; int fcm = 1, fmm = 1; } O;
struct Nd { char o; int a, b; D x, y; };
struct Dag { std::vector<Nd> n; std::vector<int> out; };
struct Chart { std::string tag; bool hvc = false, z = false, rt = false; int fz[5] = {0, 0, 0, 0, 0}; const uk::Chart *ukp = nullptr; int ukr = 0, ukc = 1; bool z3 = false; bool half = false; int cls, eU, A0, nA, wo, kp, E0, nE, S0, S1, nS, D1, D2, D3; Dag P, F; };
struct Side { std::string kt, tag; int s, leaf; const Chart *c; D pc[3], h[3], cR[6], cI[6], rR[6], rI[6], V[12][3], lo[3], hi[3]; };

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
struct LeafS { D c[3], h[3], g[6]; cd z0[6], Y[6][6]; T3 co[6]; D M[6][6], R[6][6]; bool nw, mok; D rm; const T7 *t7 = nullptr; cd lin[6][3], cen[6]; };   // co: Taylor polynomials of degree 2 around c, normalized by h; R = M (1 - M)^-1
// ---------- slope matrix M = |1 - Y F'| over the leaf's own tube on ANY part [lo, hi] of the leaf (same formulas as before, there: the whole leaf only), R = M (1 - M)^-1; true when R exists and is >= 0
static bool slopes(const Side &S, const LeafS &L, const D *lo, const D *hi, D MM[6][6], D RR[6][6]) {
  const Dag &F = S.c->F; Box *old = BB; Box B; box_init(B, lo, hi, S.c->eU); size_t n = F.n.size(); static thread_local std::vector<std::array<G, 7>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0);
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
// the part of leaf_init that the kernel's tubes need (tube=7)
static void leaf_lite(const Side &S, LeafS &L) {
  for (int t = 0; t < 3; t++) { L.c[t] = (S.lo[t] + S.hi[t]) / 2; L.h[t] = (S.hi[t] - S.lo[t]) / 2; }
  for (int j = 0; j < 6; j++) { L.g[j] = hypot(S.rR[j], S.rI[j]); cd z(S.cR[j], S.cI[j]); for (int t = 0; t < 3; t++) { L.lin[j][t] = cd(S.V[j][t], S.V[6 + j][t]); z += L.lin[j][t] * (L.c[t] - S.pc[t]); } L.cen[j] = L.z0[j] = z; } L.nw = L.mok = false; L.rm = 1e300; }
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
// ---------- tube7.inc : THE KERNEL'S CERTIFIED TUBES (C14HD.TreeV2 / Ord3V3; error rules as in the pk2_v1.py, pk3_v1.py; its text maker emit_kd_v1.py), option tube=7
// Per leaf: the matrix Y of the record (file YFILE), six cubics Z (least squares on 6^3 Chebyshev points of the leaf box, centre pc of the record, rounded to 48 bits a coefficient with one shift per degree),
// slope table M = |1 - Y S| over the leaf's own tube. Per certified box: residual f = |Y F(Z)| in order 3 (real and imaginary parts apart), radii X = (1 - M)^-1 f. Enclosure on a small box: Z moved to its centre, radius X + sup of the cubic part.
// Every bound here is at least as large as the kernel's (products: sum of |coefficients| instead of like terms joined first; margins 1 percent), so a tree found here should pass there.
struct C3 { D x[20], y[20], e, f; };
static int OR7[216];
static int E37[20][3]; static D PI7[20][216], ND7[216][3]; static const D BIN7[4][4] = {{1, 0, 0, 0}, {1, 1, 0, 0}, {1, 2, 1, 0}, {1, 3, 3, 1}};
static void init7() {
  for (int a = 0; a < 4; a++) for (int b = 0; a + b < 4; b++) for (int c = 0; a + b + c < 4; c++) { int i = IX3[a][b][c]; E37[i][0] = a; E37[i][1] = b; E37[i][2] = c; }
  int n = 0; for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) for (int c = 0; c < 6; c++, n++) { ND7[n][0] = cos(M_PI * (a + .5) / 6); ND7[n][1] = cos(M_PI * (b + .5) / 6); ND7[n][2] = cos(M_PI * (c + .5) / 6); }
  for (int p = 0; p < 216; p++) OR7[p] = p; std::stable_sort(OR7, OR7 + 216, [](int a, int b) { D x = 0, y = 0; for (int t = 0; t < 3; t++) { x += ND7[a][t] * ND7[a][t]; y += ND7[b][t] * ND7[b][t]; } return x < y - 1e-12; });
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
struct T7 { bool ok = false, mok = false; char why[16]; cd Y[6][6]; D cx[6][20], cy[6][20]; int sh[4]; long long n[240]; D M[6][6], N[6][6], g[6], rho = 0; long long Mi[6][6]; D Yi[72]; };
static std::unordered_map<std::string, std::array<D, 72>> YM;
static bool sol6r(const D M[6][6], D N[6][6]) { D A[6][6], B[6][6]; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { A[i][k] = (i == k) - M[i][k]; B[i][k] = i == k; } if (!solve6(A, B, 6)) return false; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { N[i][k] = B[i][k]; if (!(N[i][k] >= -1e-12)) return false; } return true; }
static void leaf7(const Side &S, const LeafS &L, T7 &T) {
  T.ok = T.mok = false; T.why[0] = 0; auto no = [&](const char *w) { snprintf(T.why, sizeof T.why, "%s", w); }; if (O.yown) { if (!L.nw) { no("no Newton"); return; } const D u48 = 281474976710656.; for (int a = 0; a < 6; a++) for (int i = 0; i < 6; i++) { if (!(std::abs(L.Y[a][i]) < 2e9)) { no("big Y"); return; } D p = std::nearbyint(L.Y[a][i].real() * u48), q = std::nearbyint(L.Y[a][i].imag() * u48); T.Yi[6 * a + i] = p; T.Yi[36 + 6 * a + i] = q; T.Y[a][i] = cd(p / u48, q / u48); } }
  else { auto it = YM.find(S.kt + " " + std::to_string(S.leaf)); if (it == YM.end()) { no("no Y"); return; } for (int a = 0; a < 6; a++) for (int i = 0; i < 6; i++) T.Y[a][i] = cd(it->second[12 * a + 2 * i], it->second[12 * a + 2 * i + 1]); }
  for (int j = 0; j < 6; j++) T.g[j] = hypot(S.rR[j], S.rI[j]); for (int t = 0; t < 3; t++) if (!(L.h[t] > 0)) { no("flat"); return; }
  // cubics
  // Newton at 216 points, from the centre outwards: the leaf's linear start; where that fails or leaves the leaf's tube, the solved neighbours' solution moved along the linear part, damped to one tube radius a step 
  static thread_local cd V[6][216]; const Dag &F = S.c->F; bool dn[216] = {false}; for (int o7 = 0; o7 < 216; o7++) { const int p = OR7[o7]; cd e[9], f[6], J[6][6], l0[6]; D q[3]; for (int t = 0; t < 3; t++) { q[t] = L.c[t] + L.h[t] * ND7[p][t]; e[t] = q[t]; } for (int j = 0; j < 6; j++) { cd z(S.cR[j], S.cI[j]); for (int t = 0; t < 3; t++) z += L.lin[j][t] * (q[t] - S.pc[t]); l0[j] = z; }
    bool ok = false; int used = -1; for (int s = 0; s < 4 && !ok; s++) { if (s == 0 || s == 2) for (int j = 0; j < 6; j++) e[3 + j] = l0[j]; else { int b = -1; D bd = 1e300; for (int k = 0; k < 216; k++) if (dn[k] && k != used) { D d = 0; for (int t = 0; t < 3; t++) d += (ND7[k][t] - ND7[p][t]) * (ND7[k][t] - ND7[p][t]); if (d < bd) { bd = d; b = k; } } if (b < 0) continue; used = b; for (int j = 0; j < 6; j++) { cd z = V[j][b]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (L.h[t] * (ND7[p][t] - ND7[b][t])); e[3 + j] = z; } }
      D mp = 1e300; for (int k = 0; k < (s ? 30 : 14); k++) {      // converged: step below 1e-9 of the tube, or at the rounding level (no longer shrinking, below 1e-4 of the tube: M2 has a radius of 1e-8)
        ceval(F, e, f, J); cd B[6][6]; for (int i = 0; i < 6; i++) B[i][0] = f[i]; if (!solve6(J, B, 1)) break; D m = 0; for (int j = 0; j < 6; j++) m = std::max(m, std::abs(B[j][0]) / (1e-300 + T.g[j])); if (!std::isfinite(m)) break; const D sc = s && m > 1 ? 1 / m : 1; for (int j = 0; j < 6; j++) e[3 + j] -= sc * B[j][0]; if (m < 1e-9 || (k > 1 && m < 1e-4 && m > .25 * mp)) { ok = true; break; } mp = m; }
      if (ok) for (int j = 0; j < 6; j++) if (!(std::abs(e[3 + j] - l0[j]) <= 1.05 * T.g[j])) ok = false; }
    if (!ok) { no("newton"); return; } for (int j = 0; j < 6; j++) V[j][p] = e[3 + j]; dn[p] = true; }
  D mx[4] = {1e-30, 1e-30, 1e-30, 1e-30}, al[3], be[3]; for (int t = 0; t < 3; t++) { al[t] = -(L.c[t] - S.pc[t]) / L.h[t]; be[t] = 1 / L.h[t]; }
  // (engine z7): the kernel's fast check refuses shifts above 70 (raw coefficients above 2^37): on a tiny part the local polynomial gets a lower degree until all raw coefficients fit
  for (int md = 3; md >= 0; md--) { for (int d = 0; d < 4; d++) mx[d] = 1e-30;
    for (int j = 0; j < 6; j++) { D a[20] = {0}, b[20] = {0}; for (int i = 0; i < 20; i++) { if (DG[i] > md) continue; for (int p = 0; p < 216; p++) { a[i] += PI7[i][p] * V[j][p].real(); b[i] += PI7[i][p] * V[j][p].imag(); } } shf7(a, al, be, T.cx[j]); shf7(b, al, be, T.cy[j]); for (int i = 0; i < 20; i++) mx[DG[i]] = std::max(mx[DG[i]], std::max(fabs(T.cx[j][i]), fabs(T.cy[j][i]))); }
    bool big = false; for (int d = 0; d < 4; d++) if ((int)ceil(log2(mx[d]) + 80 + log2(1.01)) - 47 > 70) big = true; if (!big) break; }
  for (int d = 0; d < 4; d++) T.sh[d] = std::max(0, (int)ceil(log2(mx[d]) + 80 + log2(1.01)) - 47);
  for (int j = 0; j < 6; j++) for (int p = 0; p < 2; p++) for (int i = 0; i < 20; i++) { D *c = p ? T.cy[j] : T.cx[j], u = ldexp(1., T.sh[DG[i]] - 80); long long n = llround(c[i] / u); T.n[40 * j + 20 * p + i] = n; c[i] = n * u; }
  T.ok = true;
  // slope table over the leaf's own tube, the record's Y
  Box *old = BB; Box B; box_init(B, S.lo, S.hi, S.c->eU); size_t n = F.n.size(); static thread_local std::vector<std::array<G, 8>> w; static thread_local std::vector<uint8_t> occ; w.resize(n); occ.assign(n, 0);
  G Wc[6]; { D a7[3]; for (int t = 0; t < 3; t++) a7[t] = L.c[t] - S.pc[t]; for (int j = 0; j < 6; j++) { D X7[20], Y7[20]; shf7(T.cx[j], a7, L.h, X7); shf7(T.cy[j], a7, L.h, Y7); G g; memset(&g, 0, sizeof g); g.re = g.bad = false; for (int i = 0; i < 10; i++) { g.x[i] = X7[i]; g.y[i] = Y7[i]; } g.e = g.f = 2e-23; for (int i = 10; i < 20; i++) { g.e += fabs(X7[i]); g.f += fabs(Y7[i]); } Wc[j] = g; } }   // the cubics on the part: second point of the slopes
  for (size_t i = 0; i < n; i++) { const Nd &q = F.n[i]; auto &r = w[i]; for (int k = 1; k < 7; k++) r[k] = gcst(0);
    if (q.o == 'c') r[0] = r[7] = gcst(q.x, q.y); else if (q.o == 'v') { if (q.a < 3) r[0] = r[7] = gpar(q.a); else { int j = q.a - 3; r[7] = Wc[j]; G g = gcst(L.cen[j].real(), L.cen[j].imag()); g.re = false; for (int t = 0; t < 3; t++) { g.x[1 + t] = L.lin[j][t].real() * L.h[t]; g.y[1 + t] = L.lin[j][t].imag() * L.h[t]; } g.e = S.rR[j]; g.f = S.rI[j]; r[0] = g; r[1 + j] = gcst(1); occ[i] = 1 << j; } }
    else if (q.o == 'n') { occ[i] = occ[q.a]; for (int k = 0; k < 8; k++) r[k] = gneg(w[q.a][k]); }
    else if (q.o == 'a' || q.o == 's') { occ[i] = occ[q.a] | occ[q.b]; for (int k = 0; k < 8; k++) r[k] = q.o == 'a' ? gadd(w[q.a][k], w[q.b][k]) : gsub(w[q.a][k], w[q.b][k]); }
    else { occ[i] = occ[q.a] | occ[q.b]; r[0] = gmul(w[q.a][0], w[q.b][0]); r[7] = O.sw ? gmul(w[q.a][7], w[q.b][7]) : r[0]; for (int k = 1; k < 7; k++) if (occ[i] >> (k - 1) & 1) r[k] = gadd(gmul(w[q.a][k], w[q.b][0]), gmul(w[q.a][O.sw ? 7 : 0], w[q.b][k])); } }
  for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { G s = gcst(a == b ? 1 : 0); for (int i = 0; i < 6; i++) s = gsub(s, gmul(gcst(T.Y[a][i].real(), T.Y[a][i].imag()), w[F.out[i]][1 + b])); D m = hypot(mgR(s), mgI(s)) * 1.01; if (!(m < 1e6)) m = 1e6; T.Mi[a][b] = (long long)ceil(m * 1048576) + 2; T.M[a][b] = T.Mi[a][b] / 1048576.; }
  BB = old; D v[6], u[6]; for (int i = 0; i < 6; i++) v[i] = T.g[i]; for (int k = 0; k < 40; k++) { D m = 0; for (int a = 0; a < 6; a++) { u[a] = 0; for (int b = 0; b < 6; b++) u[a] += T.M[a][b] * v[b]; m = std::max(m, u[a] / v[a]); } T.rho = m; for (int a = 0; a < 6; a++) v[a] = std::max(u[a], 1e-3 * m * v[a]); D z = 0; for (int a = 0; a < 6; a++) z = std::max(z, v[a] / T.g[a]); for (int a = 0; a < 6; a++) v[a] /= z; }
  if (T.rho > .985 || !sol6r(T.M, T.N)) { no("slopes"); return; } T.mok = true;
}
// cubics moved to a box; false: they leave the leaf's own tube there (tu3)
static bool move7(const Side &S, const T7 &T, const D *c, const D *h, D X[6][20], D Yy[6][20]) {
  D al[3]; for (int t = 0; t < 3; t++) al[t] = c[t] - S.pc[t]; for (int j = 0; j < 6; j++) { shf7(T.cx[j], al, h, X[j]); shf7(T.cy[j], al, h, Yy[j]); D a = 0, b = 0; for (int i = 0; i < 20; i++) { D lx = 0, ly = 0; if (i == 0) { lx = S.cR[j]; ly = S.cI[j]; for (int t = 0; t < 3; t++) { lx += S.V[j][t] * al[t]; ly += S.V[6 + j][t] * al[t]; } } else if (i < 4) { lx = S.V[j][i - 1] * h[i - 1]; ly = S.V[6 + j][i - 1] * h[i - 1]; } a += fabs(X[j][i] - lx); b += fabs(Yy[j][i] - ly); } if (a > .999 * S.rR[j] || b > .999 * S.rI[j]) return false; } return true; }
// certified radii on a box
static bool radii7(const Side &S, const T7 &T, const D *lo, const D *hi, D *R) {
  if (!T.mok) return false; D c[3], h[3], X[6][20], Yy[6][20]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; } if (!move7(S, T, c, h, X, Yy)) return false;
  C3 env[9]; for (int t = 0; t < 3; t++) { env[t] = c3c(c[t], 0); env[t].x[1 + t] = h[t]; } for (int j = 0; j < 6; j++) { memcpy(env[3 + j].x, X[j], sizeof X[j]); memcpy(env[3 + j].y, Yy[j], sizeof Yy[j]); env[3 + j].e = env[3 + j].f = 0; }
  static thread_local std::vector<C3> v; c3eval(S.c->F, env, v); D f[6]; const auto &out = S.c->F.out;
  for (int a = 0; a < 6; a++) { D re = 0, im = 0; for (int k = 0; k < 20; k++) { D p = 0, q = 0; for (int i = 0; i < 6; i++) { const C3 &r = v[out[i]]; D A = T.Y[a][i].real(), B = T.Y[a][i].imag(); p += A * r.x[k] - B * r.y[k]; q += B * r.x[k] + A * r.y[k]; } re += fabs(p); im += fabs(q); } for (int i = 0; i < 6; i++) { const C3 &r = v[out[i]]; D A = fabs(T.Y[a][i].real()), B = fabs(T.Y[a][i].imag()); re += A * r.e + B * r.f; im += B * r.e + A * r.f; } f[a] = hypot(re, im) * 1.01 + 1e-21; }
  for (int a = 0; a < 6; a++) { R[a] = 0; for (int b = 0; b < 6; b++) R[a] += T.N[a][b] * f[b]; R[a] = (ceil(R[a] * 1.002 * 4503599627370496.) + 1) / 4503599627370496.; if (!std::isfinite(R[a]) || R[a] > .06) return false; } return true;
}
static thread_local const D *XF7 = nullptr;           // radii certified on a larger box (a tub above); null: certified on the box itself
static thread_local const T7 *TL7 = nullptr;          // tube data of the leaf in work
static thread_local int O8B = 0;                        // budget of one try below a certified tube (0: O.bud)
static thread_local bool T6P = false;                   // own polynomials for every box in the middle of a tube=7 run
static thread_local bool OWN7 = false;                  // this try uses the leaf's own tube (state 0 of TreeV2: no certificate, no price)
static bool env7(const Side &S, const T7 &T, const D *lo, const D *hi, G *env, D *rq) {
  D R[6]; if (XF7) memcpy(R, XF7, sizeof R); else if (!radii7(S, T, lo, hi, R)) return false; D c[3], h[3], X[6][20], Yy[6][20]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; } D al[3]; for (int t = 0; t < 3; t++) al[t] = c[t] - S.pc[t]; *rq = 0;
  for (int j = 0; j < 6; j++) { shf7(T.cx[j], al, h, X[j]); shf7(T.cy[j], al, h, Yy[j]); G g; memset(&g, 0, sizeof g); g.re = g.bad = false; for (int i = 0; i < 10; i++) { g.x[i] = X[j][i]; g.y[i] = Yy[j][i]; } g.e = g.f = R[j] + 2e-23; for (int i = 10; i < 20; i++) { g.e += fabs(X[j][i]); g.f += fabs(Yy[j][i]); } env[3 + j] = g; *rq = std::max(*rq, R[j] / T.g[j]); } return true;
}
struct TubeI { D rq; int own; D ref = 0; };      // ref > 0: no slope table on this box (largest weighted row sum of M)
static void tube(const Side &S, const LeafS &L, const D *lo, const D *hi, G *env, TubeI &I) {
  D c[3], h[3]; for (int t = 0; t < 3; t++) { c[t] = (lo[t] + hi[t]) / 2; h[t] = (hi[t] - lo[t]) / 2; env[t] = gcst(c[t]); env[t].x[1 + t] = h[t]; }
  I.rq = 1; I.own = 1;
  for (int j = 0; j < 6; j++) { cd z = L.cen[j]; for (int t = 0; t < 3; t++) z += L.lin[j][t] * (c[t] - L.c[t]); G g = gcst(z.real(), z.imag()); g.re = false; for (int t = 0; t < 3; t++) { g.x[1 + t] = L.lin[j][t].real() * h[t]; g.y[1 + t] = L.lin[j][t].imag() * h[t]; } g.e = S.rR[j]; g.f = S.rI[j]; env[3 + j] = g; }
  if (O.tube == 7 && !T6P) { D q = 0; if (OWN7) { I.rq = 1; I.own = 1; return; } if (L.t7 && env7(S, *L.t7, lo, hi, env, &q)) { I.rq = q; I.own = 0; } else I.ref = 1; return; }
  if (O.tube == 0 || !L.nw || (!L.mok && !O.part)) return;
  D Ml[6][6], Rl[6][6]; const D (*RX)[6] = L.R; if (O.part && (!L.mok || (O.part == 2 && L.rm > .5))) { if (slopes(S, L, lo, hi, Ml, Rl)) RX = Rl; else if (!L.mok) { D m = rmax(L, Ml); I.ref = m < 1e30 ? std::max(m, 1.) : 1e30; return; } }      // the slope table of this part of the leaf
  T3 e3[9]; for (int t = 0; t < 3; t++) { e3[t] = tcst(c[t], 0); e3[t].x[1 + t] = h[t]; }
  D sh[3], sc[3]; for (int t = 0; t < 3; t++) { sh[t] = L.h[t] > 0 ? (c[t] - L.c[t]) / L.h[t] : 0; sc[t] = L.h[t] > 0 ? h[t] / L.h[t] : 0; }
  for (int j = 0; j < 6; j++) { const T3 &q = L.co[j]; T3 r = tcst(0, 0);                        // polynomial of the leaf at xi = sh + sc eta
    for (int im = 0; im < 2; im++) { const D *a = im ? q.y : q.x; D *b = im ? r.y : r.x; b[0] = a[0]; for (int t = 0; t < 3; t++) { b[0] += a[1 + t] * sh[t]; b[1 + t] += a[1 + t] * sc[t]; }
      int k = 4; for (int s = 0; s < 3; s++) for (int t = s; t < 3; t++, k++) { b[0] += a[k] * sh[s] * sh[t]; b[1 + s] += a[k] * sc[s] * sh[t]; b[1 + t] += a[k] * sh[s] * sc[t]; b[k] += a[k] * sc[s] * sc[t]; } }
    e3[3 + j] = r; }
  static thread_local std::vector<T3> v; teval(S.c->F, e3, v); D f[6], hr[6]; cd P[6][10];
  if (O.tube >= 5) {                                                                          // exact start: Newton steps on the polynomials of degree 2 (constant Y), then one more evaluation is the certificate
    for (int it = 0; it < O.nit; it++) { D big = 0; for (int a = 0; a < 6; a++) { cd s[10]; for (int k = 0; k < 10; k++) s[k] = 0; for (int i = 0; i < 6; i++) { const T3 &r = v[S.c->F.out[i]]; cd y = L.Y[a][i]; for (int k = 0; k < 10; k++) s[k] += y * cd(r.x[k], r.y[k]); } for (int k = 0; k < 10; k++) { e3[3 + a].x[k] -= s[k].real(); e3[3 + a].y[k] -= s[k].imag(); big = std::max(big, std::abs(s[k]) / L.g[a]); } }
      teval(S.c->F, e3, v); if (big < 1e-7) break; } }
  for (int a = 0; a < 6; a++) { cd s[20]; D rem = 0; for (int k = 0; k < 20; k++) s[k] = 0; for (int i = 0; i < 6; i++) { const T3 &r = v[S.c->F.out[i]]; cd y = L.Y[a][i]; for (int k = 0; k < 20; k++) s[k] += y * cd(r.x[k], r.y[k]); rem += std::abs(y) * r.e; }
    D low = 0, hig = 0; for (int k = 0; k < 10; k++) { low += std::abs(s[k]); P[a][k] = cd(e3[3 + a].x[k], e3[3 + a].y[k]) - s[k]; } for (int k = 10; k < 20; k++) hig += std::abs(s[k]);
    if (O.tube == 4 || O.tube == 6 || T6P) {                                                                       // cubic part replaced by its best lower part: x^3 -> 3/4 x, x^2 y -> 1/2 y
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
static Inp mkInp(const Chart &c, const G *env, int s, std::vector<G> &v) {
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
struct Poly { int n; int j[5]; const W *c[5]; };
static bool cover(const Poly *PS, int np, const Lg &L, std::vector<Seg> &out, D *score) {      // patch: the bounds of U0AN.CovV1, the smaller terms take at most O.top of the leading one
  static thread_local D lo[6][5][NDR]; const D INF = 1e300; out.clear();
  for (int k = 0; k < np; k++) for (int i = 0; i < PS[k].n; i++) { const G &g = PS[k].c[i]->a; if (g.bad) { for (int d = 0; d < NDR; d++) lo[k][i][d] = -INF; continue; } D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f; const D rs_ = O.rsv * hypot(g.x[0], g.y[0]); for (int d = 0; d < NDR; d++) lo[k][i][d] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) - rs_; }
  struct Cn { int k, i, d, nL, nR; D aL[6], pL[6], aR[6], pR[6], eL[6], eR[6], rL[6], rR[6]; }; static thread_local std::vector<Cn> C; C.clear();
  for (int k = 0; k < np; k++) for (int i = 0; i < PS[k].n; i++) for (int d = 0; d < NDR; d++) { D X = lo[k][i][d]; if (!(X > 0)) continue; Cn c; c.k = k; c.i = i; c.d = d; c.nL = c.nR = 0; bool ok = true; D lX = log2(X);
        for (int m = 0; m < PS[k].n && ok; m++) { if (m == i) continue; D x = lo[k][m][d]; if (x >= 0) continue; if (x <= -INF) { ok = false; break; } int P = PS[k].c[m]->p - PS[k].c[i]->p, Q = PS[k].c[m]->q - PS[k].c[i]->q, J = PS[k].j[m] - PS[k].j[i]; D E0 = log2(-x) - lX, E = 0;
          if (P) { if (P < 0 && L.zs) { ok = false; break; } E += P * (P > 0 ? L.s1 : L.s0); } if (Q) { if (Q < 0 && L.zr) { ok = false; break; } E += Q * (Q > 0 ? L.r1 : L.r0); }
          if (J > 0) { c.aR[c.nR] = E + E0; c.eR[c.nR] = E; c.rR[c.nR] = -x / X; c.pR[c.nR++] = J; } else { c.aL[c.nL] = E + E0; c.eL[c.nL] = E; c.rL[c.nL] = -x / X; c.pL[c.nL++] = -J; } }
        if (ok) C.push_back(c); }
  D w0 = -INF; const D TOP = O.top; static thread_local std::vector<std::pair<D, int>> U;
  for (int st = 0; st < 60; st++) { U.clear(); D least = w0 > -INF ? w0 + 16. / 4096 : -INF;
    for (size_t q = 0; q < C.size(); q++) { const Cn &c = C[q]; if (c.nL && w0 <= -INF) continue; D l = 0; for (int m = 0; m < c.nL; m++) l += c.rL[m] * e2u(c.eL[m] - c.pL[m] * w0); D Y = TOP - l; if (!(Y > 0)) continue;
      if (!c.nR) { out.push_back({c.k, c.i, c.d, 0}); if (score) *score = 0; return true; }
      D lY = log2(Y), ub = INF; for (int m = 0; m < c.nR; m++) ub = std::min(ub, (lY - c.aR[m]) / c.pR[m]); if (ub > least) U.push_back({-ub, (int)q}); }
    std::sort(U.begin(), U.end()); D best = least; int bi = -1;
    for (auto &z : U) { if (-z.first <= best) break; const Cn &c = C[z.second]; D l = 0; for (int m = 0; m < c.nL; m++) l += c.rL[m] * e2u(c.eL[m] - c.pL[m] * w0); D Y = TOP - l;
      auto ok = [&](long n) { D x = n / 4096., s = 0; for (int m = 0; m < c.nR; m++) s += c.rR[m] * e2u(c.eR[m] + c.pR[m] * x); return s < Y; };
      if (std::abs(z.first) > 1e5) continue; long hi = (long)floor(-z.first * 4096) + 1, a = hi - 1; long sp = 64; while (!ok(a)) { hi = a; a -= sp; sp *= 2; if (sp > 1e7) break; } if (!ok(a)) continue; while (hi - a > 1) { long m = (a + hi) / 2; if (ok(m)) a = m; else hi = m; }
      if (a / 4096. > best) { best = a / 4096.; bi = z.second; } }
    if (bi < 0) break; w0 = best; out.push_back({C[bi].k, C[bi].i, C[bi].d, w0}); }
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
// exponent sw of a certificate in the floating arithmetic: w = 2^sw x with the smallest spread of the sizes of the coefficients c_j 2^(j sw) of every polynomial in use; the kernel holds 2^-80 .. 2^60 of each polynomial
static std::atomic<long> NFLP{0}, NFLQ{0}, NFLS{0}; static std::atomic<int> MXSPR{0};
static bool swOf(const Poly *PS, int np, const std::vector<Seg> &sg, int &sw) { D z[5][5]; int n[5], J[5][5], u = 0; const D LM = O.lm;
  for (int k = 0; k < np; k++) { bool in = false; for (auto &s : sg) if (s.k == k) in = true; if (!in) continue; int m = 0; for (int i = 0; i < PS[k].n; i++) { D a = gsz(PS[k].c[i]->a); if (!(a > 0)) continue; z[u][m] = log2(a); J[u][m++] = PS[k].j[i]; } if (m) n[u++] = m; }
  auto spr = [&](int s) { D q = 0; for (int k = 0; k < u; k++) { D a = 1e300, b = -1e300; for (int m = 0; m < n[k]; m++) { D v = z[k][m] + J[k][m] * (D)s; a = std::min(a, v); b = std::max(b, v); } q = std::max(q, b - a); } return q; };
  int a = -3000, b = 3000; while (b - a > 2) { int m = a + (b - a) / 2; if (spr(m) <= spr(m + 1)) b = m + 1; else a = m; } sw = a; for (int s = a; s <= b; s++) if (spr(s) < spr(sw)) sw = s; D q = spr(sw); int qi = (int)std::min(q, 1e6); int o = MXSPR; while (qi > o && !MXSPR.compare_exchange_weak(o, qi)) {} if (q > LM) { NFLS++; return false; } return true; }
static bool cover4(const Poly *PS, const Lg &L, std::vector<Seg> &out) { return cover(PS, 4, L, out, nullptr); }
// smallest W0 (log2) such that [W0, oo) is covered; -INF: everything
static bool swT(const W *const *c, const int *j, const int *k, int n, const std::vector<Seg> &sq, int &sw) { D z[18]; int J[18], K_[18], u = 0; const D LM = O.lm;
  for (int i = 0; i < n; i++) { bool in = k[i] < 0; for (auto &s : sq) if (s.k == k[i]) in = true; if (!in) continue; D a = gsz(c[i]->a); if (!(a > 0)) continue; z[u] = log2(a); J[u] = j[i]; K_[u++] = k[i]; }
  auto spr = [&](int s) { D q = 0; for (int p = -2; p < 3; p++) { D a = 1e300, b = -1e300; for (int m = 0; m < u; m++) if (K_[m] == p) { D v = z[m] + J[m] * (D)s; a = std::min(a, v); b = std::max(b, v); } if (b >= a) q = std::max(q, b - a); } return q; };
  int a = -3000, b = 3000; while (b - a > 2) { int m = a + (b - a) / 2; if (spr(m) <= spr(m + 1)) b = m + 1; else a = m; } sw = a; for (int s = a; s <= b; s++) if (spr(s) < spr(sw)) sw = s; return spr(sw) <= LM; }
static D coverR(const Poly *PS, int np, const Lg &L, std::vector<Seg> &out) {
  const D INF = 1e300, TOP = std::min(1 - 1e-5, O.top); out.clear(); D w1 = INF; bool any = false;
  struct Cn { int k, i, d, nL, nR; D aL[6], pL[6], aR[6], pR[6]; }; static thread_local std::vector<Cn> C; C.clear();
  for (int k = 0; k < np; k++) { D lo[4]; for (int d = 0; d < NDR; d++) { for (int i = 0; i < PS[k].n; i++) { const G &g = PS[k].c[i]->a; if (g.bad) { lo[i] = -INF; continue; } D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f; lo[i] = DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) - O.rsv * hypot(g.x[0], g.y[0]); }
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
static inline Mg mlo(const W &a) { D b = 0; if (!a.a.bad) { const G &g = a.a; D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f; for (int d = 0; d < NDR; d++) b = std::max(b, (DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di)) / 1.0015); } return {b > 0 ? log2(b) : -1e300, (D)a.p, (D)a.q}; }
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
static int negdirI(const W &a) { if (a.a.bad) return -1; const G &g = a.a; D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f, b = 0; int k = -1; for (int d = 0; d < NDR; d++) if (!DR[d] || DA[d] == 0) { D v = DA[d] * (-g.x[0] - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); if (v > b) { b = v; k = d; } } return k; }
static bool negdir(const W &a) { if (a.a.bad) return false; const G &g = a.a; D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f; for (int d = 0; d < NDR; d++) if (!DR[d] || DA[d] == 0) if (DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) > 0) return true; return false; }
// ---------- one box
// rule W , label 1 only: om, at3 = +-(1 + r)^3 and t (1 + r) are real, so A = 0 with w > 0 makes om^3 be^3 / wl = w^3 (at3 + t (1 + r) w) real: closed when be^3 conj(wl) misses the real axis (for al > 0: misses the positive half axis)
static long NPH = 0;
static W wcj(W a) { for (int i = 0; i < 10; i++) a.a.y[i] = -a.a.y[i]; return a; }
static bool rulW(const Lt2 &L, const W &r, const W &al) {
  W o = K(1) + r, orz = o * o, at3 = orz * al, V = L.t * L.yc - at3 * L.y1, be = L.ie2 * V, oz3 = (orz * orz) * orz, wl = (((K(27) * (L.mu * L.lw2)) * (L.la * (L.w2 * L.w2))) * oz3) * L.T3, z = ((be * be) * be) * inv(wl); if (z.a.bad) return false;
  const G &g = z.a; D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f; if (fabs(g.y[0]) > di * 1.03) { RWD = g.y[0] > 0 ? NDR / 4 : 3 * NDR / 4; return true; } if (al.a.x[0] < 0) return false;
  D bv = .02 * hypot(g.x[0], g.y[0]); RWD = -1; for (int d = 0; d < NDR; d++) if (!DR[d]) { D v = DA[d] * (-g.x[0] - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di); if (v > bv) { bv = v; RWD = d; } } return RWD >= 0; }
// rule T , label 1, for boxes near tau = 1 where om = 1 - r^2 is small. A = - om^3 be^3 + wl w^3 (at3 + t o w). [W0, oo) by segments of A, B, R (coverR);
// w <= x0 om: be^3 leads in A / om^3 (at3 x^3 + om t o x^4, x = w / om); x0 om <= w <= W0: r1* = r1 + om rho0 kap leads in R / w = r1* + r2 w + r4 w^3, r0 = om^2 rho0, kap = om / w in (0, 1 / x0]
static long NT1 = 0;
static inline D dlo(const W &a, int d) { const G &g = a.a; if (g.bad) return -1e300; D dr = nl(g.x) + nq(g.x) + g.e, di = nl(g.y) + nq(g.y) + g.f; return DA[d] * ((DR[d] ? g.x[0] : -g.x[0]) - dr) + DBb[d] * ((DI[d] ? g.y[0] : -g.y[0]) - di) - O.rsv * hypot(g.x[0], g.y[0]); }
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
// rule E : E eliminated. With P = S3^2 V, be = P E, ob = om P E: A = 0 gives ob^3 = wl w^3 (at3 + to w), so |ob| <= rho w, rho^3 = |wl| (|at3| + to W0), and
// (om P)^2 B / w^3 = C0 + C1 w + C2 w^2 - 3 at3 mlw S T ob^2 / w + om P ob mlw om (V mu q1T - 3 T h) - 3 mlw to S T ob^2,
// C0 = -(wl at3 ycU + (om P)^2 mlw om V mu lTh), C1 = -wl (at3 Yh + to ycU), C2 = -wl to Yh (X3 = q1T E - lTh, g = V mu X3 - 3 T E h, h = (at3 - t) mF0 + tF0): no E in C0, C1, C2; the rest by sizes. On (0, W0]; [W0, oo) by segments.
struct E2In { W t, mu, mlw, wl0, T, S32, q1T, lTh, mF0, tF0; W l, e1, l1, W1, r123, lam, Thr; bool cub = false; };
static long NE2 = 0;
static inline W wup(const W &m) { W r = m; D h = mup(m).l; if (h > 1000 || m.a.bad) { r.a = gbad(); return r; } r.a = gcst(0); r.a.e = r.a.f = h < -1000 ? 0 : exp2(h) * 1.0000001; r.a.re = false; return r; }
static bool rulE(const E2In &I, const Lt2 &L, const W &r, const W &z, const W &al, D W0, const Lg &Lq) {
  if (W0 < -1e299) return true; W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, at3 = orz * al, to = L.t * o, S = L.s0 + rz * L.s1, Yh = L.t0 + r * L.t1, V = L.t * L.yc - at3 * L.y1, wl = I.wl0 * ((orz * orz) * orz), omP = om * (I.S32 * V);
  W C0 = -(((wl * at3) * L.ycU) + (((omP * omP) * (I.mlw * om)) * (V * I.mu)) * I.lTh), C1 = -(wl * (at3 * Yh + to * L.ycU)), C2 = -(wl * (to * Yh)), h = (at3 - I.t) * I.mF0 + I.tF0;
  if (C0.a.bad || C1.a.bad || C2.a.bad || h.a.bad) return false; bool inf = !(W0 < 1e299); D A = log2(exp2(mup(at3).l) + exp2(mup(to).l) * (inf ? 1 : exp2(std::min(900., W0))));      // |at3 + to w| <= 2^A (w <= W0); inf: <= 2^A max(1, w)
  Mg wlu = mup(wl), rho = {(wlu.l + A) / 3, wlu.p / 3., wlu.q / 3.}; Mg s4 = mup((((K(3) * at3) * I.mlw) * S) * I.T) * rho * rho, s5 = mup((omP * (I.mlw * om)) * ((V * I.mu) * I.q1T - (K(3) * I.T) * h)) * rho, s6 = mup((((K(3) * to) * I.mlw) * S) * I.T) * rho * rho;
  auto wsd = [&](const Mg &m, const W &c) { D P = m.p - c.p, Q = m.q - c.q, e = m.l; if (fabs(P) > 1e-9) { if (P < 0 && Lq.zs) return 1e300; e += P * (P > 0 ? Lq.s1 : Lq.s0); } if (fabs(Q) > 1e-9) { if (Q < 0 && Lq.zr) return 1e300; e += Q * (Q > 0 ? Lq.r1 : Lq.r0); } return e; };
  const W *c[3] = {&C0, &C1, &C2}; struct Cq { D l0[3], r1, r2, f4; int i; }; D w0 = -1e300; D lim = inf ? 1e300 : W0;
  // one segment (w0, w1]: leading term i in direction d: lo_i w^i > sum of the others at the worst end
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
struct E1In { W S3, T; bool ok = false; }; static std::atomic<long> NEc{0};
// patch_ruleE_cert_v1: rule E with its certificate, the checks of PAR.HD.RulE1U1
static thread_local int ERC[4];
static bool rulEc(const E1In &I, const Lt2 &L, const Cf &C, const W &r, const W &z, const W &al, D W0, const Lg &Lq, const std::vector<Seg> &sq) {
  if (!I.ok || !(W0 < 1e299) || W0 < -1e299) return false;
  W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, S = L.s0 + rz * L.s1, Yh = L.t0 + r * L.t1, at3 = orz * al, to = L.t * o, V = L.t * L.yc - at3 * L.y1, oz3 = (orz * orz) * orz, mlw = L.mu * L.lw2;
  W wl0 = ((K(27) * mlw) * (L.la * (L.w2 * L.w2))) * oz3, q = om * ((I.S3 * I.S3) * V), wA = wl0 * at3, wB = wl0 * to, c1 = (q * q) * C.b3 - C.a3 * L.ycU, n2 = -(C.a4 * L.ycU + C.a3 * Yh), n3 = -(C.a4 * Yh), k2 = -((((K(3) * at3) * mlw) * S) * L.T3);
  for (auto p : {&wA, &wB, &c1, &n2, &n3, &k2}) if (p->a.bad) return false;
  D a = msup({0, (D)wA.p, (D)wA.q}, Lq), b = msup({0, (D)wB.p, (D)wB.q}, Lq); if (a > 1e299 || b > 1e299) return false; b += W0; const D na = exp2(mup(wA).l), nb = exp2(mup(wB).l), la = log2(na) + a, lb = log2(nb) + b, r0 = (std::max(la, lb) + log2(1 + exp2(-fabs(la - lb)))) / 3; if (!(fabs(r0) < 1e5)) return false;
  int eR = (int)floor(r0 * 4096); auto rok = [&](int e) { return na * e2u(a - 3 * (e / 4096.)) + nb * e2u(b - 3 * (e / 4096.)) <= .998; }; int k_ = 0; while (!rok(eR) && k_ < 400) { eR += 1; k_++; } if (k_ >= 400) return false; const D rho = eR / 4096.;
  const D kb = exp2(mup(k2).l) * e2u(2 * rho), ke = wsp(k2.p - c1.p, k2.q - c1.q, Lq); if (ke > 1e299) return false; const D TOP = O.te, kw = kb * e2u(std::min(900., ke + W0)); int bd = -1; D bu = TOP;
  for (int d = 0; d < NDR; d++) { D X = dlo(c1, d); if (!(X > 0)) continue; D u = (DA[d] + DBb[d]) * kw / X; if (!(u < bu)) continue; const W *n[2] = {&n2, &n3}; bool ok = true;
    for (int k = 0; k < 2 && ok; k++) { D v = -dlo(*n[k], d); if (!(v > 0)) continue; D e = wsp(n[k]->p - c1.p, n[k]->q - c1.q, Lq); if (e > 1e299) { ok = false; break; } u += v / X * e2u(std::min(900., e + (k + 1) * W0)); }
    if (ok && u < bu) { bu = u; bd = d; } }
  if (bd < 0) return false; ERC[0] = 0; ERC[1] = (int)llround(W0 * 4096) + 1073741824; ERC[2] = eR + 1073741824; ERC[3] = bd;
  if (FLT) { const W *cc[16] = {&wA, &wB, &c1, &n2, &n3, &C.a0, &C.a3, &C.a4, &C.b0, &C.b1, &C.b2, &C.b3, &C.r0, &C.r1, &C.r2, &C.r4}; static const int jj[16] = {0, 1, 0, 1, 2, 0, 3, 4, 0, 1, 2, 3, 0, 1, 2, 4}, kk[16] = {-1, -1, -2, -2, -2, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2}; if (!swT(cc, jj, kk, 16, sq, ERC[0])) return false; }
  return true; }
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
// rule L : boxes where la = 1/m1 runs through 0, all numbers with T0, P0 (no la in them). w = v / m, m = |la|^(1/2) in (0, m1]: sizes
// A: |a0|, |at3 wl0| m v^3, |to wl0| v^4; B m: |b0| m, |b1| v, |b2~| m v^2, |b3~| v^3; R: |r0|, |r1~| m v, |r2~| v^2, |r4~| v^4 (~ : la taken out); one term larger than the others on each segment of v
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
struct RunH { Fl F; bool hasF = false; int er[6][4] = {{0}}; int dn = 0; int flt = 0, sw[6] = {0, 0, 0, 0, 0, 0}; int kind = 0; bool sr = false; std::vector<Seg> sg[6]; int lk[6], lsp[6], lsq[6], ldr[6], fc[16]; D hint[4]; };   // kind 1 mirror ran, 2 big, 3 run
struct Res { int fch = 0; int er[6][4] = {{0}}; int rd = 0, d2 = -1, hn = 0; D kr = 0, ki = 0, n0 = 0, n1 = 0; D en[16] = {0}; int flt = 0, sw[6] = {0, 0, 0, 0, 0, 0}; int unit = 0, uk = 0, om[6] = {0, 0, 0, 0, 0, 0}, reg = 0; int dm = -1; D ref = 0; D sm[3] = {0, 0, 0}; int nE; bool ok; D score; int nopen; char why[24]; Fl F; int nseg; D rq; int own; std::vector<Seg> sg[6]; D hint[6]; int lk[6], lsp[6], lsq[6], ldr[6], fc[16]; RunH xr[3]; };
static std::atomic<long> RNMB{0}, RNMOK{0}, RNMF{0}, RN4B{0}, RN4G{0}, RN4R{0}, RN4OK{0}, RN4F{0}, RN4U{0};   // patch_runs_v2
#include "energy_env.h"
static std::atomic<long> NEH;
// ---------- patch_box: the rule of a box is chosen here
static thread_local int MONLY = 0;                      // 1: only the mass rule of this unit
static thread_local bool MO = false;                    // mass and phase rules only (side9)
static std::atomic<long> NU[3], NUK, NGV;
static std::atomic<long> NR4N{0};
static void run_in(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R);
static thread_local int FMODE = 2;
// : SPLIT RUNS. In Lean the own run and the runs of the further sign choices (U0AN.OthS.run s m M) have their own flags; the engine asked for one network for all of them.
static std::atomic<long> NSPL{0}; static thread_local int FONLY = 0; static thread_local bool OWNV = false; static thread_local Res OWNR; static thread_local int OWNN = 0;      // FONLY: bits of the choices still open (1, 2; 4 = mirror)
// ---------- : the polynomial D: m5 / m1 eliminated from relations A and B (a3, a4, b2, b3 carry the factor mu): D(x) = (b0 + b1 x) x (a3' + a4' x) - a0 (b2' + b3' x); nothing in it is singular at mu = 0
// D~(x) = ob^2 N - E22 x Q P, H(x) = w9 Q^2 + mu (ob S be x N - r4' x^3 Q) with P = a3' + a4' x, N = b2' + b3' x, Q = ycU + Yh x; mu x^2 D~ = ob^2 B - E22 Q A, x H = ob S be B - Q R
struct Cd9 { W d0, d1, d2, d3, h0, h1, h2, h3, h4; }; static std::atomic<long> NLIG{0};
static Cd9 relD(const Lt2 &L, const Cf &C, const W &r, const W &z, const W &al) {
  W o = K(1) + r, rz = r * z, orz = o * (K(1) + rz), om = K(1) - r * rz, S = L.s0 + rz * L.s1, Yh = L.t0 + r * L.t1, at3 = orz * al, V = L.t * L.yc - at3 * L.y1, be = L.ie2 * V, ob = om * be;
  W g = (V * L.mu) * L.X3 - K(3) * ((at3 - L.t) * L.mF + L.tF), oz3 = (orz * orz) * orz, wl = (((K(27) * L.lw2) * (L.la * (L.w2 * L.w2))) * oz3) * L.T3, w4o = (L.lw2 * L.w2) * oz3, w9 = (K(9) * (w4o * be)) * (L.T2 * L.E22);
  W a3 = at3 * wl, a4 = (L.t * o) * wl, b2 = -(((K(3) * (at3 * L.lw2)) * S) * L.TE), b3 = L.lw2 * (om * g - (K(3) * ((L.t * o) * S)) * L.TE), r4 = (((K(9) * L.lw2) * w4o) * L.T2) * g, ob2 = ob * ob, os = (ob * S) * be;
  return Cd9{w9 * (ob2 * b2), w9 * (ob2 * b3 - L.E22 * (L.ycU * a3)), -(w9 * (L.E22 * (Yh * a3 + L.ycU * a4))), -(w9 * (L.E22 * (Yh * a4))), w9 * (L.ycU * L.ycU), (w9 + w9) * (L.ycU * Yh) + L.mu * (os * b2), w9 * (Yh * Yh) + L.mu * (os * b3), -(L.mu * (r4 * L.ycU)), -(L.mu * (r4 * Yh))};
}
static void run_pq(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R) {
  R.flt = 0; const int fm_ = O.flt >= 2 ? FMODE : O.flt; if (fm_ < 2 || MONLY) { FIX = fm_ > 0; B.nR = B.nU = 1; run_in(S, L, lo, hi, B, env, I, R); FIX = 0; return; }
  FLT = 1; B.nR = B.nU = 1; run_in(S, L, lo, hi, B, env, I, R); FLT = 0; if (!R.ok) return; if (FONLY) { R.flt = 1; return; }
  static thread_local Res Q; Q = R; FIX = 1; B.nR = B.nU = 1; run_in(S, L, lo, hi, B, env, I, R); FIX = 0; if (R.ok) { NFLP++; return; } R = Q; R.flt = 1; NFLQ++; }
struct BSc { int fch = 0; D score = 1e300, sm[3] = {0, 0, 0}, ref = 0; int nopen = 6; char why[24] = "";
  void take(const Res &R) { if (R.score < score) { score = R.score; fch = R.fch; memcpy(sm, R.sm, sizeof sm); nopen = R.nopen; ref = R.ref; memcpy(why, R.why, sizeof why); } }
  void give(Res &R) const { R.fch = score < 1e299 ? fch : 0; R.ok = false; R.dm = -1; R.uk = 0; R.unit = 0; if (score < 1e299) { R.score = score; memcpy(R.sm, sm, sizeof sm); R.nopen = nopen; R.ref = ref; memcpy(R.why, why, sizeof why); } } };
// ---------- patch_dch_v1: charts with a common root
#include "free_env.h"
#include "rel_env_v2.h"
#include "heavy5_env.h"
#include "free5_env.h"
#include "en2d_env.h"
static thread_local int RTM = 1, RTK = 0; static thread_local bool TWO = false; static std::atomic<long> NDC[10];
static Inp mkInpZ(const Chart &c, const G *env, int s, std::vector<G> &v) {
  geval(c.P, env, v); auto o = [&](int i) { return v[c.P.out[i]]; }; W T = wv(env[2]), J = wv(gcst(0, 1)), one = K(1);
  W Oq = one + T * T, iO = inv(Oq), A = wv(o(0), c.A0, 0), Wn = wv(o(1)), X = one + J * T, Y = one - J * T, Z = c.kp == 1 ? X * X : Y * Y;
  auto qt = [&](int f, int n, int p, int q) { W a = wv(o(n)); return wt(f ? a * inv(wv(o(n + 1))) : a, p, q); }; auto qi = [&](int f, int n, int p, int q) { W a = inv(wv(o(n))); return wt(f ? wv(o(n + 1)) * a : a, p, q); };
  W Kk = c.kp ? inv(Z) : one, iK = c.kp ? Z : one; int nw = c.kp ? c.wo - 1 : c.wo;
  W P = mulN(Wn * Kk, iO, nw), iP = mulN(inv(Wn) * iK, Oq, nw), d1 = qt(c.fz[2], 6, c.D1, 0), d2 = qt(c.fz[3], 8, c.D2, 0), d3 = qt(c.fz[4], 10, c.D3, 0);
  if (s < 0) { d1 = -d1; d2 = -d2; d3 = -d3; }
  return Inp{wv(gcst(1), 12, 0), wv(gcst(1), 0, 2), wv(gcst(1), -12, 0), mulN(A, iO, c.nA), mulN(inv(A), Oq, c.nA), -wt(P, 0, -2), -wt(iP, 0, 2), mulN(qt(c.fz[0], 2, c.E0, 0), iO, c.nE), mulN(qi(c.fz[0], 2, -c.E0, 0), Oq, c.nE), mulN(qt(c.fz[1], 4, c.S0, c.S1), iO, c.nS), mulN(qi(c.fz[1], 4, -c.S0, -c.S1), Oq, c.nS), d1, d2, d3};
}
// bodies 1 and 3 exchanged, d35 the unit (DHFL.Rho.mkE)
static Inp perm13(const Inp &i) { W ir3 = inv(i.r3); return Inp{i.r2 * ir3, ir3, i.ir2 * i.r3, i.a2 * i.ia3, i.ia2 * i.a3, i.ia3, i.a3, i.e * i.iff, i.f * i.ie, i.iff, i.f, i.d23 * i.iff, i.d13 * i.iff, i.d12 * i.iff}; }
// DHFL.Rho.rhoV: all weights in r into the coefficients (noR), kappa = the mass at the numbers D_ij (formula 0 or 1, flags FK n), k = 1 / kappa, rho^2 = Y k^2; with set: the box gets the scale rho, the three distances the factor k and the weight -1
static bool rhoInp(Box &B, Inp &i, const W &Yv, Lg &Lq, W &Z, Res &R, bool set) {
  G R1 = gpar(1), R2 = gmul(R1, R1), iR2 = grcp(R2); if (iR2.bad) return false;
  auto cq = [&](W &x) { if (x.q == 2) { x.a = gmul(x.a, R2); x.q = 0; } else if (x.q == -2) { x.a = gmul(x.a, iR2); x.q = 0; } }; for (W *p : {&i.r3, &i.a3, &i.ia3, &i.f, &i.iff}) cq(*p);
  for (W *p : {&i.r2, &i.r3, &i.ir2, &i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff, &i.d12, &i.d13, &i.d23}) if (p->q || p->a.bad) return false;
  Fl F0; memset(&F0, 0, sizeof F0); F0.u2 = F0.u3 = F0.yy = 1; Ed E0 = edges(i, F0, true); W kp; int bn = -1; D br = 1e301;
  for (int n = 0; n < 2; n++) { Fl Fn = F0; Fn.mu = n; Ms Mn = masses(E0, Fn, true); if (Mn.mu.a.bad || Mn.mu.q) continue; D r = rel(Mn.mu); if (r < br) { br = r; bn = n; kp = Mn.mu; } } if (bn < 0) return false;
  G ik = grcp(kp.a); if (ik.bad) return false; Z = wv(gmul(Yv.a, gmul(ik, ik))); if (Z.a.bad) return false; R.hn = bn; R.n0 = R.n1 = 0; if (!set) return true;
  D sup = -glo(gneg(Z.a)), inf = glo(Z.a); if (!(sup > 0) || !(sup < 1e30)) return false; D n1 = ceil(sqrt(sup) * (1 + 1e-9) * S80) + 4096, n0 = inf > 0 ? floor(sqrt(inf) * (1 - 1e-9) * S80) - 4096 : 0; if (!(n0 > 4096)) n0 = 0;
  G r = gcst((n0 + n1) / 2 / S80); r.e = (n1 - n0) / 2 / S80 * (1 + 1e-13) + 1e-23; B.Rp[1] = r; B.nR = 1;
  Lq.zr = !(n0 > 0); Lq.r1 = ceil(log2((n1 + 64) / S80) * 4096 + 1e-6) / 4096; Lq.r0 = Lq.zr ? 0 : floor(log2((n0 - 64) / S80) * 4096 - 1e-6) / 4096; R.n0 = n0; R.n1 = n1;
  for (W *p : {&i.d12, &i.d13, &i.d23}) { p->a = gmul(p->a, ik); p->q = -1; } return true;
}
// the input of a run: RTM = +-1 direct with this sign of the root, 2 through the mass, 3 through the mass with bodies 1 and 3 exchanged
static Inp inpD(const Side &S, Box &B, const G *env, std::vector<G> &v, Res &R, Lg &Lr, bool &rh, bool &bad) {
  if (S.c->rt) { B.Rp[1] = gpar(1); B.nR = 1; } Inp i = mkInpZ(*S.c, env, S.s, v); if (!S.c->rt) return i; W Yv = wv(v[S.c->P.out[12]]);
  if (RTM >= 2) { W Z; if (!rhoInp(B, i, Yv, Lr, Z, R, true)) { bad = true; R.score = 60; snprintf(R.why, sizeof R.why, "kappa"); R.nE = 0; R.dm = -1; smr(Yv, R.sm); return i; } rh = true; return RTM == 3 ? perm13(i) : i; }
  G X = grcp(Yv.a), Mq = gbad(); D kr = 0, ki = 0; if (!X.bad) { cd x(X.x[0], X.y[0]), k = 1. / std::sqrt(x); kr = k.real(); ki = k.imag(); Mq = gsq(X, kr, ki); }
  if (Mq.bad) { bad = true; R.score = 30 + log2(1 + std::min(1e12, 1e6 * gdev(Yv.a))); smr(Yv, R.sm); snprintf(R.why, sizeof R.why, "rootY"); R.nE = 0; R.dm = -1; TWO = true; return i; }
  R.kr = kr; R.ki = ki; TWO = !(glo(Mq) > 0); W w = wv(Mq); if (RTM < 0) w = -w; i.d12 = i.d12 * w; i.d13 = i.d13 * w; i.d23 = i.d23 * w; return i;
}
static void run_rt(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R) {
  BSc bs; const G r1 = B.Rp[1]; static thread_local Res Q; static thread_local std::vector<G> v; auto back = [&]() { B.Rp[1] = r1; B.nR = B.nU = 1; RTM = 1; RTK = 0; MONLY = 0; PER = 0; GVF = 0; FIX = 0; }; back();
  const bool mo = MO || O.mass == 2 || !O.rho; bool hvs = false; auto yes = [&](int rd) { R.ok = true; R.rd = rd; R.unit = R.uk = 0; R.score = 0; R.nopen = 0; R.why[0] = 0; NDC[rd]++; };
  for (int kd = 1; kd <= 2; kd++) { if (kd == 1 ? O.mass : O.eh) { RTM = 1; RTK = kd; MONLY = 1; run_pq(S, L, lo, hi, B, env, I, R); bool ok = R.ok, two = TWO; int e2 = -1; if (!ok && mo && !hvs) bs.take(R); if (ok && two) { RTM = -1; run_pq(S, L, lo, hi, B, env, I, Q); if (Q.ok) e2 = Q.dm; else { ok = false; if (mo && !hvs) bs.take(Q); } } back(); if (ok) { R.d2 = e2; yes(1); return; } }
    if (kd == 1) { FIX = 1; Inp i = mkInpZ(*S.c, env, S.s, v); W Yv = wv(v[S.c->P.out[12]]); int n = O.ef && S.c->cls == 0 ? freeBox(i, Yv) : -1; if (n >= 0) { back(); R.hn = n; R.dm = 101; R.nE = 1000; R.flt = 0; yes(5); return; }
      n = O.fb2 && S.c->cls == 0 ? freeBox2(i, Yv) : -1; if (n >= 0) { back(); R.dm = 101; R.nE = 1000; R.flt = 0; if (n >= 6) { R.hn = n - 2; R.n0 = std::nearbyint(F2Q * 1048576.); yes(7); } else { R.hn = n; yes(8); } return; }
      n = O.rf && S.c->cls == 0 ? relBox(i, Yv) : -1; if (n >= 0) { back(); R.hn = n; R.dm = 101; R.nE = 1000; R.flt = 0; yes(6); return; }
      En2C ce; const char *wy_ = ""; n = O.en4 && S.c->cls == 0 ? en2d(i, Yv, lo, &ce, &wy_) : -1; if (n >= 0) { back(); R.dm = 101; R.nE = 1000; R.flt = 0; R.hn = ce.n; R.en[0] = ce.n; R.en[1] = ce.sm; R.en[2] = ce.sm ? 0 : ce.zs; R.en[3] = ce.sm ? 0 : ce.h; for (int j = 0; j < 8; j++) R.en[4 + j] = ce.sm ? 0 : ce.c[j]; R.en[12] = ce.sm ? 0 : ce.mm; R.en[13] = ce.sm ? 0 : ce.mL; R.en[14] = ce.sm ? 0 : ce.mp; R.en[15] = ce.sm ? 0 : ce.mq; yes(9); return; }
      n = O.hv ? heavyBox(i, Yv) : -1; if (n >= 0) { back(); R.hn = n; R.n0 = std::nearbyint(HQ * 1048576.); R.dm = 101; R.nE = 1000; R.flt = 0; yes(7); return; }
      if (O.hv && S.c->hvc && mo) { bs.score = 1e300; Res Z; Z.score = HWHY == 4 ? 40 : 30 - 5 * HWHY + 8 * (1 - glo(HF.a) / gsz(HF.a)); Z.sm[0] = Z.sm[1] = Z.sm[2] = 0; smr(HWHY == 4 ? Yv : HF, Z.sm); Z.nopen = 1; Z.ref = R.ref; snprintf(Z.why, sizeof Z.why, HWHY == 1 ? "hsize" : HWHY == 2 ? "hmass" : HWHY == 3 ? "hphase" : "hinv"); bs.take(Z); hvs = true; }
      if (O.fcut && S.c->cls == 0 && mo) { bs.score = 1e300; Res Z; Z.score = F2W == 4 ? 40 : 30 - 5 * F2W + 8 * (1 - glo(F2F.a) / gsz(F2F.a)); Z.sm[0] = Z.sm[1] = Z.sm[2] = 0; smr(F2F, Z.sm); Z.nopen = 1; Z.ref = R.ref; snprintf(Z.why, sizeof Z.why, F2W == 1 ? "fsize" : F2W == 2 ? "fmass" : F2W == 3 ? "fphase" : "finv"); bs.take(Z); hvs = true; }
      Lg Lr; W Z; bool k = O.mass && rhoInp(B, i, Yv, Lr, Z, R, false); int d = k ? negdirI(Z) : -1; back(); if (d >= 0) { R.dm = d; R.nE = 1000; R.flt = 0; yes(4); return; } } }
  if (mo) { bs.give(R); return; }
  if (O.rho) for (int m = 2; m <= (O.rpx ? 3 : 2); m++) for (int gv = O.gv == 3 ? 2 : O.gv; gv >= 0; gv = O.gv == 3 ? gv - 2 : -1) { RTM = m; PER = m == 3; GVF = gv; run_pq(S, L, lo, hi, B, env, I, R); back(); if (R.ok) { yes(m); if (gv) NGV++; return; } bs.take(R); }
  bs.give(R); }
static void run_units(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R) {
  R.unit = R.uk = 0; R.rd = 0; if (S.c->rt) { run_rt(S, L, lo, hi, B, env, I, R); return; } bool uk = O.uk && S.c->ukp; if (MO && !O.uni && !uk) { PER = O.per; MONLY = 1; run_in(S, L, lo, hi, B, env, I, R); MONLY = 0; if (R.ok) R.unit = PER; return; }
  if (!O.uni && !uk && !O.gv) { PER = O.per; run_pq(S, L, lo, hi, B, env, I, R); if (R.ok) { R.unit = PER; NU[PER]++; } return; }
  int ord[3], n = 0; if (!O.uni) ord[n++] = O.per; else { ord[n++] = S.c->z3 ? 1 : 0; ord[n++] = S.c->z3 ? 0 : 1; if (O.uni == 2) ord[n++] = 2; } BSc bs;
  if (O.mass) for (int k = 0; k < n; k++) { PER = ord[k]; MONLY = 1; run_pq(S, L, lo, hi, B, env, I, R); MONLY = 0; if (R.ok) { R.unit = PER; NU[PER]++; return; } if (O.mass == 2 || MO) bs.take(R); }
  if (uk) { bool bad = false; uk::RW X[6], Y[6]; D h[3]; for (int t = 0; t < 3; t++) h[t] = std::max((hi[t] - lo[t]) / 2, 1e-300);
    for (int j = 0; j < 6; j++) { const G &g = env[3 + j]; if (g.bad) { bad = true; break; } auto cv = [&](const D *x, D er) { uk::RW r; r.v[0] = x[0]; for (int t = 0; t < 3; t++) r.v[1 + t] = x[1 + t] / h[t]; for (int k = 0; k < 6; k++) r.v[4 + k] = x[4 + k] / (h[uk::PA[k][0]] * h[uk::PA[k][1]]); r.e = er; r.p = r.q = 0; r.none = false; return r; }; X[j] = cv(g.x, g.e); Y[j] = cv(g.y, g.f); }
    if (!bad) { int ta = 0, tc = 0; const bool k2 = S.c->ukc == 2; uk::Res z = k2 ? uk::one_env2(*S.c->ukp, X, Y, S.s > 0 ? 'S' : 'N', lo, hi, ta, tc) : uk::one_env(*S.c->ukp, X, Y, S.s > 0 ? 'S' : 'N', lo, hi); if (z.ok && z.rel < (k2 ? std::min(O.ukm, .9) : O.ukm)) { R.ok = true; R.uk = k2 ? 2 : 1; R.unit = 0; memcpy(R.om, z.om, sizeof R.om); R.reg = k2 ? 10 * ta + (tc % 12 == 3) : S.c->ukr; R.dm = -1; R.score = 0; R.nopen = 0; R.nE = 0; R.why[0] = 0; NUK++; return; }
      if (!z.bad) { R.score = std::min(17., 1 + 2 * log2(1 + z.rel)); for (int t = 0; t < 3; t++) R.sm[t] = z.m[t]; R.nopen = 1; snprintf(R.why, sizeof R.why, "phase"); bs.take(R); } } }
  if (O.mass != 2 && !MO) for (int k = 0; k < n; k++) for (int gv = O.gv == 3 ? 2 : O.gv; gv >= 0; gv = O.gv == 3 ? gv - 2 : -1) { if (gv == (O.gv == 3 ? 2 : O.gv)) { OWNV = false; OWNN = 0; } PER = ord[k]; GVF = gv; run_pq(S, L, lo, hi, B, env, I, R); GVF = 0; if (R.ok) { R.unit = PER; NU[PER]++; if (gv) NGV++; return; } bs.take(R);
      if (gv == 0 && O.spl && OWNV && OWNN) { for (int g2 = O.gv == 3 ? 2 : O.gv; g2 >= 0 && OWNN; g2 = O.gv == 3 ? g2 - 2 : -1) { FONLY = OWNN; GVF = g2; run_pq(S, L, lo, hi, B, env, I, R); GVF = 0; FONLY = 0; } if (!OWNN) { R = OWNR; R.flt = 1; R.ok = true; R.score = 0; R.nopen = 0; R.why[0] = 0; R.unit = PER; NU[PER]++; NSPL++; return; } } }
  bs.give(R); }
static void run_box(const Side &S, const LeafS &L, const D *lo, const D *hi, Res &R) {
  Box B; box_init(B, lo, hi, S.c->eU); RCP = O.rcp; if (S.c->half) { D u0 = B.c[0], u1 = B.c[0] + B.h[0]; G r = u0 > B.h[0] * 1.0001 ? gsq(gpar(0), 1 / sqrt(u0), 0) : gbad(); if (r.bad) { r = gcst(sqrt(u1) / 2); r.e = sqrt(u1) / 2 * (1 + 1e-15); } B.eU = S.c->eU / 2; B.Up[1] = r; } G env[9]; TubeI I; tube(S, L, lo, hi, env, I); run_units(S, L, lo, hi, B, env, I, R); }
static void run_in(const Side &S, const LeafS &L, const D *lo, const D *hi, Box &B, G *env, const TubeI &I, Res &R) {
  R.fch = 0; R.rq = I.rq; R.own = I.own; R.ref = I.ref; R.sm[0] = R.sm[1] = R.sm[2] = 0; R.ok = false; R.nopen = 6; R.nseg = 0; R.why[0] = 0;
  static thread_local std::vector<G> v; const int fx_ = FIX; if (FLT) FIX = 1; Lg Lr; bool rh_ = false, bad_ = false; Inp i = S.c->z ? inpD(S, B, env, v, R, Lr, rh_, bad_) : mkInp(*S.c, env, S.s, v); FIX = fx_; if (bad_) return; Fl &F = R.F; memset(&F, 0, sizeof F);
  auto dv = [](const W &a) { if (a.a.bad) return 0.; D c = gab(a.a), d = gdev(a.a); return c > 0 ? log2(1 + std::min(1e12, d / c)) : 40.; };      // spread against centre, logarithmic
  auto pv = [&](const W &x) { return log2(1 + std::min(1e12, gdev(x.a) / std::max(gab(x.a), 1e-300))); };
  auto fail = [&](const char *w, D st, std::initializer_list<const W *> z) { snprintf(R.why, sizeof R.why, "%s", w); D s = 0; for (auto x : z) { s += dv(*x); smr(*x, R.sm); } R.score = 30 - st + s; };
  for (auto p : {&i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff}) if (p->a.bad) { fail("chart", 0, {&i.a2, &i.ia2, &i.a3, &i.ia3, &i.e, &i.ie, &i.f, &i.iff}); return; }
  Ed E = edges(i, F, false); for (auto p : {&E.w2, &E.w3, &E.xx, &E.u2, &E.u3, &E.yy}) if (p->a.bad) { fail("edges", 4, {&E.w2, &E.w3, &E.xx, &E.u2, &E.u3, &E.yy}); return; }
  Ms M = masses(E, F, false);
  if (DBG && O.fw == 1) { auto pr = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.2g%+.2gi(%.1g|%.1g)%s", n, x.p, x.q, x.a.x[0], x.a.y[0], gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300), x.a.bad ? "BAD" : ""); };
    fprintf(DBG, "  box %.4g %.4g %.4g w %.1e %.1e %.1e rq %.2g own %d eU %d\n  ", B.c[0], B.c[1], B.c[2], B.h[0], B.h[1], B.h[2], R.rq, R.own, B.eU); pr("a2", i.a2); pr("a3", i.a3); pr("e", i.e); pr("f", i.f); pr("d12", i.d12); pr("d13", i.d13); pr("d23", i.d23); fprintf(DBG, "\n  "); pr("w2", E.w2); pr("w3", E.w3); pr("xx", E.xx); pr("u2", E.u2); pr("u3", E.u3); pr("yy", E.yy); pr("y2", E.y2); pr("y3", E.y3); fprintf(DBG, "\n  "); W e31 = E.e3 - K(1), f31 = E.f3 - K(1); pr("e31", e31); pr("f31", f31); pr("e31y2", e31 * E.y2); pr("diff", f31 * E.y3 - e31 * E.y2); pr("mu", M.mu); pr("la", M.la); pr("y1", M.y1); pr("yc", M.yc); fprintf(DBG, "\n"); }
  R.nE = 0; R.dm = -1; if (O.mass && !FLT && RTK != 2 && !rh_ && !M.mu.a.bad && (R.dm = negdirI(M.mu)) >= 0) { R.ok = true; R.score = 0; R.nopen = 0; R.nE = 1000; return; } if (O.eh && PER == 0 && !FLT && RTK != 1 && !rh_ && energyBox(i, M)) { R.ok = true; R.score = 0; R.nopen = 0; R.nE = 1000; R.dm = 100; NEH++; return; }
  if (M.mu.a.bad || M.la.a.bad || M.y1.a.bad || M.yc.a.bad) { fail("mass", 8, {&E.w2, &E.w3, &E.xx, &E.u2, &E.u3, &E.yy, &M.mu, &M.la}); return; }
  if (O.mass == 2 || MONLY == 1) { D m = 0; { const G &g = M.mu.a; D a = -1e300, c = gab(M.mu); (void)c; for (int d = 0; d < NDR; d++) if (!DR[d] || DA[d] == 0) a = std::max(a, DA[d] * (DR[d] ? g.x[0] : -g.x[0]) + DBb[d] * (DI[d] ? g.y[0] : -g.y[0])); m = gdev(g) / std::max(gab(g), 1e-300) - a / std::max(gab(g), 1e-300); } R.score = 5 + m; smr(M.mu, R.sm); snprintf(R.why, sizeof R.why, "real mu"); return; }
  Nw N = netw(E, M);
  const int *sg = unitSg(S.c->cls); W t = wv(env[2]);
  R.hint[0] = cbrt(B.c[2] * B.c[2]); R.hint[1] = 1 / B.c[2]; D t0 = B.c[2]; G r = t0 > 0 ? grk(env[2], cbrt(t0 * t0), 1 / t0) : gbad(); if (r.bad) { fail("root", 9, {&t}); return; } W rW = wv(r);
  Lg Lq; Lq.zs = !(lo[0] > 0); Lq.zr = !(lo[1] > 0); Lq.s0 = Lq.zs ? 0 : floor(log2(lo[0]) / S.c->eU * 4096 - 1e-6) / 4096; Lq.s1 = ceil(log2(hi[0]) / S.c->eU * 4096 + 1e-6) / 4096; Lq.r0 = Lq.zr ? 0 : floor(log2(lo[1]) * 4096 - 1e-6) / 4096; Lq.r1 = ceil(log2(hi[1]) * 4096 + 1e-6) / 4096; if (rh_) { Lq.zr = Lr.zr; Lq.r0 = Lr.r0; Lq.r1 = Lr.r1; }
  const Lt2 *L2p = nullptr; RLin rli; bool rlok = false; E2In e2i; bool e2ok = false; E1In e1i; auto labels = [&](auto cf, auto ex) { int no = 0; D sd = 0; int nd = 0;
    for (int iz = 0; iz < 3; iz++) { G z = iz == 0 ? gcst(1) : gcst(-.5, iz == 1 ? W3 : -W3); W zW = wv(z), X0 = (K(1) + rW) * (K(1) + rW * zW), al; if (iz == 0) al = K(1) + rW; else { cd x(X0.a.x[0], X0.a.y[0]), k = 1. / std::sqrt(x); al = wv(gsq(X0.a, k.real(), k.imag())); if (iz == 1) { R.hint[2] = k.real(); R.hint[3] = k.imag(); } }
      for (int sa = 0; sa < 2; sa++) { int q = 2 * iz + sa, sw9 = 0; Cf C = cf(zW, sa ? -al : al); Poly PS[3] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}};
        R.lk[q] = R.lsp[q] = R.lsq[q] = R.ldr[q] = 0; bool ok = cover(PS, 3, Lq, R.sg[q], nullptr); if (!ok && O.shift && (Lq.zs || Lq.zr)) { int sh[2]; ok = coverS(C, Lq, R.sg[q], sh); if (ok) { R.lsp[q] = sh[0]; R.lsq[q] = sh[1];
#pragma omp atomic
          NSH++;
        } } if (!ok && O.lig && FLT && L2p) { Cd9 d = relD(*L2p, C, rW, zW, sa ? -al : al); Poly PA[5] = {PS[0], PS[1], PS[2], {4, {0, 1, 2, 3}, {&d.d0, &d.d1, &d.d2, &d.d3}}, {5, {0, 1, 2, 3, 4}, {&d.h0, &d.h1, &d.h2, &d.h3, &d.h4}}}; ok = cover(PA, 5, Lq, R.sg[q], nullptr); if (ok) ok = swOf(PA, 5, R.sg[q], sw9); if (ok) { R.lk[q] = 9; NLIG++; } else R.sg[q].clear();
          if (!ok && DBG) { auto pq = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.2e%+.2ei(%.1g)", n, x.p, x.q, x.a.x[0], x.a.y[0], gdev(x.a) / std::max(gab(x.a), 1e-300)); }; fprintf(DBG, "\n   D z%d s%d gv%d:", iz, sa, GVF); pq("a0", C.a0); pq("a3", C.a3); pq("a4", C.a4); pq("b0", C.b0); pq("b1", C.b1); pq("b2", C.b2); pq("b3", C.b3); pq("d0", d.d0); pq("d1", d.d1); pq("d2", d.d2); pq("d3", d.d3); pq("h0", d.h0); pq("h1", d.h1); pq("h2", d.h2); pq("h3", d.h3); pq("h4", d.h4); fprintf(DBG, "\n"); }
        } if (!ok && iz == 0 && L2p && O.ph1 && rulW(*L2p, rW, sa ? -al : al)) { ok = true; R.lk[q] = 1; R.ldr[q] = RWD;
#pragma omp atomic
          NPH++;
        } if (!ok && rlok && O.cc) { Cc4 c4 = relC(rli, C, rW, zW, sa ? -al : al); std::vector<int> SP(1, 0), SQ(1, 0); if (DBG) { auto q = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.1e(%.1g|%.1g)", n, x.p, x.q, gab(x.a), gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300)); }; fprintf(DBG, "\n   C z%+.1f al%+.1f:", zW.a.y[0], sa ? -al.a.x[0] : al.a.x[0]); q("c0", c4.c0); q("c1", c4.c1); q("c2", c4.c2); q("c3", c4.c3); }
          Poly P4[4] = {PS[0], PS[1], PS[2], {4, {0, 1, 2, 3}, {&c4.c0, &c4.c1, &c4.c2, &c4.c3}}}; ok = cover4(P4, Lq, R.sg[q]); if (ok) {
#pragma omp atomic
          NCC++;
        } } if (!ok && rlok && O.rl) { W o_ = K(1) + rW, at3_ = (o_ * (K(1) + rW * zW)) * (sa ? -al : al); RLin q_ = rli; W iET = inv(rli.ET); q_.h = ((at3_ - t) * rli.mF + rli.tF) * iET; if (!q_.h.a.bad && rulL(q_, rW, zW, sa ? -al : al, Lq)) { ok = true; R.lk[q] = 2;
#pragma omp atomic
          NRL++;
        } } if (!ok && e1i.ok && L2p && O.e1 == 5) { std::vector<Seg> sq; D W0 = coverR(PS, 3, Lq, sq); if (rulEc(e1i, *L2p, C, rW, zW, sa ? -al : al, W0, Lq, sq)) { ok = true; R.lk[q] = 7; memcpy(R.er[q], ERC, sizeof ERC); R.sg[q].clear(); for (int j_ = (int)sq.size() - 1; j_ >= 0; j_--) R.sg[q].push_back({sq[j_].k, sq[j_].i, sq[j_].d, j_ ? sq[j_ - 1].e : 0.}); NEc++; } }
        if (!ok && e2ok) { std::vector<Seg> sq; D W0 = coverR(PS, 3, Lq, sq); if (rulE3(e2i, *L2p, rW, zW, sa ? -al : al, W0, Lq)) { ok = true; R.lk[q] = 3;
#pragma omp atomic
          NE3++;
        } else if (rulE(e2i, *L2p, rW, zW, sa ? -al : al, W0, Lq)) { ok = true; R.lk[q] = 4;
#pragma omp atomic
          NE2++;
        } } if (!ok && iz == 0 && L2p && O.tau1) { std::vector<Seg> sq; D W0 = coverR(PS, 3, Lq, sq); if (rulT(*L2p, rW, sa ? -al : al, C, W0, Lq)) { ok = true; R.lk[q] = 5;
#pragma omp atomic
          NT1++;
        } } if (!ok && O.eps) { Ex x; if (ex(zW, sa ? -al : al, C, x)) { D W0 = coverR(PS, 3, Lq, R.sg[q]); if (W0 < 1e299 && testE(x, W0, Lq)) { ok = true; R.nE++; R.lk[q] = 6; } } } R.sw[q] = ok && R.lk[q] == 9 ? sw9 : 0; if (ok && FLT && !R.lk[q]) { bool k3 = false; for (auto &s_ : R.sg[q]) if (s_.k == 3) k3 = true; if (k3) { Cc4 c4 = relC(rli, C, rW, zW, sa ? -al : al); Poly P4[4] = {PS[0], PS[1], PS[2], {4, {0, 1, 2, 3}, {&c4.c0, &c4.c1, &c4.c2, &c4.c3}}}; ok = swOf(P4, 4, R.sg[q], R.sw[q]); } else ok = swOf(PS, 3, R.sg[q], R.sw[q]); }
        R.nseg = std::max(R.nseg, (int)R.sg[q].size());
        if (!ok) { no++; for (int k = 0; k < 3; k++) for (int m = 0; m < PS[k].n; m++) { sd += dv(*PS[k].c[m]); smr(*PS[k].c[m], R.sm); nd++; } } } }
    R.nopen = no; if (!no) { R.ok = true; R.score = 0; return true; } R.score = no + 3 * sd / nd; if (O.sc) R.score = 18 * R.score / (18 + R.score); snprintf(R.why, sizeof R.why, "open%d", no); return false; };
  if (O.prog >= 4) { static thread_local Net3 Z; Z.init(E, M, N); int fb; Rg2 g = Z.run(E, M, fb); F.net = 5 + fb; Lt2 T = lets3(E, M, g, F, t, sg[0] < 0, sg[1] < 0, sg[2] < 0); for (int z = 0; z < 4; z++) R.fc[z] = Z.ct[z]; R.fc[4] = Z.cp; R.fc[5] = Z.ce; R.fc[6] = Z.cf; R.fc[7] = Z.cm; R.fc[8] = F.uU; R.fc[8] = LFU; R.fc[9] = LWF; R.fc[10] = LFE; R.fc[11] = LFT; R.fc[12] = Z.kb[1]; R.fc[13] = Z.kb[2]; R.fc[14] = 0; R.fc[15] = Z.laf ? 10000000 + Z.lcode() : Z.gvn ? 20000000 + 10 * Z.gvn + (Z.cf == 20) : 0; if (R.fc[6] == 20) R.fc[6] = 0;
    if (DBG) { auto pr = [&](const char *n, const W &x) { fprintf(DBG, " %s[%d,%d]%.1e(%.1g|%.1g)", n, x.p, x.q, gab(x.a), gdev(x.a) / std::max(gab(x.a), 1e-300), (x.a.e + x.a.f) / std::max(gab(x.a), 1e-300)); };
      fprintf(DBG, "  P3 box %.4g %.4g %.4g w %.1e %.1e %.1e rq %.2g own %d f %d ft %d flags %d%d%d%d%d.%d%d%d%d\n  ", B.c[0], B.c[1], B.c[2], B.h[0], B.h[1], B.h[2], R.rq, R.own, fb, Z.ft, F.u2, F.w3, F.u3, F.xx, F.yy, F.mu, F.la, F.y1, F.uU);
      pr("a2", i.a2); pr("a3", i.a3); pr("e", i.e); pr("f", i.f); pr("d12", i.d12); pr("d13", i.d13); pr("d23", i.d23); fprintf(DBG, "\n  "); pr("w2", E.w2); pr("w3", E.w3); pr("xx", E.xx); pr("u2", E.u2); pr("u3", E.u3); pr("yy", E.yy); fprintf(DBG, "\n  ");
      pr("mu", M.mu); pr("la", M.la); pr("y1", M.y1); pr("yc", M.yc); pr("w12", N.w12); pr("w13", N.w13); pr("w23", N.w23); pr("w15", N.w15); pr("w25", N.w25); pr("w35", N.w35); fprintf(DBG, "\n  "); pr("T", g.T); pr("E", g.E2); pr("Th", g.Th); pr("e1", g.e1); pr("l1", g.l1); pr("X3", T.X3); pr("mF", T.mF); pr("tF", T.tF); pr("P12", Z.P[0][1]); pr("P13", Z.P[0][2]); pr("P23", Z.P[1][2]); pr("P15", Z.P[0][3]); pr("P25", Z.P[1][3]); pr("P35", Z.P[2][3]); fprintf(DBG, "\n");
      if (O.nd < 0) { Vt Vq = pots2v(N, 0); int qf; Rg2 h = sums2(E, M, N, Vq, qf); Lt2 Q = lets2(E, M, h, F, false, t, false, false, sg[0] < 0, sg[1] < 0, sg[2] < 0); auto rt = [&](const char *n, const W &a, const W &b) { D s = B.eU; cd x(a.a.x[0], a.a.y[0]), y(b.a.x[0], b.a.y[0]); cd q = x / y * pow(B.c[0], (a.p - b.p) / s) * pow(B.c[1], (D)(a.q - b.q)); fprintf(DBG, " %s %.8g%+.2gi", n, q.real(), q.imag()); };
        for (int z = 0; z < 2; z++) { W zW = wv(z ? gcst(-.5, W3) : gcst(1)), al = z ? W() : K(1) + rW; if (z) { W X0 = (K(1) + rW) * (K(1) + rW * zW); cd x(X0.a.x[0], X0.a.y[0]), k = 1. / std::sqrt(x); al = wv(gsq(X0.a, k.real(), k.imag())); } Cf A = coef2(T, rW, zW, al), C = coef2(Q, rW, zW, al); fprintf(DBG, "  quotients new/old:"); rt("a0", A.a0, C.a0); rt("a3", A.a3, C.a3); rt("a4", A.a4, C.a4); rt("b0", A.b0, C.b0); rt("b1", A.b1, C.b1); rt("b2", A.b2, C.b2); rt("b3", A.b3, C.b3); rt("r4", A.r4, C.r4); fprintf(DBG, "\n"); } }
      fprintf(DBG, "  labels:"); labels([&](const W &z, const W &al) { return coef2(T, rW, z, al); }, [&](const W &z, const W &al, const Cf &C, Ex &x) { fprintf(DBG, "\n   z%.1f al%+.1f", z.a.y[0], al.a.x[0]); pr("a0", C.a0); pr("a3", C.a3); pr("a4", C.a4); pr("b0", C.b0); pr("b1", C.b1); pr("b2", C.b2); pr("b3", C.b3); return false; }); fprintf(DBG, "\n"); }
    if (O.e1) { e1i.S3 = E.r3 * E.x3; e1i.T = g.T; e1i.ok = !Z.laf && !e1i.S3.a.bad && !e1i.T.a.bad; }
    L2p = &T; if ((O.rl || O.cc) && Z.laf) { W c = sg[2] < 0 ? -(wv(gcst(0, 1)) * t) : wv(gcst(0, 1)) * t, W1 = K(1) - c, W2 = (E.a22 * E.a2) * (K(1) - (sg[0] < 0 ? -c : c)), W3_ = (E.a32 * E.a3) * (K(1) - (sg[1] < 0 ? -c : c)), ir3 = rcp3(E.r3), l = bst(W3_ - W2, (W2 - W1) * (E.a32 * ir3)), q1 = (W2 * E.a22) * E.ir2 + (W3_ * E.a32) * ir3, S3 = E.r3 * E.x3, ET = g.T * g.E2, iET = inv(ET); rli = RLin{t, M.mu, T.w2, g.T, g.E2, (S3 * S3) * g.E2, T.yc, T.y1, T.s0, T.s1, T.t0, T.t1, T.ycU, T.X3, W(), ET, K(27) * (q1 * ((g.T * g.T) * g.E2)), l * g.Th, mup(M.la)}; rli.mF = T.mF; rli.tF = T.tF; rlok = !iET.a.bad; } if (O.e2) { W c = sg[2] < 0 ? -(wv(gcst(0, 1)) * t) : wv(gcst(0, 1)) * t; W W1 = K(1) - c, W2 = (E.a22 * E.a2) * (K(1) - (sg[0] < 0 ? -c : c)), W3_ = (E.a32 * E.a3) * (K(1) - (sg[1] < 0 ? -c : c)), ir3 = rcp3(E.r3), l = bst(W3_ - W2, (W2 - W1) * (E.a32 * ir3)), q1 = (W2 * E.a22) * E.ir2 + (W3_ * E.a32) * ir3, WE = W1 * g.E2, S3 = E.r3 * E.x3; W mlw = M.mu * T.lw2;
      e2i = E2In{t, M.mu, mlw, ((K(27) * mlw) * (M.la * (T.w2 * T.w2))) * T.T3, g.T, S3 * S3, K(27) * (q1 * (g.T * g.T)), l * g.Th, M.mu * (WE - l * g.e1), t * (l * g.l1 - (K(1) + (E.r2 + E.r3)) * WE)}; e2ok = true; e2i.l = l; e2i.e1 = g.e1; e2i.l1 = g.l1; e2i.W1 = W1; e2i.r123 = K(1) + (E.r2 + E.r3); D br = 1e301; for (int f = 0; f < 4; f++) for (int z = 0; z < 3; z++) { W la_, R_; Z.thr(f, z, la_, R_); if (R_.a.bad || la_.a.bad) continue; D q = rel(R_); if (DBG) fprintf(DBG, " Thr(%d%d) %.1f..%.1f rel %.2g;", f, z, std::max(-999., mlo(R_).l), mup(R_).l, q); if (q < br) { br = q; e2i.lam = la_; e2i.Thr = R_; e2i.cub = true; } } } auto exf = [&](const W &z, const W &al, const Cf &C, Ex &x) { W o = K(1) + rW, rz = rW * z, at3 = (o * (K(1) + rz)) * al; x.V = T.t * T.yc - at3 * T.y1; W S3 = E.r3 * E.x3; x.ka = (K(1) - rW * rz) * ((S3 * S3) * x.V); x.E = g.E2; x.T = g.T; x.ycU = T.ycU; x.Yh = T.t0 + rW * T.t1; x.a3 = C.a3; x.a4 = C.a4; x.b3 = C.b3; x.be2 = (K(3) * (at3 * (T.mu * T.lw2))) * (T.s0 + rz * T.s1); return true; };
    for (int j = 0; j < 3; j++) R.xr[j].kind = 0;
    bool okA = FONLY ? true : labels([&](const W &z, const W &al) { return coef2(T, rW, z, al); }, exf); if (FONLY) { R.nopen = 0; R.ok = true; R.score = 0; }
    // patch_runs_v2: the runs of the other sign choices of the end (U0AN.RunE1 mirror; U0AN.CrossV1 at a zero of the sign number), six labels each, with hints
    bool fch_ = false; D sdx_ = 0; int ndx_ = 0; int iz0_ = 0; auto six = [&](const Lt2 &Tx, const W &rx, RunH &h) { int no = 0; h.flt = FLT; for (int z = 0; z < 2 * iz0_; z++) { h.lk[z] = h.lsp[z] = h.lsq[z] = h.ldr[z] = 0; h.sg[z].clear(); } for (int iz = iz0_; iz < 3; iz++) { G z = iz == 0 ? gcst(1) : gcst(-.5, iz == 1 ? W3 : -W3); W zW = wv(z), X0 = (K(1) + rx) * (K(1) + rx * zW), al; if (iz == 0) al = K(1) + rx; else { cd x(X0.a.x[0], X0.a.y[0]), k = 1. / std::sqrt(x); al = wv(gsq(X0.a, k.real(), k.imag())); if (iz == 1) { h.hint[2] = k.real(); h.hint[3] = k.imag(); } }
        for (int sa = 0; sa < 2; sa++) { int qq = 2 * iz + sa; Cf C = coef2(Tx, rx, zW, sa ? -al : al); Poly PS[3] = {{3, {0, 3, 4}, {&C.a0, &C.a3, &C.a4}}, {4, {0, 1, 2, 3}, {&C.b0, &C.b1, &C.b2, &C.b3}}, {4, {0, 1, 2, 4}, {&C.r0, &C.r1, &C.r2, &C.r4}}};
          h.lk[qq] = h.lsp[qq] = h.lsq[qq] = h.ldr[qq] = 0; bool ok = cover(PS, 3, Lq, h.sg[qq], nullptr); if (!ok && O.shift && (Lq.zs || Lq.zr)) { int sh[2]; ok = coverS(C, Lq, h.sg[qq], sh); if (ok) { h.lsp[qq] = sh[0]; h.lsq[qq] = sh[1]; } }
          if (!ok && O.lig && FLT) { Cd9 d = relD(Tx, C, rx, zW, sa ? -al : al); Poly PA[5] = {PS[0], PS[1], PS[2], {4, {0, 1, 2, 3}, {&d.d0, &d.d1, &d.d2, &d.d3}}, {5, {0, 1, 2, 3, 4}, {&d.h0, &d.h1, &d.h2, &d.h3, &d.h4}}}; ok = cover(PA, 5, Lq, h.sg[qq], nullptr); if (ok) ok = swOf(PA, 5, h.sg[qq], h.sw[qq]); if (ok) { h.lk[qq] = 9; NLIG++; } else h.sg[qq].clear();
            if (!ok && DBG) { auto pq = [&](const char *n, const W &x) { double s_ = pow(B.c[0], (double)x.p / B.eU) * pow(B.c[1], (double)x.q); fprintf(DBG, " %s %.2e%+.2ei(%.1g)", n, x.a.x[0] * s_, x.a.y[0] * s_, gdev(x.a) / std::max(gab(x.a), 1e-300)); }; fprintf(DBG, "\n   SIX z%d s%d gv%d:", iz, sa, GVF); pq("a0", C.a0); pq("a3", C.a3); pq("a4", C.a4); pq("b0", C.b0); pq("b1", C.b1); pq("b2", C.b2); pq("b3", C.b3); pq("r0", C.r0); pq("r1", C.r1); pq("r2", C.r2); pq("r4", C.r4); pq("d0", d.d0); pq("d1", d.d1); pq("d2", d.d2); pq("d3", d.d3); pq("h0", d.h0); pq("h1", d.h1); pq("h2", d.h2); pq("h3", d.h3); pq("h4", d.h4); fprintf(DBG, "\n"); } }
          if (ok && FLT && h.lk[qq] != 9) ok = swOf(PS, 3, h.sg[qq], h.sw[qq]); if (!ok && iz == 0 && O.ph1 && rulW(Tx, rx, sa ? -al : al)) { ok = true; h.lk[qq] = 1; h.ldr[qq] = RWD; } if (!ok) { no++; if (O.spl) for (int k_ = 0; k_ < 3; k_++) for (int m_ = 0; m_ < PS[k_].n; m_++) { sdx_ += dv(*PS[k_].c[m_]); if (!fch_) smr(*PS[k_].c[m_], R.sm); ndx_++; } } } } return no; };
    auto fcs = [&](RunH &h, const Fl &Fx) { for (int z = 0; z < 16; z++) h.fc[z] = R.fc[z]; h.fc[8] = LFU; h.fc[9] = LWF; h.fc[10] = LFE; h.fc[11] = LFT; };
    bool se2_ = sg[0] < 0, se3_ = sg[1] < 0, sr_ = sg[2] < 0; int nm = 0, n4 = 0; const char *wo = "";
    int need_ = 0; if (okA && O.mir && hi[2] >= 1 - 1e-12 && (!FONLY || (FONLY & 4))) { RNMB++; RunH &h = R.xr[0]; h.kind = 1; const bool m1_ = O.mir == 4; W tm = m1_ ? K(1) : inv(t); D t0m = m1_ ? 1. : 1 / B.c[2]; G rgm = m1_ ? gcst(1) : grk(tm.a, cbrt(t0m * t0m), 1 / t0m); h.hint[0] = cbrt(t0m * t0m); h.hint[1] = 1 / t0m;
      if (rgm.bad) { nm = 6; RNMF++; wo = "mirroot"; } else { Fl Fm = F; Lt2 Tm = lets3(E, M, g, Fm, tm, se2_, se3_, !sr_, se2_, se3_); fcs(h, Fm); iz0_ = m1_; nm = six(Tm, wv(rgm), h); iz0_ = 0; h.F = Fm; h.hasF = true; if (nm) { RNMF++; wo = "mirror"; } else RNMOK++; } }
    bool sgok = true; { const int ec = ecls(S.c->cls); W sv = ec == 0 ? i.a3 : ec == 1 ? i.a2 * i.ia3 : i.a2; sgok = !sv.a.bad && (glo(sv.a) > 0 || glo(gneg(sv.a)) > 0); }
    if (okA && O.r4 && !sgok) { RN4B++;
      static const bool CH[3][2][2] = {{{false, true}, {true, true}}, {{false, true}, {true, false}}, {{true, false}, {true, true}}};
      for (int j = 0; j < 2; j++) { if (FONLY && !(FONLY & (1 << j))) continue; const int n4_ = n4; struct Nd { int &n4, &need; int n0, j; ~Nd() { if (n4 > n0) need |= 1 << j; } } nd_{n4, need_, n4_, j}; const int ec = ecls(S.c->cls); bool sa2 = CH[ec][j][0], sa3 = CH[ec][j][1]; RunH &h = R.xr[1 + j];
        W q2 = E.r2 * (sa2 ? -E.a2 : E.a2), q3 = E.r3 * (sa3 ? -E.a3 : E.a3), P_ = K(1) + (q2 + q3), Q_ = K(1) + ((se2_ ? -q2 : q2) + (se3_ ? -q3 : q3));
        if (O.r4n) { W J_ = wv(gcst(0, 1)) * Q_, Js = wv(gcst(0, 11. / 1024)) * Q_; W Xq[4] = {P_ - Js, P_ - J_, P_ + Js, P_ + J_}; int kd[2] = {-1, -1}; for (int u = 0; u < 2; u++) { const W &X1 = Xq[2 * u], &X2 = Xq[2 * u + 1]; D bm = 0; if (X1.a.bad || X2.a.bad) continue; for (int d = 0; d < NDR; d++) { W u_ = wv(gcst(cos(2 * M_PI * d / NDR), sin(2 * M_PI * d / NDR))); D m = std::min(glo((u_ * X1).a) / std::max(gab(X1.a), 1e-300), glo((u_ * X2).a) / std::max(gab(X2.a), 1e-300)); if (m > bm) { bm = m; kd[u] = d; } } if (bm < 2e-3) kd[u] = -1; } if (kd[0] >= 0 && kd[1] >= 0) { h.kind = 4; h.sr = false; h.dn = 1000 * kd[0] + kd[1]; NR4N++; continue; } }
        W R3 = P_ * inv(Q_);
        W ta = -(wv(gcst(0, 1)) * R3), tb = wv(gcst(0, 1)) * R3;   // othT: sr' = false: t' = -i P'/Q'; sr' = true: t' = i P'/Q'
        bool srp; W tp; if (!ta.a.bad && ta.p == 0 && ta.q == 0 && glo(ta.a) > 0) { srp = false; tp = ta; } else if (!tb.a.bad && tb.p == 0 && tb.q == 0 && glo(tb.a) > 0) { srp = true; tp = tb; } else { RN4U++; n4++; wo = "r4undec"; if (O.spl) { sdx_ += dv(ta) + 2; ndx_++; smr(ta, R.sm); } continue; }
        h.sr = srp; if (glo(gsub(tp.a, gcst(1))) > 0) { RN4G++; h.kind = 2; continue; }   // OthC.big: t' > 1 on the box
        D tq = tp.a.x[0]; G rg = tq > 0 ? grk(tp.a, cbrt(tq * tq), 1 / tq) : gbad(); if (rg.bad) { RN4U++; n4++; wo = "r4root"; if (O.spl) { sdx_ += dv(tp) + 1; ndx_++; smr(tp, R.sm); } continue; }
        h.kind = 3; h.hint[0] = cbrt(tq * tq); h.hint[1] = 1 / tq; Fl Fx = F; Lt2 Tx = lets3(E, M, g, Fx, tp, se2_, se3_, srp, sa2, sa3); fcs(h, Fx); fch_ = true; int no = six(Tx, wv(rg), h); fch_ = false; if (no && O.spl) smr(tp, R.sm); h.F = Fx; h.hasF = true; RN4R++; if (no) { RN4F++; n4 += no; wo = "rule4"; } else RN4OK++; } }
    if (nm && (O.mir == 1 || O.mir == 4)) need_ |= 4;
    if (O.spl && FONLY) { for (int j = 0; j < 3; j++) { const int b_ = j ? 1 << (j - 1) : 4; if ((FONLY & b_) && !(need_ & b_) && R.xr[j].kind) { OWNR.xr[j] = R.xr[j]; OWNN &= ~b_; } } R.ok = OWNN == 0; if (!R.ok) { R.nopen = nm + n4; R.score = 1 + nm + n4 + (ndx_ ? 3 * sdx_ / ndx_ : 0); } return; }
    if (O.spl && need_ && okA && (!OWNV || __builtin_popcount(need_) < __builtin_popcount(OWNN))) { OWNV = true; OWNR = R; OWNR.flt = FLT; OWNN = need_; }
    if ((nm && (O.mir == 1 || O.mir == 4)) || (n4 && O.r4 == 1)) { R.ok = false; R.fch = O.spl && !nm && n4; R.nopen = nm + n4; R.score = O.spl && !nm ? 1 + .4 * std::min(3., ndx_ ? sdx_ / ndx_ : 0.) + .05 * n4 : 1 + nm + n4 + (O.spl && ndx_ ? 3 * sdx_ / ndx_ : 0); snprintf(R.why, sizeof R.why, "%s%d", wo, nm + n4); }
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
// ---------- the tree, axis by trial (the rule)
struct Tn { int ax; D c; int l, r; Fl F; int dm; int tub = 0; D X[6]; int flt = 0, sw[6] = {0, 0, 0, 0, 0, 0}; int unit = 0, uk = 0, om[6] = {0, 0, 0, 0, 0, 0}, reg = 0;  std::vector<Seg> sg[6]; int lk[6], lsp[6], lsq[6], ldr[6], fc[16]; D hint[4]; RunH xr[3]; int rd = 0, d2 = -1, hn = 0; D kr = 0, ki = 0, n0 = 0, n1 = 0; D en[16] = {0}; int er[6][4] = {{0}}; };
static void tnh(Tn &t, const Res &r) { if (r.ok) { t.rd = r.rd; t.d2 = r.d2; t.hn = r.hn; t.kr = r.kr; t.ki = r.ki; t.n0 = r.n0; t.n1 = r.n1; memcpy(t.en, r.en, sizeof t.en); memcpy(t.er, r.er, sizeof t.er); } else t.rd = 0; t.flt = r.ok && r.dm < 0 && !r.uk && r.flt; if (t.flt) memcpy(t.sw, r.sw, sizeof t.sw); if (r.ok) { t.unit = r.unit; t.uk = r.uk; t.reg = r.reg; memcpy(t.om, r.om, sizeof t.om); } else t.unit = t.uk = 0; if (O.verb != 2 || !r.ok || r.dm >= 0) return; for (int q = 0; q < 6; q++) { t.sg[q] = r.sg[q]; t.lk[q] = r.lk[q]; t.lsp[q] = r.lsp[q]; t.lsq[q] = r.lsq[q]; t.ldr[q] = r.ldr[q]; } memcpy(t.fc, r.fc, sizeof t.fc); memcpy(t.hint, r.hint, sizeof t.hint); for (int j = 0; j < 3; j++) t.xr[j] = r.xr[j]; }
struct Out { std::string ptxt, ytxt; int np = 0; std::vector<Tn> t; int nT = 0; D rho = 0; std::string td; D fl[3], fh[3]; int nE = 0, nM = 0; int boxes, evals; char why[24]; D us; int maxd; std::vector<std::array<D, 6>> bx; std::string shape; D w0, sc0; int f0[10]; };
// place of a cut: the middle; for a wide range the geometric middle (lo > 0) or an eighth of the upper end (lo = 0)
static inline D cutp(D a, D b) { D m = (a + b) / 2; if (!O.geo) return m; if (a > 0) { if (b > 3 * a) m = sqrt(a * b); } else m = b / (O.geo == 2 ? 8 : 2); D q = std::floor(m * S80 + .5) / S80; return q > a && q < b ? q : (a + b) / 2; }
// score of a box in the choice of the axis: a refused slope table counts, more than any width
static inline D cs(const Res &r) { return r.ok ? 0 : r.score + (O.crit && r.ref > 0 ? 4 + 3 * log2(1 + std::min(r.ref, 1e6)) : 0); }
static void side_run(const Side &S, Out &o) {
  auto T0 = std::chrono::steady_clock::now(); LeafS L; if (O.tube == 7 && !T6P) { leaf_lite(S, L); L.t7 = TL7; } else leaf_init(S, L); o.why[0] = 0; o.evals = 0; o.boxes = 0; o.maxd = 0;
  auto fin = [&]() { o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); };
  Res r; run_box(S, L, S.lo, S.hi, r); o.evals = 1; o.sc0 = r.score; memcpy(o.f0, &r.F, sizeof(int) * 10); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); o.t.push_back({-1, 0, -1, -1, r.F, r.ok ? r.dm : -2}); tnh(o.t.back(), r); if (r.ok) { o.boxes = 1; if (r.nE >= 1000) o.nM = 1; o.bx.push_back({S.lo[0], S.lo[1], S.lo[2], S.hi[0], S.hi[1], S.hi[2]}); fin(); return; }
  snprintf(o.why, sizeof o.why, "%s", r.why); if (!O.tree) { o.boxes = -1; fin(); return; }
  struct Bx { D lo[3], hi[3]; int dep, id; D sm[3], ref; int fch; }; std::vector<Bx> st; Bx b; b.fch = r.fch; memcpy(b.lo, S.lo, sizeof b.lo); memcpy(b.hi, S.hi, sizeof b.hi); b.dep = 0; b.id = 0; memcpy(b.sm, r.sm, sizeof b.sm); b.ref = r.ref; st.push_back(b);
  auto pick = [&](const Bx &x) { D v[3], w = 0; int k = 0; for (int t = 0; t < 3; t++) { D W0 = S.hi[t] - S.lo[t], e = W0 > 0 ? (x.hi[t] - x.lo[t]) / W0 : 0; v[t] = x.ref > 0 || !(x.sm[0] + x.sm[1] + x.sm[2] > 0) ? e : O.crit == 4 ? x.sm[t] * pow(e, .25) : x.sm[t]; if (!(e > 0)) v[t] = -1; if (v[t] > w) { w = v[t]; k = t; } } return k; };
  while (!st.empty()) { b = st.back(); st.pop_back(); if (o.evals > (O8B ? O8B : O.bud) || b.dep > O.dep) { o.boxes = -1; memcpy(o.fl, b.lo, sizeof b.lo); memcpy(o.fh, b.hi, sizeof b.hi); fin(); return; }
    static thread_local Res ra, rc; D bz = 1e300; Bx p, q; bool pa = false, qa = false; int pE = 0, qE = 0; int bt = 0; Fl pF, qF; int pd = -2, qd = -2; char w[24]; w[0] = 0;
    int t0 = 0, t1 = 3; if (O.crit >= 3 || (b.fch && !(b.ref > 0))) { t0 = pick(b); t1 = t0 + 1; } D rw[3], rmx = 0; for (int t = 0; t < 3; t++) { D W0 = S.hi[t] - S.lo[t]; rw[t] = W0 > 0 ? (b.hi[t] - b.lo[t]) / W0 : 0; if (t == 0 && b.lo[0] > 0) rw[0] = std::max(rw[0], std::min(1., (b.hi[0] - b.lo[0]) / b.lo[0])); rmx = std::max(rmx, rw[t]); } if (O.bal > 0 && O.crit >= 3 && rw[t0] * exp2(O.bal) < rmx) { for (int t = 0; t < 3; t++) if (rw[t] == rmx) t0 = t; t1 = t0 + 1; } for (int t = t0; t < t1; t++) { if (O.bal > 0 && O.crit < 3 && rw[t] * exp2(O.bal) < rmx) continue; D m = cutp(b.lo[t], b.hi[t]); Bx x = b, y = b; x.hi[t] = y.lo[t] = m; Res a, c; run_box(S, L, x.lo, x.hi, a); run_box(S, L, y.lo, y.hi, c); o.evals += 2; D sa = cs(a), sc = cs(c), z = O.crit ? std::max(sa, sc) + .2 * std::min(sa, sc) : sa + sc; if (z < bz) { bz = z; p = x; q = y; pa = a.ok; qa = c.ok; pE = a.nE; qE = c.nE; memcpy(p.sm, a.sm, sizeof p.sm); memcpy(q.sm, c.sm, sizeof q.sm); p.ref = a.ref; q.ref = c.ref; p.fch = a.fch; q.fch = c.fch; bt = t; pF = a.F; qF = c.F; pd = a.ok ? a.dm : -2; qd = c.ok ? c.dm : -2; if (O.verb == 2 || O.uni || O.uk) { ra = a; rc = c; } snprintf(w, sizeof w, "%s", a.ok ? c.why : a.why); } if (a.ok && c.ok) break; }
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
// Price in seconds of the kernel : tube 1.22, box by the mass .085, box by the program .35. Three sizes of bud8 are tried, the cheapest tree is kept.
static D cost8(const Out &o) { D c = 0; for (auto &n : o.t) { if (n.tub) c += 1.22; if (n.ax < 0) c += n.dm >= 0 ? .085 : n.dm == -2 ? 1e6 : n.uk ? .5 : .35 + .25 * ((n.xr[0].kind == 1) + (n.xr[1].kind == 3) + (n.xr[2].kind == 3)); } return c; }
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
static void pfl(FILE *g, const Fl &F, const int *c) { fprintf(g, " %d%d%d%d%d.%d%d%d.%d%d%d%d.%d%d.%d,%d.%d%d.%d%d", F.u2, F.w3, F.u3, F.xx, F.yy, F.mu, F.la, F.y1, c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8], c[9], c[10], c[11]); if (c[12] || c[13] || c[14]) fprintf(g, ".%d%d%d", c[14], c[12], c[13]); if (c[15] >= 20000000) fprintf(g, ".G%02d", c[15] - 20000000); else if (c[15]) fprintf(g, ".L%07d", c[15] % 10000000); }
static void prunh(FILE *g, const Fl &F_, const RunH &h) { const Fl &F = h.hasF ? h.F : F_;   // tokens of one extra run, as after p
  pfl(g, F, h.fc); for (int z = 0; z < 4; z++) fprintf(g, " %.0f", h.hint[z] * S80);
  for (int q = 0; q < 6; q++) { if (h.lk[q] > 1 && h.lk[q] != 9) { fprintf(g, " ?%d", h.lk[q]); continue; } if (h.lk[q] == 1) { fprintf(g, " w %d", h.ldr[q]); continue; } const int sw_ = h.flt ? h.sw[q] : 0; if (h.flt && h.sg[q].size()) fprintf(g, " %c %d %d %d %d", h.lk[q] == 9 ? 'd' : 'f', sw_, h.lsp[q], h.lsq[q], (int)h.sg[q].size()); else fprintf(g, " s %d %d %d", h.lsp[q], h.lsq[q], (int)h.sg[q].size()); for (size_t z = 0; z < h.sg[q].size(); z++) { const Seg &x = h.sg[q][z]; fprintf(g, " %d %d %d %.0f", x.k, x.i, x.d, z + 1 == h.sg[q].size() ? 0. : (x.e - sw_) * 4096 + 1073741824); } } }
static void prunx(FILE *g, const Tn &n) { if (n.xr[0].kind == 1) { fprintf(g, " M"); prunh(g, n.F, n.xr[0]); } if (n.xr[1].kind >= 2 || n.xr[2].kind >= 2) for (int j = 1; j < 3; j++) { const RunH &h = n.xr[j]; if (h.kind == 2) fprintf(g, " b %d", (int)h.sr); else if (h.kind == 3) { fprintf(g, " r %d", (int)h.sr); prunh(g, n.F, h); } else if (h.kind == 4) fprintf(g, " n %d %d", h.dn / 1000, h.dn % 1000); else fprintf(g, " b? %d", h.kind); } }
// ---------- side9.inc, second version : THE CHEAPEST TREE FOR THE KERNEL. Prices, seconds: slope table .4 a side, tube .23, box by the mass .08 , phase rule .4 , one run of the program .8 packed, 3.8 floating , mirror run .6 of a run.
// At every node of the tree: the tube already there (the leaf's own, or a certified one above) | a certified tube here | two halves, whichever costs least (halves are tried when nothing closes or the tree found costs more than SPL9).
// First with the mass and phase rules alone, then with the program; every program box is offered to the mass rule once more, with halves and tubes of its own, as long as that is cheaper.
static const D P9T = .4, P9U = .23, P9M = .08, P9K = .4, P9P = .8, SPL9 = 2.2;
static bool flt9(const Tn &n) { return n.flt != 0; }      // floating box? (set after the patch_float)
static void fmode9(int m) { FMODE = m; }                           // 2: packed numbers where they hold, else floating | 1: packed only (set after patch_float)
static D leaf9(const Tn &n) { if (n.dm == 100) return .15; if (n.dm >= 0) return P9M; if (n.dm == -2) return 1e6; if (n.uk) return P9K; return (flt9(n) ? O.pq : P9P) * (1 + .6 * (n.xr[0].kind == 1) + (n.xr[1].kind == 3) + (n.xr[2].kind == 3)); }
static D cost9(const Out &o) { D c = 0; for (auto &n : o.t) { if (n.tub) c += P9U; if (n.ax < 0) c += leaf9(n); } return c; }
static thread_local long OE9 = 0;                    // evaluations spent on improvements (not counted against the budget for closing)
static thread_local int CAP9 = 0;                    // evaluations allowed to the improvement of one program box (0: O.bud)
static bool try9(const Side &s2, int bud, Out &q) { int b0 = O8B; O8B = std::max(1, bud); side_run(s2, q); O8B = b0; return q.boxes > 0; }
static void graft9(Out &o, int id, const Out &q, int j) { const Tn m = q.t[j]; const Tn a = o.t[id]; o.t[id] = m; if (!m.tub && a.tub) { o.t[id].tub = 1; memcpy(o.t[id].X, a.X, sizeof a.X); } if (m.ax >= 0) { Tn z = m; z.ax = -1; z.dm = -2; z.tub = 0; const int l = o.t.size(); o.t.push_back(z); o.t.push_back(z); o.t[id].l = l; o.t[id].r = l + 1; graft9(o, l, q, m.l); graft9(o, l + 1, q, m.r); } }
static D rec9(const Side &S, const T7 &T, Out &o, const D *lo, const D *hi, int bud, int dep, D lim, int &ev, const D *bX);
static void opt9(const Side &S, const T7 &T, Out &q, int id, const D *lo, const D *hi, const D *bX) {
  const int ax = q.t[id].ax; if (ax >= 0) { D a[3], b[3]; memcpy(a, hi, sizeof a); memcpy(b, lo, sizeof b); a[ax] = b[ax] = q.t[id].c; const int l = q.t[id].l, r = q.t[id].r; opt9(S, T, q, l, lo, a, bX); opt9(S, T, q, r, b, hi, bX); return; }
  if (q.t[id].dm != -1 || q.t[id].uk) return; const D c = leaf9(q.t[id]); const bool m0 = MO, o0 = OWN7; const D *x0 = XF7; const int c0 = CAP9; MO = true; CAP9 = std::min(160, (int)(c * 40)); int e = 0; Out z; const D v = rec9(S, T, z, lo, hi, c > 2 ? 24 : 8, 0, c, e, bX); MO = m0; CAP9 = c0; OWN7 = o0; XF7 = x0; q.evals += e; if (v < c) graft9(q, id, z, 0); }
static Tn node9(int ax, D c) { Tn z; memset(&z.F, 0, sizeof z.F); z.ax = ax; z.c = c; z.l = z.r = -1; z.dm = -2; return z; }
static D rec9(const Side &S, const T7 &T, Out &o, const D *lo, const D *hi, int bud, int dep, D lim, int &ev, const D *bX) {
  if (ev > (CAP9 ? CAP9 : O.bud) || !(lim > P9M)) return 1e300; Side s2 = S; memcpy(s2.lo, lo, sizeof s2.lo); memcpy(s2.hi, hi, sizeof s2.hi); D best = lim, ct = 0; bool have = false; int ax = -1;
  // each try twice if its tree holds a floating box: as it comes, and with the packed numbers alone; the cheaper one counts
  auto one = [&](int b, const D *X) { const D *u = X ? X : bX; for (int fm = 2; fm >= 1; fm--) { fmode9(fm); OWN7 = !u; XF7 = u; Out q; bool c = try9(s2, b, q); int e1 = q.evals; if (c && !MO) { q.evals = 0; opt9(S, T, q, 0, lo, hi, u); OE9 += q.evals; } OWN7 = false; XF7 = nullptr; fmode9(2); if (fm == 2) ev += e1; else OE9 += e1;
      if (fm == 2 && !q.t.empty() && q.t[0].ax >= 0) { ax = q.t[0].ax; ct = q.t[0].c; } bool fl = false; for (auto &n : q.t) if (n.ax < 0 && flt9(n)) fl = true; if (c) { D z = cost9(q) + (X ? P9U : 0); if (z < best) { if (X) { q.t[0].tub = 1; memcpy(q.t[0].X, X, sizeof q.t[0].X); } best = z; o = std::move(q); have = true; } } if (!fl || MO || O.pq < 1.5) break; } };
  one(std::min(bud, 60), nullptr);
  if (T.mok && best > P9U + P9M) { D X[6]; if (radii7(S, T, lo, hi, X)) one(bud, X); }
  if (dep < 24 && (!have || (best > SPL9 && ev < O.imp))) {
    if (ax < 0) { D w = 0; for (int t = 0; t < 3; t++) { D e = (hi[t] - lo[t]) / std::max(S.hi[t] - S.lo[t], 1e-300); if (e > w) { w = e; ax = t; } } if (ax < 0) return have ? best : 1e300; ct = cutp(lo[ax], hi[ax]); }
    const int a0 = ax; const D c0 = ct; D a[3], b[3]; memcpy(a, hi, sizeof a); memcpy(b, lo, sizeof b); a[a0] = b[a0] = c0; Out l, r; D c1 = rec9(S, T, l, lo, a, bud, dep + 1, best, ev, bX); if (c1 < best) { D c2 = rec9(S, T, r, b, hi, bud, dep + 1, best - c1, ev, bX);
      if (c1 + c2 < best) { best = c1 + c2; have = true; Out q; Tn z = node9(a0, c0); z.l = 1; z.r = 1 + (int)l.t.size(); q.t.reserve(1 + l.t.size() + r.t.size()); q.t.push_back(z); for (int k = 0; k < 2; k++) { const Out &s = k ? r : l; const int d = q.t.size(); for (auto n : s.t) { if (n.ax >= 0) { n.l += d; n.r += d; } q.t.push_back(n); } } q.boxes = 1; o = std::move(q); } } }
  return have ? best : 1e300; }
static void side_run9(const Side &S, Out &o) {
  auto T0 = std::chrono::steady_clock::now(); static thread_local T7 T; int ev = 0; D best = 1e300; char why[24] = ""; Out res; T.rho = 0; T.mok = false; TL7 = nullptr; OE9 = 0;
  OWN7 = true; MO = true; { Out q; if (try9(S, 60, q) && cost9(q) <= P9T + P9U + P9M) { best = cost9(q); res = std::move(q); } ev += q.evals; } OWN7 = false; MO = false;
  if (best > 1e299) { LeafS L; if (O.yown) leaf_init(S, L); else leaf_lite(S, L); leaf7(S, L, T); TL7 = &T; for (int st = 0; st < 2; st++) { MO = st == 0; const int fb = st ? std::min(O.bud, O.fea) : std::min(O.bud, O.mob); bool can = false; { Out f; if (!T.mok) OWN7 = true; can = try9(S, fb, f); OWN7 = false; ev += f.evals; if (!can && st) snprintf(why, sizeof why, "%s", T.mok ? f.why : T.why); }      // can the side close at all, a certificate on every box?
      if (can) for (int bud : {8, 40, 160}) { Out q; int e = 0; D c = rec9(S, T, q, S.lo, S.hi, bud, 0, best, e, nullptr); ev += e; if (c < best) { best = c; res = std::move(q); } if (best < P9U + 3 * P9M) break; }
      MO = false; if (best < 2 * P9P) break; } }
  MO = false; TL7 = nullptr; o = std::move(res); o.evals = ev + (int)OE9; o.maxd = 0; memset(o.f0, 0, sizeof o.f0); o.why[0] = 0; o.sc0 = 0; o.rho = T.rho; o.nE = 0; o.nT = 0; o.nM = 0; o.boxes = 0;
  if (best > 1e299) { o.boxes = -1; snprintf(o.why, sizeof o.why, "%s", why[0] ? why : "rec9"); if (o.t.empty()) o.t.push_back(node9(-1, 0)); }
  else { for (auto &n : o.t) { if (n.tub) o.nT++; if (n.ax < 0) { o.boxes++; if (n.dm >= 0) o.nM++; } } o.sc0 = best + (o.nT ? P9T : 0); o.td = "-";
    if (o.nT) { std::string s; char b[40]; for (int d = 0; d < 4; d++) { snprintf(b, sizeof b, "%d ", T.sh[d]); s += b; } for (int i = 0; i < 240; i++) { snprintf(b, sizeof b, "%lld ", T.n[i]); s += b; } s += "|"; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { snprintf(b, sizeof b, " %lld", T.Mi[i][k]); s += b; } o.td = s; if (O.yown) for (int i = 0; i < 72; i++) { snprintf(b, sizeof b, " %.0f", T.Yi[i]); o.ytxt += b; } } }
  o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); }
// preorder text: c <axis> <cut at 2^80> .. | m <flags> <direction 0..47> | p <flags> | x (open)
static bool pD(FILE *g, const Tn &n) {   // patch_dch_v1: text of a box of a chart with a common root; false: the program follows
  if (n.rd == 5) { fprintf(g, " o %d", n.hn); return true; } if (n.rd == 6) { fprintf(g, " j %d", n.hn); return true; } if (n.rd == 7) { fprintf(g, " v %d %.0f", n.hn, n.n0); return true; } if (n.rd == 8) { fprintf(g, " w %d", n.hn); return true; } if (n.rd == 9) { fprintf(g, " k %d %d %d %.0f", (int)n.en[0], (int)n.en[1], (int)n.en[2], n.en[3] * S80); for (int j = 0; j < 8; j++) fprintf(g, " %.0f", j < 5 ? ceil(n.en[4 + j] * S80) : floor(n.en[4 + j] * S80)); fprintf(g, " %d %.0f %d %d", (int)n.en[12], floor(n.en[13] * S80), (int)n.en[14], (int)n.en[15]); return true; }
  if (n.rd == 1) { fprintf(g, " %c %d%d%d%d%d.%d%d%d.%d%d", n.dm == 100 ? 'h' : 'm', n.F.u2, n.F.w3, n.F.u3, n.F.xx, n.F.yy, n.F.mu, n.F.la, n.F.y1, n.F.net, n.F.uU); if (n.dm != 100) fprintf(g, " %d", n.dm); fprintf(g, " r"); if (n.dm != 100) fprintf(g, " %d", n.d2); fprintf(g, " %.0f %.0f", n.kr * S80, n.ki * S80); return true; }
  fprintf(g, " R %d %.0f %.0f", n.hn, n.n0, n.n1); if (n.rd == 4) { fprintf(g, " z %d", n.dm); return true; } if (n.rd == 3) fprintf(g, " e 1"); return false; }
static void ptree(FILE *g, const Out &o, int i) { const Tn &n = o.t[i]; if (n.tub) { fprintf(g, " t"); for (int k = 0; k < 6; k++) fprintf(g, " %.0f", n.X[k] * 4503599627370496.); } if (n.ax >= 0) { fprintf(g, " c %d %.0f", n.ax, n.c * S80); ptree(g, o, n.l); ptree(g, o, n.r); return; }
  if (n.dm == -2) { fprintf(g, " x"); return; } if (n.rd && pD(g, n)) return; if (n.uk == 2) { fprintf(g, " v %d %d %d %d %d %d %d %d", n.om[0], n.om[1], n.om[2], n.om[3], n.om[4], n.om[5], n.reg / 10, n.reg % 10); return; } if (n.uk) { fprintf(g, " u %d %d %d %d %d %d %d", n.om[0], n.om[1], n.om[2], n.om[3], n.om[4], n.om[5], n.reg); return; } if (n.dm == 100) { fprintf(g, " h %d%d%d%d%d.%d%d%d.%d%d", n.F.u2, n.F.w3, n.F.u3, n.F.xx, n.F.yy, n.F.mu, n.F.la, n.F.y1, n.F.net, n.F.uU); return; } if (n.unit) fprintf(g, " e %d", n.unit); if (n.dm >= 0) { fprintf(g, " m %d%d%d%d%d.%d%d%d.%d%d %d", n.F.u2, n.F.w3, n.F.u3, n.F.xx, n.F.yy, n.F.mu, n.F.la, n.F.y1, n.F.net, n.F.uU, n.dm); return; }
  fprintf(g, n.flt ? " q" : " p"); pfl(g, n.F, n.fc); for (int z = 0; z < 4; z++) fprintf(g, " %.0f", n.hint[z] * S80);
  for (int q = 0; q < 6; q++) { if (n.lk[q] == 7 && n.er[q][1]) { const int *a_ = n.er[q]; const int s_ = a_[0]; fprintf(g, " E %d %d %d %d %d", s_, a_[1] - s_ * 4096, a_[2], a_[3], (int)n.sg[q].size()); for (size_t z = 0; z < n.sg[q].size(); z++) { const Seg &x = n.sg[q][z]; fprintf(g, " %d %d %d %.0f", x.k, x.i, x.d, z + 1 == n.sg[q].size() ? 0. : (x.e - s_) * 4096 + 1073741824); } continue; } if (n.lk[q] > 1 && n.lk[q] != 9) { fprintf(g, " ?%d", n.lk[q]); continue; } if (n.lk[q] == 1) { fprintf(g, " w %d", n.ldr[q]); continue; } const int sw_ = n.flt ? n.sw[q] : 0; if (n.flt && n.sg[q].size()) fprintf(g, " %c %d %d %d %d", n.lk[q] == 9 ? 'd' : 'f', sw_, n.lsp[q], n.lsq[q], (int)n.sg[q].size()); else fprintf(g, " s %d %d %d", n.lsp[q], n.lsq[q], (int)n.sg[q].size()); for (size_t z = 0; z < n.sg[q].size(); z++) { const Seg &x = n.sg[q][z]; fprintf(g, " %d %d %d %.0f", x.k, x.i, x.d, z + 1 == n.sg[q].size() ? 0. : (x.e - sw_) * 4096 + 1073741824); } } prunx(g, n); }
// ---------- patch_parts_v1: a leaf in parts (C14HD.PartV1), each with its own matrix, cubics, slope table and tubes
static std::string ptree_s(const Out &o) { char *b = nullptr; size_t n = 0; FILE *g = open_memstream(&b, &n); ptree(g, o, 0); fclose(g); std::string s(b, n); free(b); return s; }
static D quality(const Side &S) {      // largest certified radius at 27 tiny boxes of the part, in units of the leaf's tube
  static thread_local T7 T; LeafS L; if (O.yown) leaf_init(S, L); else leaf_lite(S, L); leaf7(S, L, T); if (!T.mok) return 1e6 + (std::isfinite(T.rho) ? std::min(T.rho, 1e6) : 1e6); D m = 0;
  for (int p = 0; p < 27; p++) { const int e[3] = {p % 3, p / 3 % 3, p / 9}; D lo[3], hi[3], R[6]; for (int t = 0; t < 3; t++) { D c = L.c[t] + (e[t] - 1) * .85 * L.h[t], w = L.h[t] * 1e-5; lo[t] = c - w; hi[t] = c + w; } if (!radii7(S, T, lo, hi, R)) return 1e5; for (int j = 0; j < 6; j++) m = std::max(m, R[j] / T.g[j]); } return m; }
static bool probe(const Side &S, int &ev, char *why) {
  static thread_local T7 T; LeafS L; if (O.yown) leaf_init(S, L); else leaf_lite(S, L); leaf7(S, L, T); if (!T.mok) { snprintf(why, 24, "%s", T.why); return false; } const T7 *old = TL7; TL7 = &T; bool ok = true; const bool ow = OWN7; const D *xf = XF7; OWN7 = false; XF7 = nullptr;
  static const int OR[27] = {13, 0, 2, 6, 8, 18, 20, 24, 26, 4, 10, 12, 14, 16, 22, 1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25};
  for (int p_ = 0; p_ < 27 && ok; p_++) { const int p = OR[p_], e[3] = {p % 3, p / 3 % 3, p / 9}; Side s2 = S; for (int t = 0; t < 3; t++) { D w = (S.hi[t] - S.lo[t]) * 1e-4; if (e[t] == 0) s2.hi[t] = S.lo[t] + w; else if (e[t] == 2) s2.lo[t] = S.hi[t] - w; else { D c = (S.lo[t] + S.hi[t]) / 2; s2.lo[t] = c - w / 2; s2.hi[t] = c + w / 2; } } Out q; if (!try9(s2, 12, q)) { ok = false; snprintf(why, 24, "%s", q.why); } ev += q.evals; }
  TL7 = old; OWN7 = ow; XF7 = xf; return ok; }
static bool partrec(const Side &S, int dep, Out &o, std::string &txt) {
  int ev_ = 0; char w_[24] = ""; const bool go = probe(S, ev_, w_); o.evals += ev_; if (!go) { memcpy(o.why, w_, sizeof o.why); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); }
  if (go) { Out q; side_run9(S, q); o.evals += q.evals; if (q.boxes > 0) { o.boxes += q.boxes; o.nM += q.nM; o.nT += q.nT; o.np++; o.rho = std::max(o.rho, q.rho); o.sc0 += q.sc0; o.maxd = std::max(o.maxd, dep); txt += q.nT ? " P" + q.ytxt + " " + q.td + ptree_s(q) : " O" + ptree_s(q); return true; } memcpy(o.why, q.why, sizeof o.why); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); }
  o.maxd = std::max(o.maxd, dep); if (dep >= O.pdep || o.evals > O.pbud) return false; D best = 1e300, ct = 0; int ax = -1;
  for (int t = 0; t < 3; t++) { if (!(S.hi[t] > S.lo[t])) continue; D m = std::floor((S.lo[t] + S.hi[t]) / 2 * S80 + .5) / S80; Side a = S, b = S; a.hi[t] = b.lo[t] = m; D z = std::max(quality(a), quality(b)); if (z < best) { best = z; ax = t; ct = m; } }
  if (ax < 0) return false; char b[80]; snprintf(b, sizeof b, " C %d %.0f", ax, ct * S80); txt += b; Side l = S, r = S; l.hi[ax] = r.lo[ax] = ct; return partrec(l, dep + 1, o, txt) && partrec(r, dep + 1, o, txt); }
static std::string td7(const T7 &T) { std::string s; char b[40]; for (int d = 0; d < 4; d++) { snprintf(b, sizeof b, "%d ", T.sh[d]); s += b; } for (int i = 0; i < 240; i++) { snprintf(b, sizeof b, "%lld ", T.n[i]); s += b; } s += "|"; for (int i = 0; i < 6; i++) for (int k = 0; k < 6; k++) { snprintf(b, sizeof b, " %lld", T.Mi[i][k]); s += b; } return s; }
static std::string y7(const T7 &T) { std::string s; char b[40]; for (int i = 0; i < 72; i++) { snprintf(b, sizeof b, " %.0f", T.Yi[i]); s += b; } return s; }
static void got(Out &o, const Out &q, int dep) { o.np++; o.maxd = std::max(o.maxd, dep); for (auto &n : q.t) if (n.ax < 0) { o.boxes++; if (n.dm >= 0) o.nM++; } }
static bool part2(const Side &S, int dep, Out &o, std::string &txt) {
  static thread_local T7 T; const T7 *old = TL7; bool ok = false; char w[24] = ""; auto stop = [&]() { memcpy(o.why, w, sizeof o.why); memcpy(o.fl, S.lo, sizeof o.fl); memcpy(o.fh, S.hi, sizeof o.fh); };
  { TL7 = nullptr; XF7 = nullptr; OWN7 = true; MO = true; Out q; ok = try9(S, 60, q); o.evals += q.evals; OWN7 = false; MO = false; if (ok) { got(o, q, dep); txt += " O" + ptree_s(q); TL7 = old; return true; } }
  LeafS L; leaf_init(S, L); leaf7(S, L, T); D X[6];
  if (!T.mok) snprintf(w, sizeof w, "%s", T.why); else if (!radii7(S, T, S.lo, S.hi, X)) snprintf(w, sizeof w, "radii");
  else { TL7 = &T; XF7 = X; static const int OR[27] = {13, 0, 2, 6, 8, 18, 20, 24, 26, 4, 10, 12, 14, 16, 22, 1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25}; ok = true;
    for (int p_ = 0; p_ < 27 && ok; p_++) { const int p = OR[p_], e[3] = {p % 3, p / 3 % 3, p / 9}; Side s2 = S; for (int t = 0; t < 3; t++) { D z = (S.hi[t] - S.lo[t]) * 1e-4; if (e[t] == 0) s2.hi[t] = S.lo[t] + z; else if (e[t] == 2) s2.lo[t] = S.hi[t] - z; else { D c = (S.lo[t] + S.hi[t]) / 2; s2.lo[t] = c - z / 2; s2.hi[t] = c + z / 2; } } Out q; if (!try9(s2, 12, q)) { ok = false; snprintf(w, sizeof w, "%s", q.why); } o.evals += q.evals; }
    if (ok) { Out q; ok = try9(S, O.fea, q); o.evals += q.evals; if (ok) { q.t[0].tub = 1; memcpy(q.t[0].X, X, sizeof X); o.nT++; got(o, q, dep); txt += " P" + y7(T) + " " + td7(T) + ptree_s(q); } else snprintf(w, sizeof w, "%s", q.why); }
    XF7 = nullptr; TL7 = old; if (ok) return true; }
  XF7 = nullptr; TL7 = old; stop(); o.maxd = std::max(o.maxd, dep); if (dep >= O.pdep || o.evals > O.pbud) return false; D best = 1e300, ct = 0; int ax = -1;
  for (int t = 0; t < 3; t++) { if (!(S.hi[t] > S.lo[t])) continue; D m = std::floor((S.lo[t] + S.hi[t]) / 2 * S80 + .5) / S80; Side a = S, b = S; a.hi[t] = b.lo[t] = m; D z = 0; for (const Side &h : {a, b}) { LeafS Lh; leaf_init(h, Lh); static thread_local T7 Th; leaf7(h, Lh, Th); D Xh[6]; if (!Th.mok) { z = std::max(z, 1e6 + (std::isfinite(Th.rho) ? std::min(Th.rho, 1e6) : 1e6)); continue; } if (!radii7(h, Th, h.lo, h.hi, Xh)) { z = std::max(z, 1e5); continue; } for (int j = 0; j < 6; j++) z = std::max(z, Xh[j] / Th.g[j]); } if (z < best) { best = z; ax = t; ct = m; } }
  if (ax < 0) return false; char b[80]; snprintf(b, sizeof b, " C %d %.0f", ax, ct * S80); txt += b; Side l = S, r = S; l.hi[ax] = r.lo[ax] = ct; return part2(l, dep + 1, o, txt) && part2(r, dep + 1, o, txt); }
// ---------- patch_join_v1
struct P3 { std::string txt; int ev = 0, boxes = 0, nM = 0, np = 0, nT = 0, maxd = 0; D cost = 0; char why[24] = ""; D fl[3], fh[3]; };
static int nlv3(const Out &q, int i) { return q.t[i].ax < 0 ? 1 : nlv3(q, q.t[i].l) + nlv3(q, q.t[i].r); }
static bool allm3(const Out &q, int i) { return q.t[i].ax < 0 ? q.t[i].dm >= 0 : allm3(q, q.t[i].l) && allm3(q, q.t[i].r); }
static D free3(const Out &q, int i) { return q.t[i].ax < 0 ? leaf9(q.t[i]) : free3(q, q.t[i].l) + free3(q, q.t[i].r); }
static void half3(const D *lo, const D *hi, int ax, D c, D *a, D *b) { memcpy(a, hi, 3 * sizeof(D)); memcpy(b, lo, 3 * sizeof(D)); a[ax] = b[ax] = c; }
static void add3(P3 &A, const Out &q, const T7 *T) { bool tub = false; for (auto &n : q.t) { if (n.tub) { tub = true; A.nT++; } if (n.ax < 0) { A.boxes++; if (n.dm >= 0) A.nM++; } } A.np++; A.cost += cost9(q) + (tub ? P9T : 0); if (tub) A.txt += " P" + y7(*T) + " " + td7(*T); else A.txt += " O"; A.txt += ptree_s(q); }
static bool rep3(const Side &S, const LeafS &L, Out &o, int i, const D *lo, const D *hi, int &ev) {
  if (o.t[i].ax >= 0) { D a[3], b[3]; half3(lo, hi, o.t[i].ax, o.t[i].c, a, b); const int l = o.t[i].l, r = o.t[i].r; return rep3(S, L, o, l, lo, a, ev) && rep3(S, L, o, r, b, hi, ev); }
  Res r; run_box(S, L, lo, hi, r); ev++; if (r.ok) { o.t[i].F = r.F; o.t[i].dm = r.dm; tnh(o.t[i], r); return true; }
  if (O.pfix <= 0) return false; Side s2 = S; memcpy(s2.lo, lo, sizeof s2.lo); memcpy(s2.hi, hi, sizeof s2.hi); Out q; const bool c = try9(s2, O.pfix, q); ev += q.evals; if (!c) return false; graft9(o, i, q, 0); return true; }
static bool place3(const Side &S, const LeafS &L, const T7 &T, Out &o, int i, const D *lo, const D *hi, int &ev) {
  D X[6]; if (radii7(S, T, lo, hi, X)) { Out c = o; XF7 = X; const bool ok = rep3(S, L, c, i, lo, hi, ev); XF7 = nullptr; if (ok) { o = std::move(c); o.t[i].tub = 1; memcpy(o.t[i].X, X, sizeof X); return true; } }
  if (o.t[i].ax < 0) { Out q; int e = 0; const D c = rec9(S, T, q, lo, hi, 60, 0, 1e300, e, nullptr); ev += e; if (!(c < 1e299)) return false; graft9(o, i, q, 0); return true; }
  D a[3], b[3]; half3(lo, hi, o.t[i].ax, o.t[i].c, a, b); const int l = o.t[i].l, r = o.t[i].r; return place3(S, L, T, o, l, lo, a, ev) && place3(S, L, T, o, r, b, hi, ev); }
static void optw3(const Side &S, const T7 &T, Out &q, int i, const D *lo, const D *hi, const D *bX) { D X[6]; if (q.t[i].tub) { memcpy(X, q.t[i].X, sizeof X); bX = X; }
  if (q.t[i].ax >= 0) { D a[3], b[3]; half3(lo, hi, q.t[i].ax, q.t[i].c, a, b); const int l = q.t[i].l, r = q.t[i].r; optw3(S, T, q, l, lo, a, bX); optw3(S, T, q, r, b, hi, bX); return; } opt9(S, T, q, i, lo, hi, bX); }
static bool part3(const Side &S, int dep, P3 &A);
static bool stop3(const Side &S, P3 &A, const char *w) { snprintf(A.why, sizeof A.why, "%s", w); memcpy(A.fl, S.lo, sizeof A.fl); memcpy(A.fh, S.hi, sizeof A.fh); return false; }
static bool halves3(const Side &S, int ax, D c, int dep, P3 &A) { char b[80]; snprintf(b, sizeof b, " C %d %.0f", ax, c * S80); A.txt += b; Side l = S, r = S; l.hi[ax] = r.lo[ax] = c; return part3(l, dep + 1, A) && part3(r, dep + 1, A); }
// the tree q (own polynomials for every box) closes the box of S from its node id on: one part here, or the two halves of the tree
static bool join3(const Side &S, const Out &q, int id, P3 &A, int dep) {
  A.maxd = std::max(A.maxd, dep); const int n = nlv3(q, id);
  if (allm3(q, id)) { Out z; OWN7 = true; MO = true; TL7 = nullptr; XF7 = nullptr; const bool c = try9(S, std::min(60, 4 * n + 10), z); OWN7 = false; MO = false; A.ev += z.evals; if (c && cost9(z) <= P9T + P9U + P9M * n) { add3(A, z, nullptr); return true; } }
  { std::unique_ptr<T7> T(new T7); LeafS L; leaf_init(S, L); leaf7(S, L, *T); if (T->mok) { TL7 = T.get(); L.t7 = T.get(); Out p; p.t.push_back(node9(-1, 0)); graft9(p, 0, q, id); int ev = 0; const bool ok = place3(S, L, *T, p, 0, S.lo, S.hi, ev); if (ok) { p.evals = 0; optw3(S, *T, p, 0, S.lo, S.hi, nullptr); ev += p.evals; } TL7 = nullptr; XF7 = nullptr; A.ev += ev;
      if (ok) { const D fr = free3(q, id), here = cost9(p); if (q.t[id].ax < 0 || here <= O.pacc * fr + P9U + .5 || A.ev > O.pbud) { add3(A, p, T.get()); return true; }
        P3 B; B.ev = A.ev; const int ax = q.t[id].ax; char b[80]; snprintf(b, sizeof b, " C %d %.0f", ax, q.t[id].c * S80); B.txt = b; Side l = S, r = S; l.hi[ax] = r.lo[ax] = q.t[id].c; const bool h = join3(l, q, q.t[id].l, B, dep + 1) && B.cost < here + P9T && join3(r, q, q.t[id].r, B, dep + 1) && B.cost < here + P9T; A.ev = B.ev;
        if (h) { A.txt += B.txt; A.boxes += B.boxes; A.nT += B.nT; A.nM += B.nM; A.np += B.np; A.cost += B.cost; A.maxd = std::max(A.maxd, B.maxd); } else add3(A, p, T.get()); return true; } } else snprintf(A.why, sizeof A.why, "p %s", T->why); }
  const int ax = q.t[id].ax; if (ax < 0) { if (dep >= O.pdep || A.ev > O.pbud) return stop3(S, A, A.why[0] ? A.why : "p box"); D w = 0; int k = -1; for (int t = 0; t < 3; t++) { const D e = (S.hi[t] - S.lo[t]) / std::max(1e-300, 2 * S.h[t]); if (e > w) { w = e; k = t; } } if (k < 0) return stop3(S, A, "p flat"); return halves3(S, k, cutp(S.lo[k], S.hi[k]), dep, A); }
  char b[80]; snprintf(b, sizeof b, " C %d %.0f", ax, q.t[id].c * S80); A.txt += b; Side l = S, r = S; l.hi[ax] = r.lo[ax] = q.t[id].c; return join3(l, q, q.t[id].l, A, dep + 1) && join3(r, q, q.t[id].r, A, dep + 1); }
static bool part3(const Side &S, int dep, P3 &A) {
  A.maxd = std::max(A.maxd, dep);
  { Out q; OWN7 = true; MO = true; TL7 = nullptr; XF7 = nullptr; const bool c = try9(S, 60, q); OWN7 = false; MO = false; A.ev += q.evals; if (c && cost9(q) <= P9T + P9U + P9M) { add3(A, q, nullptr); return true; } }
  int ax = -1; D ct = 0; char w[24] = ""; { LeafS L6; leaf_init(S, L6); if (L6.mok || dep >= 1) for (int st = O.mo6 > 0 ? 0 : 1; st < 2; st++) { Out q; T6P = true; MO = st == 0; const bool c = try9(S, st == 0 ? O.mo6 : std::max(1, std::min(O.fea, O.pbud - A.ev)), q); T6P = false; MO = false; A.ev += q.evals; if (c) return join3(S, q, 0, A, dep); snprintf(w, sizeof w, "%s", q.why); memcpy(A.fl, q.fl, sizeof A.fl); memcpy(A.fh, q.fh, sizeof A.fh); if (!q.t.empty() && q.t[0].ax >= 0) { ax = q.t[0].ax; ct = q.t[0].c; } } else snprintf(w, sizeof w, "slopes6"); }
  if (dep >= O.pdep || A.ev > O.pbud) { snprintf(A.why, sizeof A.why, "%s", w); return false; }
  if (ax < 0) { D best = 1e300, wb = -1; for (int t = 0; t < 3; t++) { if (!(S.hi[t] > S.lo[t])) continue; const D m = cutp(S.lo[t], S.hi[t]); Side a = S, b = S; a.hi[t] = b.lo[t] = m; LeafS la, lb; leaf_init(a, la); leaf_init(b, lb); const D z = std::max(specr(la), specr(lb)), wd = (S.hi[t] - S.lo[t]) / std::max(1e-300, 2 * S.h[t]); if (z < best * .999 || (z <= best * 1.001 && wd > wb)) { best = std::min(z, best); ax = t; ct = m; wb = wd; } } }
  if (ax < 0) return stop3(S, A, w); return halves3(S, ax, ct, dep, A); }
static bool side3(const Side &S, Out &o, std::string &txt) { P3 A; const bool ok = part3(S, 0, A); o.evals += A.ev; o.maxd = A.maxd; if (!ok) { snprintf(o.why, sizeof o.why, "%s", A.why[0] ? A.why : "parts"); memcpy(o.fl, A.fl, sizeof o.fl); memcpy(o.fh, A.fh, sizeof o.fh); return false; } o.boxes = A.boxes; o.nM = A.nM; o.nT = A.nT; o.np = A.np; o.sc0 = A.cost; txt = A.txt; return true; }
static void side_part(const Side &S, Out &o) { auto T0 = std::chrono::steady_clock::now(); o.boxes = o.evals = o.maxd = 0; o.sc0 = 0; o.why[0] = 0; o.nE = 0; memset(o.f0, 0, sizeof o.f0); std::string t; if (O.pp >= 2) { o.nM = o.np = o.nT = 0; } bool ok = O.pp == 3 ? side3(S, o, t) : O.pp == 2 ? part2(S, 0, o, t) : partrec(S, 0, o, t); if (ok) { o.ptxt = t; o.why[0] = 0; } else o.boxes = -1; if (o.t.empty()) o.t.push_back(node9(-1, 0)); o.us = std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now() - T0).count(); }
// ---------- input
static Dag rdag(std::istream &f, int no) { Dag d; int n; f >> n; d.n.resize(n); for (auto &x : d.n) { std::string o; f >> o; x.o = o[0]; x.a = x.b = 0; x.x = x.y = 0; if (x.o == 'c') f >> x.x >> x.y; else if (x.o == 'v' || x.o == 'n') f >> x.a; else f >> x.a >> x.b; } d.out.resize(no); for (auto &x : d.out) f >> x; return d; }
// ---------- check of the chart input: the five formulas of mu must agree at a solution (tiny box at the centre of the leaf box, exact start)
static int chk5(const std::vector<Side> &SS) {
  struct St { int n = 0, bad = 0, nonw = 0; D mx = 0; }; std::map<std::string, St> Z; int t0 = O.tube; O.tube = 6;
  for (const Side &S : SS) { St &z = Z[S.tag]; LeafS L; leaf_init(S, L); if (!L.nw) { z.nonw++; continue; } D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D c = (S.lo[t] + S.hi[t]) / 2, w = (S.hi[t] - S.lo[t]) * 1e-7; lo[t] = c - w; hi[t] = c + w; }
    Box B; box_init(B, lo, hi, S.c->eU); if (S.c->half) { D u0 = B.c[0]; G r = gsq(gpar(0), 1 / sqrt(u0), 0); B.eU = S.c->eU / 2; B.Up[1] = r; } G env[9]; TubeI I; tube(S, L, lo, hi, env, I);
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
// ---------- at the place where the search of an open side stops: which size of box closes there? k = smallest number of halvings of all three widths of the leaf box; 99: none up to 2^-44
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
int main(int ac, char **av) {
  for (int i = 4; i < ac; i++) { std::string a = av[i]; auto e = a.find('='); std::string k = a.substr(0, e); D v = atof(a.c_str() + e + 1);
#define OP(n) if (k == #n) O.n = v;
    OP(rsv) OP(lig)
    OP(fb2) OP(en4) OP(fcut) OP(rf) OP(hv) OP(mob) OP(r4n) OP(spl) OP(e1) OP(te) OP(lm) OP(pfix) OP(mo6) OP(pacc) OP(sw) OP(yown) OP(pp) OP(pdep) OP(pbud)
    OP(per) OP(nit) OP(mir) OP(r4) OP(eh) OP(ef) OP(rho) OP(rpx) OP(uni) OP(uk) OP(pq) OP(gv) OP(ukm) OP(flt) if (k == "lean" && v) { O.flt = 2; O.eps = 0; O.e2 = 0; O.tau1 = 0; O.rl = 0; O.laf = 0; O.mir = 4; O.r4 = 1; O.uk = 1; O.uni = 1; O.top = .85; O.prog = 4; O.crit = 1; } OP(tube) OP(bud) OP(m8) OP(own8) OP(fea) OP(imp) OP(dep) OP(rcp) OP(verb) OP(cap) OP(mar) OP(tree) OP(prog) OP(eps) OP(nd) OP(mass) OP(fw) OP(shift) OP(top) if (k == "fcm") FCM = v; if (k == "fmm") FMM = v; OP(ph1) OP(sc) OP(geo) OP(part) OP(crit) OP(mlf) OP(cutl) OP(tau1) OP(e2) OP(zr) OP(spv) OP(y1f) OP(bal) OP(r5f) OP(uel) OP(laf) OP(rl) OP(cc) }
  init3(); init_dir(); init7(); if (getenv("YFILE")) { std::ifstream f(getenv("YFILE")); std::string a, b; while (f >> a >> b) { std::array<D, 72> v; for (auto &x : v) f >> x; YM[a + " " + b] = v; } fprintf(stderr, "Y of %zu leaves\n", YM.size()); } std::map<std::string, Chart> CH;
  { std::ifstream f(av[1]); std::string w; while (f >> w) { Chart c; c.rt = w == "CHARTR"; c.z = c.rt || w == "CHARTZ"; if (c.z) ANYZ = true; if (!c.z && w != "CHART") { fprintf(stderr, "chart file: %s\n", w.c_str()); return 2; } f >> c.tag >> c.cls >> c.eU >> c.A0 >> c.nA >> c.wo >> c.kp >> c.E0 >> c.nE >> c.S0 >> c.S1 >> c.nS >> c.D1 >> c.D2 >> c.D3; if (c.z) for (int q = 0; q < 5; q++) f >> c.fz[q]; for (int z : {c.D1, c.D2, c.D3, c.A0, c.E0, c.S0}) if ((3 * z) % c.eU) c.half = true; c.P = rdag(f, c.rt ? 13 : c.z ? 12 : 7); c.F = rdag(f, 6); c.hvc = c.tag.find("_DBm_") != std::string::npos || c.tag.find("_DAm_") != std::string::npos; CH[c.tag] = c; } }
  static std::map<std::string, uk::Chart> UM; if (!ANYZ) uk::read_charts(av[1], UM); for (auto &c : CH) { const std::string &t = c.first; auto has = [&](const char *x) { return t.find(x) != std::string::npos; }; c.second.z3 = has("face_GZ3_") || has("face_MZ3_"); auto it = UM.find(t);
    if (it != UM.end() && !c.second.half && c.second.nE == 0 && c.second.nS == 0 && (has("face_M2_") || has("face_M2u2_") || has("face_M2u3_") || has("face_G2_") || has("face_G2n2_") || has("face_G2n3_"))) { c.second.ukp = &it->second; c.second.ukc = 2; }
    if (it != UM.end() && !c.second.half && (has("face_G3_") || has("face_GZ_") || has("face_GZ1_") || has("face_GZ3_"))) { c.second.ukp = &it->second; c.second.ukr = has("face_GZ3_") || has("face_GZ1_"); } }
  std::vector<Side> SS; { std::ifstream f(av[2]); std::string ln; while (std::getline(f, ln)) { std::istringstream g(ln); Side s; std::string sd; g >> s.kt >> s.tag >> sd >> s.leaf; s.s = sd == "S" ? 1 : -1; auto rd = [&](D *p, int n) { for (int i = 0; i < n; i++) { std::string t; g >> t; p[i] = strtod(t.c_str(), 0) / S80; } };
      rd(s.pc, 3); rd(s.h, 3); rd(s.cR, 6); rd(s.cI, 6); rd(s.rR, 6); rd(s.rI, 6); rd(&s.V[0][0], 36); rd(s.lo, 3); rd(s.hi, 3); if (!g) continue; auto it = CH.find(s.tag); if (it == CH.end()) continue; s.c = &it->second; SS.push_back(s); } }
  int n = SS.size(); std::vector<Out> R(n); PER = O.per; MLF = O.mlf; ZR0 = O.zr; SPV = O.spv; Y1F = O.y1f; R5F = O.r5f; UEL = O.uel; LAF = O.laf; if (O.verb == 7) { LFC = stdout; LAF = 2; } if (O.verb == 8 || O.verb == 7) { O.mass = 0; R5C = stdout; for (int i = 0; i < n; i += std::max(1, n / 40)) { const Side &s = SS[i]; LeafS L; leaf_init(s, L); D l[3], h[3]; for (int k = 0; k < 3; k++) { D c = (s.lo[k] + s.hi[k]) / 2, w = (s.hi[k] - s.lo[k]) * 1e-7; l[k] = c - w; h[k] = c + w; } MLS = log2((l[0] + h[0]) / 2) / s.c->eU; MLR = log2((l[1] + h[1]) / 2); printf("%s: ", s.tag.c_str()); Res r; run_box(s, L, l, h, r); printf("\n"); } return 0; }
  if (O.verb == 5) return chk5(SS);
  if (O.verb == 6) return chk6(SS);
  if (O.verb == 7) return chk7(SS);
  if (O.verb == 9) { for (const Side &S : SS) { LeafS L; leaf_init(S, L); for (int k : {0, 3, 6}) { D lo[3], hi[3]; for (int t = 0; t < 3; t++) { D c = (S.lo[t] + S.hi[t]) / 2, w = (S.hi[t] - S.lo[t]) / 2 * pow(2., -k); lo[t] = c - w; hi[t] = c + w; } if (S.hi[2] >= 1) { D w = (S.hi[2] - S.lo[2]) * pow(2., -k); hi[2] = 1; lo[2] = 1 - w; } printf("## %s %s %d  box / 2^%d\n", S.kt.c_str(), S.s > 0 ? "S" : "N", S.leaf, k); DBG = stdout; Res r; run_box(S, L, lo, hi, r); DBG = nullptr; printf("   ok %d why %s open %d\n", (int)r.ok, r.why, r.nopen); } } return 0; }
#pragma omp parallel for schedule(dynamic, 1)
  for (int i = 0; i < n; i++) if (O.tube == 7) { if (O.pp) side_part(SS[i], R[i]); else if (O.m8 == 2) side_run9(SS[i], R[i]); else if (O.m8) side_run8(SS[i], R[i]); else side_run7(SS[i], R[i]); } else side_runP(SS[i], R[i]);
  FILE *g = fopen(av[3], "w"); long nc = 0, nb = 0, ne = 0, nm = 0, nall = 0; D us = 0;
  for (int i = 0; i < n; i++) { const Out &o = R[i]; const Side &s = SS[i]; fprintf(g, "%s\t%s\t%s\t%d\t%d\t%d\t%d\t%s\t%.3g %.3g %.3g\t%.3g %.3g %.3g\t%.0f\t%.2f\t%d%d%d%d%d.%d%d%d.%d%d", s.kt.c_str(), s.tag.c_str(), s.s > 0 ? "S" : "N", s.leaf, o.boxes, o.evals, o.maxd, o.why[0] ? o.why : "-", s.lo[0], s.lo[1], s.lo[2], s.hi[0], s.hi[1], s.hi[2], o.us, o.sc0, o.f0[0], o.f0[1], o.f0[2], o.f0[3], o.f0[4], o.f0[5], o.f0[6], o.f0[7], o.f0[8], o.f0[9]);
    if (O.verb == 4) for (auto &b : o.bx) fprintf(g, "\t%.17g %.17g %.17g %.17g %.17g %.17g", b[0], b[1], b[2], b[3], b[4], b[5]); fprintf(g, "\tM=%d", o.nM); if (O.tube == 7) fprintf(g, "\tT=%d,%.3f", o.nT, o.rho); if (o.boxes < 0) fprintf(g, "\tS=%.17g %.17g %.17g %.17g %.17g %.17g", o.fl[0], o.fl[1], o.fl[2], o.fh[0], o.fh[1], o.fh[2]); if (O.pp) fprintf(g, "\tP=%d\t%s", o.np, o.ptxt.empty() ? "x" : o.ptxt.c_str()); else if (O.verb == 2) { fprintf(g, "\t"); ptree(g, o, 0); if (O.tube == 7) fprintf(g, "\t%s", o.td.c_str()); } fprintf(g, "\n"); if (o.boxes > 0) { nc++; nb += o.boxes; nm += o.nM; if (o.nM == o.boxes) nall++; } ne += o.evals; us += o.us; }
  if (O.verb == 3) { DBG = stdout; int m = 0; for (int i = 0; i < n && m < abs(O.nd); i++) if (R[i].boxes < 0 && (O.fw != 1 || !strcmp(R[i].why, "mass"))) { m++; const Side &s = SS[i]; printf("## %s %s %d %s\n", s.tag.c_str(), s.s > 0 ? "S" : "N", s.leaf, R[i].why); LeafS L; leaf_init(s, L); Res r; D l[3], h[3]; for (int t = 0; t < 3; t++) { l[t] = R[i].fl[t]; h[t] = R[i].fh[t]; if (O.nd < 0) { D c = (l[t] + h[t]) / 2, w = (h[t] - l[t]) * 1e-7; l[t] = c - w; h[t] = c + w; } } run_box(s, L, l, h, r); } DBG = nullptr; }
  printf("runs: mirror (mir=%d) boxes %ld covered %ld refused %ld | further choices (r4=%d) boxes %ld, big %ld, run %ld (covered %ld, refused %ld), undecided %ld\n", O.mir, (long)RNMB, (long)RNMOK, (long)RNMF, O.r4, (long)RN4B, (long)RN4G, (long)RN4R, (long)RN4OK, (long)RN4F, (long)RN4U);
  if (ANYZ) printf("readings of the root charts: direct (mass, energy) %ld, without the root %ld, mass rule for rho %ld, program through the mass %ld, with bodies 1 and 3 exchanged %ld, relative test %ld, heavy body 5 %ld, exact mass %ld, energy with relation %ld\n", (long)NDC[1], (long)NDC[5], (long)NDC[4], (long)NDC[2], (long)NDC[3], (long)NDC[6], (long)NDC[7], (long)NDC[8], (long)NDC[9]);
  if (O.flt) printf("runs that close: inside the range %ld, floating %ld (certificates refused for their spread %ld, largest spread %d)\n", (long)NFLP, (long)NFLQ, (long)NFLS, (int)MXSPR);
  printf("box rules: unit d15 %ld, d35 %ld, d25 %ld, phase rule %ld, program with body 5 eliminated %ld, energy test %ld\n", (long)NU[0], (long)NU[1], (long)NU[2], (long)NUK, (long)NGV, (long)NEH);
  printf("labels closed by the cover with shifted weights %ld, by rule W %ld; rule T %ld, rule E %ld, cubed %ld, rule L %ld, relation C %ld; leaves in parts %ld, parts %ld\n", NSH, NPH, NT1, NE2, NE3, NRL, NCC, NLP, NPA); fclose(g); printf("further choices closed without division %ld, labels by rule E %ld\n", (long)NR4N, (long)NEc); printf("sides %d closed %ld (by the mass alone %ld) boxes %ld, of them by the mass %ld (%.2f per closed side, without mass boxes %.2f) evaluations %ld  time per side %.1f ms, per evaluation %.1f us\n", n, nc, nall, nb, nm, nc ? (D)nb / nc : 0., nc ? (D)(nb - nm) / nc : 0., ne, us / 1000 / n, us / ne); return 0;
}
