// series.cpp: the two series blocks and the radii of a pair certificate, computed again from its box and a start value near one root.
//
// A certificate shows that a system of 11 equations in 11 unknowns (program systems/<form>.txt) has exactly one solution near a centre X(p) for every p in a box of three parameters.
// X = the centre, 11 polynomials of degree cD in the scaled parameters; Y = an approximate inverse of the matrix of derivatives, 121 polynomials of degree yD; both rounded to SX and SY bits below 2^-S.
// Newton's method in double precision finds the root at the middle of the box; everything after that is integer arithmetic at 2^-S, operation by operation that of the Lean library.
// The few last digits that depend on the double precision start are repaired by the stored corrections; the radii follow from the repaired blocks.
//
// input, one certificate a line:   form S W SX SY gR gM cD yD  pc(3) h(3)  start  want  n  (position value) x n
//   start = "P d": the root of the d-th certificate before this one;   "E m e .." (22 pairs): the values m * 2^e, real and imaginary parts in turn
//   want  = 0: only the root (later lines start from it);  1: write "OK", 22 lists of X, 242 lists of Y, 22 radii;  2: the same without corrections and radii, and the root
//   position = place in the list of all coefficients (X first, then Y; every polynomial with all monomials up to its degree), behind them the 22 radii
// a line "R" forgets the roots (a new pair begins)
#include <sys/mman.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
static const int NU = 11, NP = 3, MD = 12, NMX = 455; static int SH = 64, SX = 20, SY = 30, WB = 160; static double SHD = 18446744073709551616., GL = 7.3e47;
static void setkit(int s, int w, int sx, int sy) { SH = s; WB = w; SX = sx; SY = sy; SHD = pow(2., s); GL = 7.3e47 * pow(2., w - 160); }
static int NM_[MD + 2], mon[NMX][3], dgm[NMX]; static uint16_t tab_[NMX][NMX]; static bool bad_;     // bad_: a guard of the kernel would fail
static char *AR; static size_t AP = 0; static const size_t AC = (size_t)3 << 30;
template <class T> static T *al(size_t n) { AP = (AP + 15) & ~(size_t)15; T *p = (T *)(AR + AP); AP += n * sizeof(T); if (AP > AC) { fprintf(stderr, "ARENA FULL\n"); exit(9); } return p; }
static void init() {
  int k = 0;
  for (int d = 0; d <= MD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { mon[k][0] = d - i; mon[k][1] = i - j; mon[k][2] = j; dgm[k] = d; k++; } NM_[d] = k; } NM_[MD + 1] = k;
  static int ix[MD + 1][MD + 1][MD + 1]; for (int i = 0; i < k; i++) ix[mon[i][0]][mon[i][1]][mon[i][2]] = i;
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) tab_[i][j] = dgm[i] + dgm[j] <= MD ? ix[mon[i][0] + mon[j][0]][mon[i][1] + mon[j][1]][mon[i][2] + mon[j][2]] : 0;
}
static inline int nm(int d) { return NM_[d]; }
struct PM { i128 *c; int d; u128 e; double bd; u128 *dg; };                                            // coefficients up to degree d, error e (integers at 2^64), bound of the coefficient sum
struct CT { PM r, i; };
static inline u128 ab(i128 x) { return x < 0 ? -(u128)x : (u128)x; }
static void gd(double b) { if (!(b < GL)) bad_ = true; }          // a guard of the kernel: every sum stays below 2^(W-1)
static PM zero() { PM p; p.c = al<i128>(1); p.c[0] = 0; p.d = 0; p.e = 0; p.bd = 0; p.dg = nullptr; return p; }
static CT czero() { CT z; z.r = zero(); z.i = zero(); return z; }
static u128 *norms(PM &x) { if (!x.dg) { x.dg = al<u128>(MD + 1); for (int d = 0; d <= MD; d++) x.dg[d] = 0; for (int i = 0, n = nm(x.d); i < n; i++) x.dg[dgm[i]] += ab(x.c[i]); } return x.dg; }
static u128 n1(PM &x) { u128 *g = norms(x), s = 0; for (int d = 0; d <= x.d; d++) s += g[d]; return s; }
static PM pconst(i128 v) { PM p = zero(); p.c[0] = v; p.bd = fabs((double)v); gd(p.bd); return p; }
static PM plin(i128 c, i128 h, int ax) { PM p; p.d = 1; p.c = al<i128>(4); p.c[0] = c; for (int i = 1; i < 4; i++) p.c[i] = mon[i][ax] == 1 ? h : 0; p.e = 0; p.bd = fabs((double)c) + fabs((double)h); p.dg = nullptr; gd(p.bd); return p; }
static PM padd(const PM &x, const PM &y, int sg) {
  PM p; p.d = max(x.d, y.d); int n = nm(p.d), a = nm(x.d), b = nm(y.d); p.c = al<i128>(n); p.dg = nullptr;
  for (int i = 0; i < n; i++) p.c[i] = (i < a ? x.c[i] : 0) + (i < b ? (sg > 0 ? y.c[i] : -y.c[i]) : 0);
  p.e = x.e + y.e; p.bd = x.bd + y.bd; gd(p.bd); return p; }
static PM pneg(const PM &x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = -x.c[i]; return p; }
static PM pscale(i64 k, const PM &x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = x.c[i] * k; p.e = x.e * (u128)llabs(k); p.bd = x.bd * fabs((double)k); p.dg = nullptr; gd(p.bd); return p; }
static CT cadd(const CT &x, const CT &y) { return {padd(x.r, y.r, 1), padd(x.i, y.i, 1)}; }
static CT csub(const CT &x, const CT &y) { return {padd(x.r, y.r, -1), padd(x.i, y.i, -1)}; }
static CT cneg(const CT &x) { return {pneg(x.r), pneg(x.i)}; }
static CT ckmul(const CT &x, i64 kr, i64 ki) {
  if (ki == 0) return {pscale(kr, x.r), pscale(kr, x.i)};
  if (kr == 0) return {pneg(pscale(ki, x.i)), pscale(ki, x.r)};
  return {padd(pscale(kr, x.r), pscale(ki, x.i), -1), padd(pscale(kr, x.i), pscale(ki, x.r), 1)}; }
static CT ccst(i64 kr, i64 ki) { return {pconst((i128)kr << SH), pconst((i128)ki << SH)}; }
static u128 lo_[NMX]; static i128 mi_[NMX], hi_[NMX];
static void conv(int D, const i128 *a, int da, const i128 *b, int db, i128 *o, int dr) {
  int n = nm(dr); for (int i = 0; i < n; i++) lo_[i] = 0, mi_[i] = hi_[i] = 0;
  static u64 b0[NMX]; static i64 b1[NMX]; int nb = nm(db); for (int i = 0; i < nb; i++) { b0[i] = (u64)b[i]; b1[i] = (i64)(b[i] >> 64); }
  for (int u = 0, na = nm(da); u < na; u++) { if (a[u] == 0) continue; int du = dgm[u]; if (du > D) break; u64 a0 = (u64)a[u]; i64 a1 = (i64)(a[u] >> 64); int vm = nm(min(db, D - du)); const uint16_t *tb = tab_[u];
    for (int v = 0; v < vm; v++) { int t = tb[v]; u128 p = (u128)a0 * b0[v]; u128 l = lo_[t] + p; hi_[t] += (i128)a1 * b1[v] + (l < p); lo_[t] = l; mi_[t] += (i128)a1 * (i128)b0[v] + (i128)a0 * (i128)b1[v]; } }
  for (int i = 0; i < n; i++) { u128 ml = (u128)(u64)mi_[i] << 64, L = lo_[i] + ml; i128 H = hi_[i] + (mi_[i] >> 64) + (L < ml ? 1 : 0); o[i] = (i128)((u128)H << (128 - SH)) + (i128)(L >> SH); } }
struct Acc { u128 lo = 0, mi = 0, hi = 0; void add(u128 a, u128 b) { if (!a || !b) return; u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 p = (u128)a0 * b0; lo += p; hi += (lo < p); u128 q = (u128)a1 * b0, r = (u128)a0 * b1; mi += q; mi += r; hi += (u128)a1 * b1; }
  u128 low() { return lo + ((u128)(u64)mi << 64); } u128 fl() { u128 ml = (u128)(u64)mi << 64, L = lo + ml; return ((hi + (mi >> 64) + (L < ml ? 1 : 0)) << (128 - SH)) + (L >> SH); } u128 ceil() { return fl() + ((low() & (((u128)1 << SH) - 1)) ? 1 : 0); } };
static PM mk(i128 *c, int d, u128 e) { PM p; p.c = c; while (d > 0) { bool z = true; for (int i = nm(d - 1); i < nm(d) && z; i++) z = c[i] == 0; if (!z) break; d--; } p.d = d; p.e = e; p.dg = nullptr; u128 s = n1(p); p.bd = (double)s; return p; }
static void hiB(Acc &A, int D, PM &x, PM &y) { u128 *gx = norms(x), *gy = norms(y); u128 tail = 0; int m = y.d; for (int i = max(0, D - y.d); i < D; i++) { /* nDeg(x, i + 1) nTail(y, D - i) */ int from = D - i; tail = 0; for (int d = from; d <= y.d; d++) tail += gy[d]; if (i + 1 <= x.d) A.add(gx[i + 1], tail); } (void)m; }
static CT cmul(int D, CT &x, CT &y, bool ser) {
  PM &a = x.r, &b = x.i, &c = y.r, &d = y.i; gd(2 * ((a.bd + b.bd) * (c.bd + d.bd)));
  static i128 s1[NMX], s2[NMX], s3[NMX], k1[NMX], k2[NMX], k3[NMX]; int dx = max(a.d, b.d), dy = max(c.d, d.d), dr = min(D, dx + dy), n = nm(dr);
  for (int i = 0, m = nm(dx), p = nm(a.d), q = nm(b.d); i < m; i++) s1[i] = (i < p ? a.c[i] : 0) + (i < q ? b.c[i] : 0);
  for (int i = 0, m = nm(dy), p = nm(c.d), q = nm(d.d); i < m; i++) { i128 u = i < p ? c.c[i] : 0, v = i < q ? d.c[i] : 0; s2[i] = u + v; s3[i] = v - u; }
  conv(D, c.c, c.d, s1, dx, k1, dr); conv(D, b.c, b.d, s2, dy, k2, dr); conv(D, a.c, a.d, s3, dy, k3, dr);
  i128 *re = al<i128>(n), *im = al<i128>(n); for (int i = 0; i < n; i++) { re[i] = k1[i] - k2[i]; im[i] = k1[i] + k3[i]; }
  u128 er = 0, ei = 0;
  if (!ser) { u128 na = n1(a), nb = n1(b), nc = n1(c), nd = n1(d); Acc R, I; R.add(na, c.e); R.add(nc, a.e); R.add(nb, d.e); R.add(nd, b.e); R.add(a.e, c.e); R.add(b.e, d.e); hiB(R, D, a, c); hiB(R, D, b, d);
    I.add(na, d.e); I.add(nd, a.e); I.add(nb, c.e); I.add(nc, b.e); I.add(a.e, d.e); I.add(b.e, c.e); hiB(I, D, a, d); hiB(I, D, b, c); er = R.ceil() + 2 * nm(D); ei = I.ceil() + 2 * nm(D);
    if ((double)er > 1e36 || (double)ei > 1e36) bad_ = true; }
  return {mk(re, dr, er), mk(im, dr, ei)}; }
static PM pcast(int Dd, PM &x) { PM p = x; if (x.d <= Dd) return p; u128 *g = norms(x), s = 0; for (int d = Dd + 1; d <= x.d; d++) s += g[d]; p.d = Dd; p.e = x.e + s; p.dg = nullptr; return p; }   // coefficients = prefix; bd kept
static CT ccast(int Dd, CT &x) { return {pcast(Dd, x.r), pcast(Dd, x.i)}; }
static CT csan(CT x) { x.r = mk(x.r.c, x.r.d, 0); x.i = mk(x.i.c, x.i.d, 0); return x; }
static CT cerr_(CT x, u128 er, u128 ei) { x.r.e += er; x.i.e += ei; return x; }
static u128 mag1(PM &x) { return n1(x) + x.e; }
struct Ins { char t; int a, b, c; }; static vector<Ins> PR; static int OU[NU];          // the system: v = variable, c = constant, a s m n k = sum, difference, product, negative, multiple; OU = the 11 rows
static void rdprog(const char *f) { FILE *h = fopen(f, "r"); if (!h) { fprintf(stderr, "no program\n"); exit(2); } int n; if (fscanf(h, "%d", &n) != 1) exit(2); for (int i = 0; i < n; i++) { Ins x; x.a = x.b = x.c = 0; if (fscanf(h, " %c %d %d %d", &x.t, &x.a, &x.b, &x.c) != 4) exit(2); PR.push_back(x); } for (int i = 0; i < NU; i++) if (fscanf(h, "%d", OU + i) != 1) exit(2); fclose(h); }
static void values(int D, vector<CT> &env, bool ser, vector<CT> &V) { V.clear(); V.reserve(PR.size()); for (auto &x : PR) { switch (x.t) { case 'v': V.push_back(env[x.a]); break; case 'c': V.push_back(ccst(x.a, x.b)); break; case 'a': V.push_back(cadd(V[x.a], V[x.b])); break; case 's': V.push_back(csub(V[x.a], V[x.b])); break;
      case 'm': V.push_back(cmul(D, V[x.a], V[x.b], ser)); break; case 'n': V.push_back(cneg(V[x.a])); break; case 'k': V.push_back(ckmul(V[x.a], x.b, x.c)); break; default: exit(3); } } }
struct SL { CT v; array<CT, NU> s; array<char, NU> h; };
static void slopes(int D, vector<CT> &env, bool ser, vector<SL> &V) { V.clear(); V.resize(PR.size()); for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; SL &r = V[q]; r.h.fill(0);
    if (x.t == 'v') { r.v = env[x.a]; if (x.a >= NP) { r.h[x.a - NP] = 1; r.s[x.a - NP] = ccst(1, 0); } }
    else if (x.t == 'c') r.v = ccst(x.a, x.b);
    else if (x.t == 'a' || x.t == 's') { SL &a = V[x.a], &b = V[x.b]; bool ad = x.t == 'a'; r.v = ad ? cadd(a.v, b.v) : csub(a.v, b.v); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) r.s[j] = ad ? cadd(a.s[j], b.s[j]) : csub(a.s[j], b.s[j]); else if (a.h[j]) r.s[j] = a.s[j]; else if (b.h[j]) r.s[j] = ad ? b.s[j] : cneg(b.s[j]); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'm') { SL &a = V[x.a], &b = V[x.b]; r.v = cmul(D, a.v, b.v, ser); for (int j = 0; j < NU; j++) { if (a.h[j] && b.h[j]) { CT p = cmul(D, a.v, b.s[j], ser), w = cmul(D, a.s[j], b.v, ser); r.s[j] = cadd(p, w); } else if (b.h[j]) r.s[j] = cmul(D, a.v, b.s[j], ser); else if (a.h[j]) r.s[j] = cmul(D, a.s[j], b.v, ser); r.h[j] = a.h[j] | b.h[j]; } }
    else if (x.t == 'n') { SL &a = V[x.a]; r.v = cneg(a.v); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = cneg(a.s[j]); }
    else { SL &a = V[x.a]; r.v = ckmul(a.v, x.b, x.c); r.h = a.h; for (int j = 0; j < NU; j++) if (a.h[j]) r.s[j] = ckmul(a.s[j], x.b, x.c); } } }
// ---------------- double precision ----------------
// written out in + - * / and sqrt and compiled without fused operations: every machine with IEEE arithmetic gets the same bits
struct Z { double r, i; };
static inline Z operator+(Z a, Z b) { return {a.r + b.r, a.i + b.i}; }
static inline Z operator-(Z a, Z b) { return {a.r - b.r, a.i - b.i}; }
static inline Z operator-(Z a) { return {-a.r, -a.i}; }
static inline Z operator*(Z a, Z b) { double x = a.r * b.r, y = a.i * b.i, u = a.r * b.i, v = a.i * b.r; return {x - y, u + v}; }
static inline Z inverse(Z a) { double x = a.r * a.r, y = a.i * a.i, n = x + y; return {a.r / n, -a.i / n}; }
static inline double size(Z a) { double x = a.r * a.r, y = a.i * a.i; return sqrt(x + y); }
typedef array<Z, NU> VU; typedef array<VU, NU> MU;
// the 11 equations and their derivatives at one point
static void feval(const Z *env, VU &F, MU &J) { static vector<Z> V; static vector<VU> G; V.resize(PR.size()); G.resize(PR.size());
  for (size_t q = 0; q < PR.size(); q++) { auto &x = PR[q]; VU &g = G[q]; switch (x.t) {
      case 'v': V[q] = env[x.a]; for (int j = 0; j < NU; j++) g[j] = {x.a - NP == j ? 1. : 0., 0.}; break; case 'c': V[q] = {(double)x.a, (double)x.b}; g.fill({0., 0.}); break;
      case 'a': V[q] = V[x.a] + V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] + G[x.b][j]; break; case 's': V[q] = V[x.a] - V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] - G[x.b][j]; break;
      case 'm': V[q] = V[x.a] * V[x.b]; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * V[x.b] + V[x.a] * G[x.b][j]; break; case 'n': V[q] = -V[x.a]; for (int j = 0; j < NU; j++) g[j] = -G[x.a][j]; break;
      default: { Z k = {(double)x.b, (double)x.c}; V[q] = V[x.a] * k; for (int j = 0; j < NU; j++) g[j] = G[x.a][j] * k; } } }
  for (int i = 0; i < NU; i++) { F[i] = V[OU[i]]; J[i] = G[OU[i]]; } }
// B = the inverse of A
static bool inv(MU A, MU &B) { for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) B[i][j] = {i == j ? 1. : 0., 0.};
  for (int c = 0; c < NU; c++) { int p = c; for (int i = c; i < NU; i++) if (size(A[i][c]) > size(A[p][c])) p = i; if (size(A[p][c]) < 1e-100) return false; swap(A[c], A[p]); swap(B[c], B[p]); Z q = inverse(A[c][c]);
    for (int j = 0; j < NU; j++) A[c][j] = A[c][j] * q, B[c][j] = B[c][j] * q; for (int i = 0; i < NU; i++) if (i != c) { Z f = A[i][c]; if (f.r == 0. && f.i == 0.) continue; for (int j = 0; j < NU; j++) A[i][j] = A[i][j] - f * A[c][j], B[i][j] = B[i][j] - f * B[c][j]; } } return true; }
// Newton's method from y at the point p
static bool newt(const array<double, 3> &p, VU &y, int it = 30) { Z env[NP + NU]; double m = 1; for (int k = 0; k < it; k++) { for (int i = 0; i < 3; i++) env[i] = {p[i], 0.}; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) return false;
    double dm = 0, ym = 0; for (int i = 0; i < NU; i++) { Z d = {0., 0.}; for (int j = 0; j < NU; j++) d = d + Q[i][j] * F[j]; y[i] = y[i] - d; dm = max(dm, size(d)); ym = max(ym, size(y[i])); } m = dm / (1 + ym); if (!(m < 1e3)) return false; if (m < 1e-14) return true; } return m < 1e-10; }
static vector<CT> parEnv(const i128 *pc, const i128 *h) { vector<CT> e; for (int t = 0; t < 3; t++) { CT c; c.r = plin(pc[t], h[t], t); c.i = zero(); e.push_back(c); } return e; }
static CT rnd(CT &x, int D, int s) { CT o; const PM *q[2] = {&x.r, &x.i}; PM *w[2] = {&o.r, &o.i}; for (int k = 0; k < 2; k++) { int d = min(D, q[k]->d), n = nm(d); i128 *c = al<i128>(n); for (int i = 0; i < n; i++) c[i] = ((q[k]->c[i] + ((i128)1 << (s - 1))) >> s) << s; *w[k] = mk(c, d, 0); } return o; }
// a sum of 22 products as the search formed it: 20 terms with a rounding after the product, the last two fused; written out, so that the radii are the same on every machine
static inline double term(int j, double a, double b, double s) { if (j >= 20) return fma(a, b, s); double x = a * b; return x + s; }
static double perron(const vector<vector<double>> &B, vector<double> *vv = nullptr) { int n = 2 * NU; vector<double> v(n, 1.), w(n); double l = 0; for (int k = 0; k < 60; k++) { l = 0; for (int i = 0; i < n; i++) { double s = 1e-12; for (int j = 0; j < n; j++) s = term(j, B[i][j], v[j], s); w[i] = s; l = max(l, s); } for (int i = 0; i < n; i++) v[i] = w[i] / l; } if (vv) *vv = v; return l; }
static string st(i128 v) { if (v == 0) return "0"; bool n = v < 0; u128 u = ab(v); string s; while (u) { s += char('0' + (int)(u % 10)); u /= 10; } if (n) s += '-'; reverse(s.begin(), s.end()); return s; }
static i128 rd(const string &s) { i128 v = 0; bool n = false; for (char c : s) if (c == '-') n = true; else v = v * 10 + (c - '0'); return n ? -v : v; }
struct Sys { vector<Ins> p; int o[NU]; };
static void use(const string &dir, const string &form) { static map<string, Sys> M; static string now; if (form == now) return; if (!M.count(form)) { PR.clear(); rdprog((dir + "/" + form + ".txt").c_str()); Sys s; s.p = PR; copy(OU, OU + NU, s.o); M[form] = s; } const Sys &s = M[form]; PR = s.p; copy(s.o, s.o + NU, OU); now = form; }
struct Series { vector<CT> X; vector<vector<CT>> Y; };
// both blocks from the root y at the middle pc of the box; the rounding of the results is that of the certificate
static bool series(const i128 *pcI, const i128 *hI, int cD, int yD, const VU &y, Series &R) {
  Z env[NP + NU]; for (int i = 0; i < 3; i++) env[i] = {(double)pcI[i] / SHD, 0.}; for (int i = 0; i < NU; i++) env[NP + i] = y[i]; VU F; MU J, Q; feval(env, F, J); if (!inv(J, Q)) return false;
  auto fx = [&](Z z) { CT c; c.r = pconst(((i128)rint(z.r * 281474976710656.)) << (SH - 48)); c.i = pconst(((i128)rint(z.i * 281474976710656.)) << (SH - 48)); return c; };          // 48 binary places
  vector<CT> X(NU); vector<vector<CT>> Y0(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { X[i] = fx(y[i]); for (int j = 0; j < NU; j++) Y0[i][j] = fx(Q[i][j]); }
  vector<CT> V;          // the centre: X <- X - Y0 F(X), one degree more in every round
  for (int k = 0; k <= cD + 1; k++) { int D = k == 0 ? 0 : min(k, cD); vector<CT> e = parEnv(pcI, hI); if (D == 0) for (auto &c : e) c.r.d = 0; for (auto &x : X) e.push_back(x); values(D, e, true, V); vector<CT> N(NU);
    for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(D, Y0[a][j], V[OU[j]], true); ac = cadd(ac, p); } N[a] = csub(X[a], ac); } X = N; }
  vector<SL> SV; { vector<CT> e = parEnv(pcI, hI); for (auto &x : X) { CT c = ccast(yD, x); c.r.e = c.i.e = 0; c.r.dg = c.i.dg = nullptr; e.push_back(c); } slopes(yD, e, true, SV); }
  vector<vector<CT>> Y = Y0; int m = 0; vector<int> sch = {0, 0}; while (m < yD) { m = min(2 * m + 1, yD); sch.push_back(m); }          // the inverse: Y <- Y (2 - J Y), the degree doubles
  for (int D : sch) { vector<vector<CT>> Z(NU, vector<CT>(NU)), W = Z;
    for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { SL &s = SV[OU[i]]; if (!s.h[l]) continue; CT js = ccast(D, s.s[l]); js.r.e = js.i.e = 0; js.r.dg = js.i.dg = nullptr; CT p = cmul(D, js, Y[l][j], true); ac = cadd(ac, p); } Z[i][j] = csub(ccst(i == j ? 2 : 0, 0), ac); }
    for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { CT ac = czero(); for (int l = 0; l < NU; l++) { CT p = cmul(D, Y[i][l], Z[l][j], true); ac = cadd(ac, p); } W[i][j] = ac; } Y = W; }
  auto full = [&](CT c, int D, int s) { CT o; PM *q[2] = {&c.r, &c.i}, *w[2] = {&o.r, &o.i}; for (int k = 0; k < 2; k++) { int n = nm(D), a = nm(min(D, q[k]->d)); i128 *v = al<i128>(n); for (int i = 0; i < n; i++) v[i] = i < a ? (q[k]->c[i] + ((i128)1 << (s - 1))) >> s : 0; w[k]->c = v; w[k]->d = D; } return o; };          // rounded coefficients, all monomials
  R.X.resize(NU); R.Y.assign(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) { R.X[i] = full(X[i], cD, SX); for (int j = 0; j < NU; j++) R.Y[i][j] = full(Y[i][j], yD, SY); }
  return true; }
// the 22 radii of a certificate out of its exact series blocks: the smallest that the check accepts, a tenth of room, as the search found them; false = none
static bool radii(const i128 *pcI, const i128 *hI, int gR, int gM, vector<CT> &XR, vector<vector<CT>> &YR, vector<u128> &rad) {
  const double S64 = SHD; vector<CT> V, eR = parEnv(pcI, hI); for (auto &x : XR) eR.push_back(x); values(gR, eR, false, V); const int n = 2 * NU; vector<u128> A(n);
  for (int a = 0; a < NU; a++) { CT ac = czero(); for (int j = 0; j < NU; j++) { CT p = cmul(gR, YR[a][j], V[OU[j]], false); ac = cadd(ac, p); } A[a] = mag1(ac.r); A[a + NU] = mag1(ac.i); }
  vector<vector<CT>> YM(NU, vector<CT>(NU)); for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) YM[i][j] = ccast(gM, YR[i][j]);
  vector<vector<u128>> B(n, vector<u128>(n)); vector<vector<double>> Bf(n, vector<double>(n)); size_t A1 = AP; vector<SL> SV;
  auto slope = [&](const vector<u128> &rad) { AP = A1; vector<CT> e = parEnv(pcI, hI); for (int j = 0; j < NU; j++) e.push_back(cerr_(ccast(gM, XR[j]), rad[j], rad[j + NU])); slopes(gM, e, false, SV);
    for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { CT ac = ccst(a == b ? 1 : 0, 0); for (int j = 0; j < NU; j++) { SL &s = SV[OU[j]]; if (!s.h[b]) continue; CT p = cmul(gM, YM[a][j], s.s[b], false); ac = csub(ac, p); } u128 r = mag1(ac.r), i = mag1(ac.i); B[a][b] = B[a + NU][b + NU] = r; B[a][b + NU] = B[a + NU][b] = i; } for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) Bf[a][b] = (double)B[a][b] / S64; };
  slope(vector<u128>(n, (u128)1 << (SH - 40))); double rh = perron(Bf); if (bad_ || rh >= 1) return false;
  auto fix = [&](double f, vector<double> &r) { r.assign(n, 0); for (int i = 0; i < n; i++) r[i] = (double)A[i]; for (int k = 0; k < 400; k++) { vector<double> q(n); double mx = 0, df = 0; for (int i = 0; i < n; i++) { double s = (double)A[i]; for (int j = 0; j < n; j++) s = term(j, Bf[i][j], r[j], s); q[i] = fma(f, s, 64); mx = max(mx, q[i]); df = max(df, fabs(q[i] - r[i]) / q[i]); } r = q; if (mx > 54.2 * SHD) return false; if (df < 1e-4) return true; } return true; };
  vector<double> r; if (!fix(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1, r)) return false; rad.assign(n, 0); for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2;
  for (int k = 0; k < 8; k++) { slope(rad); if (bad_) return false; bool ok = true; for (int a = 0; a < n; a++) { Acc L; for (int b = 0; b < n; b++) L.add(B[a][b], rad[b]); L.add(A[a], (u128)1 << SH); if (!(L.fl() < rad[a])) ok = false; } if (ok) return true; rh = perron(Bf); if (rh >= 1) return false; if (!fix(rh > .9 ? min(1.1, .5 + .5 / rh) : 1.1, r)) return false; for (int i = 0; i < n; i++) rad[i] = (u128)(1.1 * r[i]) + 2; }
  return false; }
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: series FOLDER_OF_SYSTEMS < certificates\n"); return 2; } string dir = argv[1], line, w; init(); AR = (char *)mmap(nullptr, AC, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); if (AR == MAP_FAILED) return 9;
  ios::sync_with_stdio(false); vector<VU> seen; vector<char> good;
  while (getline(cin, line)) { if (line == "R") { seen.clear(); good.clear(); continue; }
    istringstream is(line); string form; int S, W, sx, sy, gR, gM, cD, yD; is >> form >> S >> W >> sx >> sy >> gR >> gM >> cD >> yD; i128 pc[3], h[3]; for (auto &v : pc) { is >> w; v = rd(w); } for (auto &v : h) { is >> w; v = rd(w); }
    use(dir, form); setkit(S, W, sx, sy); AP = 0; bad_ = false; VU y; bool ok = true; is >> w;
    if (w == "P") { size_t d; is >> d; if (d < 1 || d > seen.size() || !good[seen.size() - d]) ok = false; else y = seen[seen.size() - d]; } else for (int i = 0; i < NU; i++) { double m[4]; for (double &v : m) is >> v; y[i] = {ldexp(m[0], (int)m[1]), ldexp(m[2], (int)m[3])}; }
    int want, n; is >> want >> n; if (!is) { cout << "BADLINE\n"; return 3; } array<double, 3> p; for (int t = 0; t < 3; t++) p[t] = (double)pc[t] / SHD; if (ok) ok = newt(p, y); seen.push_back(y); good.push_back(ok);
    if (!ok) { cout << "NOROOT\n"; continue; } if (!want) continue;
    Series R; if (!series(pc, h, cD, yD, y, R)) { cout << "NOINVERSE\n"; continue; }
    vector<i128 *> L; vector<int> Ln; for (auto &x : R.X) for (PM *q : {&x.r, &x.i}) L.push_back(q->c), Ln.push_back(nm(cD)); for (auto &r : R.Y) for (auto &x : r) for (PM *q : {&x.r, &x.i}) L.push_back(q->c), Ln.push_back(nm(yD));
    vector<pair<int, i128>> late; for (int k = 0; k < n; k++) { int at; is >> at >> w; size_t l = 0; while (l < L.size() && at >= Ln[l]) at -= Ln[l++]; if (l < L.size()) L[l][at] += rd(w); else if (at < 2 * NU) late.push_back({at, rd(w)}); else { cout << "BADLINE\n"; return 3; } }
    vector<u128> rad; string out = "OK"; auto put = [&](i128 v, char s) { out += s; out += st(v); }; for (size_t l = 0; l < L.size(); l++) for (int i = 0; i < Ln[l]; i++) put(L[l][i], i ? ',' : ' ');
    if (want == 1) { for (auto &x : R.X) for (PM *q : {&x.r, &x.i}) { for (int i = 0; i < nm(cD); i++) q->c[i] <<= SX; *q = mk(q->c, cD, 0); } for (auto &r : R.Y) for (auto &x : r) for (PM *q : {&x.r, &x.i}) { for (int i = 0; i < nm(yD); i++) q->c[i] <<= SY; *q = mk(q->c, yD, 0); }
      if (!radii(pc, h, gR, gM, R.X, R.Y, rad)) { cout << "NORADII\n"; continue; } for (auto &q : late) rad[q.first] += (u128)q.second; for (auto v : rad) put((i128)v, ' '); }
    else { char b[64]; for (auto &z : y) { snprintf(b, sizeof b, " %.17g %.17g", z.r, z.i); out += b; } }
    out += '\n'; cout << out; }
  return 0; }
