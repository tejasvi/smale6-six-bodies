// cuts.cpp: the best tree of cuts of one cell of a face chart, with a certificate for every leaf.      use: cuts CHART CELL SEED OUT [LS LR LT]
// A cell is a box of three parameters (sig, r, tau). Every box that comes out of it by halving, at most LS, LR, LT times in the three directions, is tried: 8 boxes at once in double precision, with the same
// Krawczyk test over Taylor numbers of order 2 that Lean computes later. Dynamic programming picks the tree of halvings with the fewest leaves. Then every leaf gets its certificate: the root at the centre by Newton's
// method in quadruple precision, its slopes V, the inverse Y and the slopes Y1 of the inverse in double precision, the radii; the test in whole numbers (GMP, same roundings as in Lean) has to hold before the
// record is written, one line of JSON a leaf.
// Three editions of this program wrote the files, FORM = 1, 2, 3: 2 and 3 start boxes beside a lost grid point from the next good one, 3 also finds the number of halvings by samples and halves a leaf again whose
// certificate does not hold. The last digits of V, Y, Y1 and of the radii depend on the order of operations, so on the compiler. cuts_A.s .. cuts_D.s are the four compiled forms that were used (gcc 15.2):
//   A  -DFORM=1 -O3 -march=x86-64-v4 -mprefer-vector-width=512 -ffast-math -fno-finite-math-only
//   B  -DFORM=2 -O3 -march=x86-64-v4
//   C  -DFORM=2 -O3 -march=x86-64-v3
//   D  -DFORM=3, options of A
// Without AVX-512 split_wide.py rewrites A, B and D for AVX2, the same operations in the same order.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#if FORM == 2
#include <array>
#endif
#include <string>
#include <complex>
#include <algorithm>
#include <functional>
#include <chrono>
#include <gmp.h>
#include <quadmath.h>
using namespace std;
#ifndef LW
#define LW 8
#endif
typedef double V __attribute__((vector_size(LW * 8)));
typedef long long VI __attribute__((vector_size(LW * 8)));
typedef __int128 I128; typedef __float128 Q; typedef complex<double> cd;
static const double S80 = 1208925819614629174706176.0;   // 2^80
static inline V vs(double x) { V r; for (int i = 0; i < LW; i++) r[i] = x; return r; }
static inline V vabs(V x) { VI m; for (int i = 0; i < LW; i++) m[i] = 0x7fffffffffffffffLL; return (V)((VI)x & m); }
static inline V vmax(V a, V b) { return a > b ? a : b; }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

struct Root { int seed, eps; Q xr[6], xi[6]; };
struct Chart {
  string cls, key, a2typ; int ci = 0, g = 0, a = 0, nn = 0, nF = 0, nS = 0, eps = 0; vector<char> op; vector<int> A, B; vector<double> cr, cii; vector<string> sr, si;
  int F[6], S[36], K[2]; double al[6]; double R0, T0; Q R0q, T0q; vector<Root> roots; vector<char> nX, nC, nK;
};
static double frac(const string &s) { size_t p = s.find('/'); return p == string::npos ? atof(s.c_str()) : atof(s.substr(0, p).c_str()) / atof(s.substr(p + 1).c_str()); }
static Chart load(const char *fn) {
  Chart C; FILE *f = fopen(fn, "r"); if (!f) { fprintf(stderr, "no chart %s\n", fn); exit(2); }
  static char b1[4096], b2[4096]; int nv;
  if (fscanf(f, "FCX1 %s %d %s %d %d %d %d %d %d", b1, &C.ci, b2, &C.g, &C.a, &nv, &C.nn, &C.nF, &C.nS) != 9) exit(2);
  C.cls = b1; C.key = b2;
  for (int i = 0; i < C.nn; i++) {
    int a = 0, b = 0; double r = 0, m = 0; string s1 = "0", s2 = "0"; if (fscanf(f, "%s", b1) != 1) exit(2); char o = b1[0];
    if (o == 'c') { if (fscanf(f, "%s %s", b1, b2) != 2) exit(2); s1 = b1; s2 = b2; r = ldexp(atof(b1), -80); m = ldexp(atof(b2), -80); }
    else if (o == 'v' || o == 'n' || o == 'j') { if (fscanf(f, "%d", &a) != 1) exit(2); }
    else { if (fscanf(f, "%d %d", &a, &b) != 2) exit(2); }
    C.op.push_back(o); C.A.push_back(a); C.B.push_back(b); C.cr.push_back(r); C.cii.push_back(m); C.sr.push_back(s1); C.si.push_back(s2);
  }
  while (fscanf(f, "%s", b1) == 1) {
    string t = b1; if (t == "END") break;
    if (t == "F") for (int i = 0; i < 6; i++) { if (fscanf(f, "%d", &C.F[i]) != 1) exit(2); }
    else if (t == "S") for (int i = 0; i < 36; i++) { if (fscanf(f, "%d", &C.S[i]) != 1) exit(2); }
    else if (t == "K") { if (fscanf(f, "%d %d", &C.K[0], &C.K[1]) != 2) exit(2); }
    else if (t == "A") for (int i = 0; i < 6; i++) { if (fscanf(f, "%s", b2) != 1) exit(2); C.al[i] = frac(b2); }
    else if (t == "P") { if (fscanf(f, "%s", b2) != 1) exit(2); C.R0q = strtoflt128(b2, 0); C.R0 = (double)C.R0q; if (fscanf(f, "%s", b2) != 1) exit(2); C.T0q = strtoflt128(b2, 0); C.T0 = (double)C.T0q; }
    else if (t == "T") { if (fscanf(f, "%s %d", b2, &C.eps) != 2) exit(2); C.a2typ = b2; }
    else if (t == "root") { Root R; if (fscanf(f, "%d %d", &R.seed, &R.eps) != 2) exit(2);
      for (int j = 0; j < 6; j++) { if (fscanf(f, "%s %s", b1, b2) != 2) exit(2); Q sc = powq(C.R0q, (Q)0 + (Q)C.al[j]); 
        // alpha are multiples of 1/6: exact enough as double for the start value (Newton follows)
        R.xr[j] = strtoflt128(b1, 0) / sc; R.xi[j] = strtoflt128(b2, 0) / sc; } C.roots.push_back(R); }
  }
  fclose(f);
#if FORM == 3
  { vector<char> u(C.op.size(), 0); for (int i = 0; i < C.nS; i++) { char o = C.op[i]; if (o == 'v') u[i] = C.A[i] >= 3; else if (o == 'n' || o == 'j') { u[i] = u[C.A[i]]; if (o == 'j' && u[i]) { fprintf(stderr, "conj of an unknown in a row: not supported\n"); exit(3); } } else if (o != 'c') u[i] = u[C.A[i]] || u[C.B[i]]; } }
#endif
  auto mark = [&](vector<char> &m, int n) { vector<int> st{n}; while (!st.empty()) { int x = st.back(); st.pop_back(); if (m[x]) continue; m[x] = 1; char o = C.op[x]; if (o == 'c' || o == 'v') continue; st.push_back(C.A[x]); if (o != 'n' && o != 'j') st.push_back(C.B[x]); } };
  C.nX.assign(C.nn, 0); C.nC.assign(C.nn, 0); C.nK.assign(C.nn, 0);
  for (int i = 0; i < 36; i++) mark(C.nX, C.S[i]); for (int i = 0; i < 6; i++) mark(C.nC, C.F[i]); mark(C.nK, C.K[0]); mark(C.nK, C.K[1]);
  return C;
}

// ---------- plain values ----------
template <class R> static void evalP(const Chart &C, const R *p, const R *xr, const R *xi, R *re, R *im, const vector<char> *need, int upto) {
  for (int i = 0; i < upto; i++) {
    if (need && !(*need)[i]) continue;
    int a = C.A[i], b = C.B[i];
    switch (C.op[i]) {
      case 'v': if (a < 3) { re[i] = p[a]; im[i] = p[a] * 0.0; } else { re[i] = xr[a - 3]; im[i] = xi[a - 3]; } break;
      case 'c': re[i] = p[0] * 0.0 + C.cr[i]; im[i] = p[0] * 0.0 + C.cii[i]; break;
      case '+': re[i] = re[a] + re[b]; im[i] = im[a] + im[b]; break;
      case '-': re[i] = re[a] - re[b]; im[i] = im[a] - im[b]; break;
      case '*': { R x = re[a] * re[b] - im[a] * im[b], y = re[a] * im[b] + im[a] * re[b]; re[i] = x; im[i] = y; break; }
      case 'n': re[i] = -re[a]; im[i] = -im[a]; break;
      case 'j': re[i] = re[a]; im[i] = -im[a]; break;
    }
  }
}
static bool inv6(cd M[6][6], cd I[6][6]) {
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) I[i][j] = i == j ? 1.0 : 0.0;
  for (int c = 0; c < 6; c++) {
    int p = c; double b = 0; for (int r = c; r < 6; r++) { double n = norm(M[r][c]); if (n > b) { b = n; p = r; } }
    if (!(b > 1e-280)) return false;
    if (p != c) for (int j = 0; j < 6; j++) { swap(M[p][j], M[c][j]); swap(I[p][j], I[c][j]); }
    cd d = 1.0 / M[c][c]; for (int j = 0; j < 6; j++) { M[c][j] *= d; I[c][j] *= d; }
    for (int r = 0; r < 6; r++) if (r != c) { cd f = M[r][c]; if (f == 0.0) continue; for (int j = 0; j < 6; j++) { M[r][j] -= f * M[c][j]; I[r][j] -= f * I[c][j]; } }
  }
  return true;
}
// one scalar Newton evaluation; returns inverse
struct Work { vector<double> re, im; vector<V> vr, vi; Work(int n) : re(n), im(n), vr(n), vi(n) {} };
static bool newton1(const Chart &C, Work &W, const double *p, cd *x, cd Y[6][6], double &dxn, bool upd) {
  double xr[6], xi[6]; for (int j = 0; j < 6; j++) { xr[j] = x[j].real(); xi[j] = x[j].imag(); }
  evalP<double>(C, p, xr, xi, W.re.data(), W.im.data(), nullptr, C.nS);
  cd J[6][6]; for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) J[i][j] = cd(W.re[C.S[6 * i + j]], W.im[C.S[6 * i + j]]);
  if (!inv6(J, Y)) return false;
  dxn = 0; if (upd) for (int j = 0; j < 6; j++) { cd d = 0; for (int i = 0; i < 6; i++) d += Y[j][i] * cd(W.re[C.F[i]], W.im[C.F[i]]); x[j] -= d; dxn = max(dxn, abs(d)); }
  return isfinite(dxn);
}
static bool newton(const Chart &C, Work &W, const double *p, cd *x, cd Y[6][6], double *corr = nullptr) {
  double d = 0, tot = 0, prev = 1e300; for (int it = 0; it < 30; it++) { if (!newton1(C, W, p, x, Y, d, true)) return false; tot += d; double s = 0; for (int j = 0; j < 6; j++) s = max(s, abs(x[j]));
    if (d < 1e-13 * (1 + s)) { if (corr) *corr = tot; return true; } if (it > 6 && d > prev) { if (d < 1e-10 * (1 + s)) { if (corr) *corr = tot; return true; } return false; } prev = d; }
  return false;
}
// tangent dx/dp_t = - Y dF/dp_t by linear propagation
static void lin(const Chart &C, const double *p, const cd *x, const cd V0[6][3], const vector<char> &need, int upto, vector<cd> &c, vector<cd> &l) {
  c.resize(C.nn); l.resize(3 * C.nn);
  for (int i = 0; i < upto; i++) { if (!need[i]) continue; int a = C.A[i], b = C.B[i]; cd *L = &l[3 * i];
    switch (C.op[i]) {
      case 'v': if (a < 3) { c[i] = p[a]; for (int t = 0; t < 3; t++) L[t] = t == a ? 1.0 : 0.0; } else { c[i] = x[a - 3]; for (int t = 0; t < 3; t++) L[t] = V0[a - 3][t]; } break;
      case 'c': c[i] = cd(C.cr[i], C.cii[i]); L[0] = L[1] = L[2] = 0; break;
      case '+': c[i] = c[a] + c[b]; for (int t = 0; t < 3; t++) L[t] = l[3 * a + t] + l[3 * b + t]; break;
      case '-': c[i] = c[a] - c[b]; for (int t = 0; t < 3; t++) L[t] = l[3 * a + t] - l[3 * b + t]; break;
      case '*': { cd ca = c[a], cb = c[b]; for (int t = 0; t < 3; t++) L[t] = ca * l[3 * b + t] + cb * l[3 * a + t]; c[i] = ca * cb; break; }
      case 'n': c[i] = -c[a]; for (int t = 0; t < 3; t++) L[t] = -l[3 * a + t]; break;
#if FORM == 3
      case 'j': c[i] = conj(c[a]); for (int t = 0; t < 3; t++) L[t] = conj(l[3 * a + t]); break; } }
#else
      default: fprintf(stderr, "conj in rows\n"); exit(3); } }
#endif
}
struct Pt { cd x[6]; cd v[6][3]; double p[3]; bool ok = false; };
static vector<char> ALLN;
static bool tangent(const Chart &C, const double *p, const cd *x, const cd Y[6][6], cd v[6][3]) {
  static thread_local vector<cd> c, l; cd z[6][3]; for (auto &r : z) for (auto &e : r) e = 0; lin(C, p, x, z, C.nC, C.nF, c, l);
  for (int j = 0; j < 6; j++) for (int t = 0; t < 3; t++) { cd s = 0; for (int i = 0; i < 6; i++) s += Y[j][i] * l[3 * C.F[i] + t]; v[j][t] = -s; } return true;
}
static bool settle(const Chart &C, Work &W, Pt &P) { cd Y[6][6]; if (!newton(C, W, P.p, P.x, Y)) { P.ok = false; return false; } tangent(C, P.p, P.x, Y, P.v); P.ok = true; return true; }
// follow the root from P to the parameter point q along the straight segment (Euler predictor, Newton corrector, step control)
static bool track(const Chart &C, Work &W, Pt &P, const double *q, int &steps) {
  double s = 0, ds = 1.0; double p0[3] = {P.p[0], P.p[1], P.p[2]}; int n = 0;
  while (s < 1) {
    if (++n > 4000) return false; double s2 = min(1.0, s + ds); Pt R = P; double d[3]; for (int t = 0; t < 3; t++) { R.p[t] = p0[t] + (q[t] - p0[t]) * s2; d[t] = R.p[t] - P.p[t]; }
    if (s2 >= 1) for (int t = 0; t < 3; t++) R.p[t] = q[t];
    double mv = 0, sc = 0; for (int j = 0; j < 6; j++) { cd e = 0; for (int t = 0; t < 3; t++) e += P.v[j][t] * d[t]; R.x[j] += e; mv = max(mv, abs(e)); sc = max(sc, abs(P.x[j])); }
    double co = 0; cd Y[6][6]; bool ok = newton(C, W, R.p, R.x, Y, &co) && co < 0.02 * (sc + 1e-3) && mv < 0.25 * (sc + 1e-3) && (co < 0.3 * mv + 1e-9 * (1 + sc));
    steps++;
    if (!ok) { ds *= 0.5; if (ds < 1e-7) return false; continue; }
    tangent(C, R.p, R.x, Y, R.v); R.ok = true; P = R; s = s2; if (co < 0.05 * mv + 1e-10) ds *= 1.7;
  }
  return true;
}

// ---------- order-2 Taylor numbers, LW boxes at once ----------
struct T { V c, l[3], q[6], e, lm, tot; };
struct Z { T r, i; };
static const int PS[6] = {0, 0, 0, 1, 1, 2}, PT[6] = {0, 1, 2, 1, 2, 2};
struct HB { V h[3], hh[6]; };
static inline void fin(T &t, const HB &H) { V a = vabs(t.l[0]) * H.h[0] + vabs(t.l[1]) * H.h[1] + vabs(t.l[2]) * H.h[2]; V b = vabs(t.q[0]) * H.hh[0]; for (int p = 1; p < 6; p++) b += vabs(t.q[p]) * H.hh[p]; t.lm = a; t.tot = a + b + t.e; }
static inline V rest(const T &a, const T &b) { return vabs(a.c) * b.e + vabs(b.c) * a.e + a.tot * b.tot - a.lm * b.lm; }
static inline void mulacc(const T &a, const T &b, T &r, double sg) {   // r += sg a b   (without the final magnitudes)
  if (sg > 0) { r.c += a.c * b.c; for (int t = 0; t < 3; t++) r.l[t] += a.c * b.l[t] + b.c * a.l[t]; for (int p = 0; p < 6; p++) { int s = PS[p], t = PT[p]; V x = a.l[s] * b.l[t]; if (s != t) x += a.l[t] * b.l[s]; r.q[p] += a.c * b.q[p] + b.c * a.q[p] + x; } }
  else { r.c -= a.c * b.c; for (int t = 0; t < 3; t++) r.l[t] -= a.c * b.l[t] + b.c * a.l[t]; for (int p = 0; p < 6; p++) { int s = PS[p], t = PT[p]; V x = a.l[s] * b.l[t]; if (s != t) x += a.l[t] * b.l[s]; r.q[p] -= a.c * b.q[p] + b.c * a.q[p] + x; } }
  r.e += rest(a, b);
}
static inline void zero(T &t) { V z = vs(0); t.c = z; for (auto &x : t.l) x = z; for (auto &x : t.q) x = z; t.e = z; }
static void evalT(const Chart &C, const V *pc, const HB &H, const V *xr, const V *xi, const V v[12][3], const V *rr, const V *ri, bool withr, vector<Z> &N, const vector<char> &need, int upto) {
  V z = vs(0);
  for (int i = 0; i < upto; i++) { if (!need[i]) continue; int a = C.A[i], b = C.B[i]; Z &R = N[i];
    switch (C.op[i]) {
      case 'v': zero(R.r); zero(R.i); if (a < 3) { R.r.c = pc[a]; R.r.l[a] = vs(1); } else { int j = a - 3; R.r.c = xr[j]; R.i.c = xi[j]; for (int t = 0; t < 3; t++) { R.r.l[t] = v[j][t]; R.i.l[t] = v[6 + j][t]; } if (withr) { R.r.e = rr[j]; R.i.e = ri[j]; } } fin(R.r, H); fin(R.i, H); break;
      case 'c': zero(R.r); zero(R.i); R.r.c = vs(C.cr[i]); R.i.c = vs(C.cii[i]); fin(R.r, H); fin(R.i, H); break;
      case '+': case '-': { const Z &P = N[a], &O = N[b]; bool m = C.op[i] == '-';
        auto f = [&](const T &x, const T &y, T &r) { if (m) { r.c = x.c - y.c; for (int t = 0; t < 3; t++) r.l[t] = x.l[t] - y.l[t]; for (int p = 0; p < 6; p++) r.q[p] = x.q[p] - y.q[p]; } else { r.c = x.c + y.c; for (int t = 0; t < 3; t++) r.l[t] = x.l[t] + y.l[t]; for (int p = 0; p < 6; p++) r.q[p] = x.q[p] + y.q[p]; } r.e = x.e + y.e; fin(r, H); };
        f(P.r, O.r, R.r); f(P.i, O.i, R.i); break; }
      case '*': { const Z &P = N[a], &O = N[b]; zero(R.r); zero(R.i); mulacc(P.r, O.r, R.r, 1); mulacc(P.i, O.i, R.r, -1); mulacc(P.r, O.i, R.i, 1); mulacc(P.i, O.r, R.i, 1); fin(R.r, H); fin(R.i, H); break; }
      case 'n': case 'j': { const Z &P = N[a]; R = P; auto g = [&](T &r) { r.c = z - r.c; for (auto &x : r.l) x = z - x; for (auto &x : r.q) x = z - x; }; if (C.op[i] == 'n') g(R.r); g(R.i); break; } } }
}
struct Box { double p[3], h[3]; };
struct Cert { cd x[6]; cd Y0[6][6], Y1[3][6][6], v[6][3]; double r[12]; double ratio; };
#if FORM == 3
static double THETA = 0.985; static double GROW = 1.12, G2 = 1.04; static long NEVAL = 0;
#else
static double THETA = 0.97; static double GROW = 1.25; static long NEVAL = 0;
#endif
// test of n <= LW boxes; x = start roots (updated to the centre roots); ok[] ; if cert: full data
static void testB(const Chart &C, Work &W, int n, const Box *bx, cd x[][6], bool *ok, Cert *cert) {
  static thread_local vector<Z> NC, NX; NC.resize(C.nn); NX.resize(C.nn);
  static thread_local vector<cd> c, l;
  V pc[3], xr[6], xi[6], v[12][3]; HB H; T Yr[6][6], Yi[6][6]; bool good[LW];
  for (int q = 0; q < LW; q++) { int k = q < n ? q : 0; const Box &b = bx[k]; cd Y[6][6]; cd xx[6]; for (int j = 0; j < 6; j++) xx[j] = x[k][j]; bool g = true;
    if (q < n) { g = newton(C, W, b.p, xx, Y); if (g) for (int j = 0; j < 6; j++) x[k][j] = xx[j]; } else { g = good[0]; if (g) { double d; g = newton1(C, W, b.p, xx, Y, d, false); } }
    good[q] = g; if (!g) { for (int j = 0; j < 6; j++) { xx[j] = 1; for (int i = 0; i < 6; i++) Y[j][i] = 0; } }
    cd vv[6][3], Y1[3][6][6]; if (g) { tangent(C, b.p, xx, Y, vv); lin(C, b.p, xx, vv, C.nX, C.nS, c, l);
      for (int t = 0; t < 3; t++) { cd YJ[6][6]; for (int a = 0; a < 6; a++) for (int j = 0; j < 6; j++) { cd s = 0; for (int i = 0; i < 6; i++) s += Y[a][i] * l[3 * C.S[6 * i + j] + t]; YJ[a][j] = s; }
        for (int a = 0; a < 6; a++) for (int j = 0; j < 6; j++) { cd s = 0; for (int i = 0; i < 6; i++) s += YJ[a][i] * Y[i][j]; Y1[t][a][j] = -s; } } }
    else { for (auto &r : vv) for (auto &e : r) e = 0; for (auto &m : Y1) for (auto &r : m) for (auto &e : r) e = 0; }
    for (int t = 0; t < 3; t++) { pc[t][q] = b.p[t]; H.h[t][q] = b.h[t]; }
    for (int j = 0; j < 6; j++) { xr[j][q] = xx[j].real(); xi[j][q] = xx[j].imag(); for (int t = 0; t < 3; t++) { v[j][t][q] = vv[j][t].real(); v[6 + j][t][q] = vv[j][t].imag(); }
      for (int i = 0; i < 6; i++) { Yr[j][i].c[q] = Y[j][i].real(); Yi[j][i].c[q] = Y[j][i].imag(); for (int t = 0; t < 3; t++) { Yr[j][i].l[t][q] = Y1[t][j][i].real(); Yi[j][i].l[t][q] = Y1[t][j][i].imag(); } } }
    if (cert && q < n) { for (int j = 0; j < 6; j++) { cert[k].x[j] = xx[j]; for (int i = 0; i < 6; i++) { cert[k].Y0[j][i] = Y[j][i]; for (int t = 0; t < 3; t++) cert[k].Y1[t][j][i] = Y1[t][j][i]; } for (int t = 0; t < 3; t++) cert[k].v[j][t] = vv[j][t]; } } }
  for (int p = 0; p < 6; p++) H.hh[p] = H.h[PS[p]] * H.h[PT[p]];
  for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { for (int p = 0; p < 6; p++) Yr[a][b].q[p] = Yi[a][b].q[p] = vs(0); Yr[a][b].e = Yi[a][b].e = vs(0); fin(Yr[a][b], H); fin(Yi[a][b], H); }
  evalT(C, pc, H, xr, xi, v, nullptr, nullptr, false, NC, C.nC, C.nF); NEVAL += n;
  V YF[12]; for (int a = 0; a < 6; a++) { T sr, si; zero(sr); zero(si); for (int k = 0; k < 6; k++) { const Z &F = NC[C.F[k]]; mulacc(Yr[a][k], F.r, sr, 1); mulacc(Yi[a][k], F.i, sr, -1); mulacc(Yi[a][k], F.r, si, 1); mulacc(Yr[a][k], F.i, si, 1); }
    fin(sr, H); fin(si, H); YF[a] = vabs(sr.c) + sr.tot; YF[6 + a] = vabs(si.c) + si.tot; }
  V r[12]; for (int a = 0; a < 12; a++) r[a] = YF[a] * 1.6 + 1e-22;
  bool done[LW], res[LW]; for (int q = 0; q < LW; q++) { done[q] = !good[q] || q >= n; res[q] = false; }
  double ratio[LW]; for (auto &z : ratio) z = 1e300;
#if FORM == 3
  for (int it = 0; it < 14; it++) {
#else
  for (int it = 0; it < 12; it++) {
#endif
    evalT(C, pc, H, xr, xi, v, r, r + 6, true, NX, C.nX, C.nS); V M[12][6];
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) { T sr, si; zero(sr); zero(si); for (int k = 0; k < 6; k++) { const Z &F = NX[C.S[6 * k + b]]; mulacc(Yr[a][k], F.r, sr, 1); mulacc(Yi[a][k], F.i, sr, -1); mulacc(Yi[a][k], F.r, si, 1); mulacc(Yr[a][k], F.i, si, 1); }
        if (a == b) sr.c = sr.c - 1.0; fin(sr, H); fin(si, H); M[a][b] = vabs(sr.c) + sr.tot; M[6 + a][b] = vabs(si.c) + si.tot; }
    auto app = [&](const V *u, V *w) { for (int a = 0; a < 6; a++) { V s = YF[a], t = YF[6 + a]; for (int b = 0; b < 6; b++) { s += M[a][b] * u[b] + M[6 + a][b] * u[6 + b]; t += M[6 + a][b] * u[b] + M[a][b] * u[6 + b]; } w[a] = s; w[6 + a] = t; } };
    V w[12]; app(r, w); bool all = true;
#if FORM == 3
    for (int q = 0; q < n; q++) if (!done[q]) { double m = 0; for (int a = 0; a < 12; a++) m = max(m, w[a][q] / r[a][q]); if (!(m == m)) m = 1e300; if (m < ratio[q]) ratio[q] = m; if (m < THETA) { done[q] = true; res[q] = true; ratio[q] = m; if (cert) for (int a = 0; a < 12; a++) cert[q].r[a] = r[a][q]; } else if (m > 1e3 || it == 13) done[q] = true; }
#else
    for (int q = 0; q < n; q++) if (!done[q]) { double m = 0; for (int a = 0; a < 12; a++) m = max(m, w[a][q] / r[a][q]); if (!(m == m)) m = 1e300; if (m < ratio[q]) ratio[q] = m; if (m < THETA) { done[q] = true; res[q] = true; ratio[q] = m; if (cert) for (int a = 0; a < 12; a++) cert[q].r[a] = r[a][q]; } else if (m > 1e3 || it == 11) done[q] = true; }
#endif
    // next radii: solve r = g (YF + M r) with this M (30 steps); lanes that explode are given up
#if FORM == 3
    V u[12]; for (int a = 0; a < 12; a++) u[a] = r[a]; double g = it < 3 ? GROW : it < 6 ? 0.5 * (GROW + G2) : G2; for (int s = 0; s < 40; s++) { app(u, w); for (int a = 0; a < 12; a++) u[a] = vmax(r[a], w[a] * g); }
#else
    V u[12]; for (int a = 0; a < 12; a++) u[a] = r[a]; double g = it < 6 ? GROW : 1.12; for (int s = 0; s < 40; s++) { app(u, w); for (int a = 0; a < 12; a++) u[a] = vmax(r[a], w[a] * g); }
#endif
    for (int q = 0; q < n; q++) if (!done[q]) { double f = 0; for (int a = 0; a < 12; a++) f = max(f, u[a][q] / r[a][q]); if (!(f < 1e4)) done[q] = true; }
    for (int a = 0; a < 12; a++) for (int q = 0; q < LW; q++) if (!done[q]) r[a][q] = u[a][q];
    for (int q = 0; q < n; q++) all = all && done[q]; if (all) break; }
  for (int q = 0; q < n; q++) { ok[q] = res[q]; if (cert) cert[q].ratio = ratio[q]; }
}

// ---------- exact whole-number test (GMP), same formulas and roundings as the test in Lean ----------
struct M { mpz_t z; M() { mpz_init(z); } M(const M &o) { mpz_init_set(z, o.z); } M &operator=(const M &o) { mpz_set(z, o.z); return *this; } ~M() { mpz_clear(z); } };
struct XT { M c, l[3], q[6], e, lm, qm; bool lz = false, qz = false; };
struct XZ { XT r, i; };
struct XC { M h[3], hh[6], base; };   // base = 1 + hsum + qsum
static void xfin(XT &t, const XC &X) { static thread_local M s, u; mpz_set_ui(s.z, 0); t.lz = true; for (int k = 0; k < 3; k++) if (mpz_sgn(t.l[k].z)) { t.lz = false; mpz_abs(u.z, t.l[k].z); mpz_addmul(s.z, u.z, X.h[k].z); } mpz_cdiv_q_2exp(t.lm.z, s.z, 80);
  mpz_set_ui(s.z, 0); t.qz = true; for (int p = 0; p < 6; p++) if (mpz_sgn(t.q[p].z)) { t.qz = false; mpz_abs(u.z, t.q[p].z); mpz_addmul(s.z, u.z, X.hh[p].z); } mpz_cdiv_q_2exp(t.qm.z, s.z, 160); }
static void xzero(XT &t) { mpz_set_ui(t.c.z, 0); for (auto &x : t.l) mpz_set_ui(x.z, 0); for (auto &x : t.q) mpz_set_ui(x.z, 0); mpz_set_ui(t.e.z, 0); mpz_set_ui(t.lm.z, 0); mpz_set_ui(t.qm.z, 0); t.lz = t.qz = true; }
static void xmul(const XT &a, const XT &b, XT &r, const XC &X) {
  static thread_local M s, A, B, u, w; mpz_mul(s.z, a.c.z, b.c.z); mpz_fdiv_q_2exp(r.c.z, s.z, 80);
  for (int t = 0; t < 3; t++) { mpz_mul(s.z, a.c.z, b.l[t].z); mpz_addmul(s.z, b.c.z, a.l[t].z); mpz_fdiv_q_2exp(r.l[t].z, s.z, 80); }
  for (int p = 0; p < 6; p++) { int i = PS[p], t = PT[p]; mpz_mul(s.z, a.l[i].z, b.l[t].z); if (i != t) mpz_addmul(s.z, a.l[t].z, b.l[i].z); mpz_addmul(s.z, a.c.z, b.q[p].z); mpz_addmul(s.z, b.c.z, a.q[p].z); mpz_fdiv_q_2exp(r.q[p].z, s.z, 80); }
  mpz_abs(u.z, a.c.z); mpz_mul(s.z, u.z, b.e.z); mpz_abs(u.z, b.c.z); mpz_addmul(s.z, u.z, a.e.z); mpz_add(A.z, a.lm.z, a.qm.z); mpz_add(A.z, A.z, a.e.z); mpz_add(B.z, b.lm.z, b.qm.z); mpz_add(B.z, B.z, b.e.z); mpz_addmul(s.z, A.z, B.z); mpz_submul(s.z, a.lm.z, b.lm.z);
  mpz_cdiv_q_2exp(w.z, s.z, 80); mpz_add(r.e.z, w.z, X.base.z);
}
static void xadd(const XT &a, const XT &b, XT &r, int sg) { auto f = sg > 0 ? mpz_add : mpz_sub; f(r.c.z, a.c.z, b.c.z); for (int t = 0; t < 3; t++) f(r.l[t].z, a.l[t].z, b.l[t].z); for (int p = 0; p < 6; p++) f(r.q[p].z, a.q[p].z, b.q[p].z); mpz_add(r.e.z, a.e.z, b.e.z); }
static void xneg(XT &a) { mpz_neg(a.c.z, a.c.z); for (auto &x : a.l) mpz_neg(x.z, x.z); for (auto &x : a.q) mpz_neg(x.z, x.z); }
struct XD { M pc[3], h[3], cR[6], cI[6], v[12][3], Y[12][12], Y1[3][12][12], r[12]; };
struct XW { vector<XZ> NC, NX; vector<M> kr, ki; bool init = false; };
static void xeval(const Chart &C, const XD &D, const XC &X, bool withr, vector<XZ> &N, const XW &W, const vector<char> &need, int upto) {
  static thread_local XT t1, t2;
  for (int i = 0; i < upto; i++) { if (!need[i]) continue; int a = C.A[i], b = C.B[i]; XZ &R = N[i];
    switch (C.op[i]) {
      case 'v': xzero(R.r); xzero(R.i); if (a < 3) { R.r.c = D.pc[a]; mpz_set_ui(R.r.l[a].z, 1); mpz_mul_2exp(R.r.l[a].z, R.r.l[a].z, 80); } else { int j = a - 3; R.r.c = D.cR[j]; R.i.c = D.cI[j]; for (int t = 0; t < 3; t++) { R.r.l[t] = D.v[j][t]; R.i.l[t] = D.v[6 + j][t]; } if (withr) { R.r.e = D.r[j]; R.i.e = D.r[6 + j]; } } xfin(R.r, X); xfin(R.i, X); break;
      case 'c': xzero(R.r); xzero(R.i); R.r.c = W.kr[i]; R.i.c = W.ki[i]; break;
      case '+': case '-': { int s = C.op[i] == '+' ? 1 : -1; xadd(N[a].r, N[b].r, R.r, s); xadd(N[a].i, N[b].i, R.i, s); xfin(R.r, X); xfin(R.i, X); break; }
      case '*': xmul(N[a].r, N[b].r, t1, X); xmul(N[a].i, N[b].i, t2, X); xadd(t1, t2, R.r, -1); xfin(R.r, X); xmul(N[a].r, N[b].i, t1, X); xmul(N[a].i, N[b].r, t2, X); xadd(t1, t2, R.i, 1); xfin(R.i, X); break;
      case 'n': R = N[a]; xneg(R.r); xneg(R.i); break;
      case 'j': R = N[a]; xneg(R.i); break; } }
}
static void xmag(const XT &t, mpz_t out) { mpz_abs(out, t.c.z); mpz_add(out, out, t.lm.z); mpz_add(out, out, t.qm.z); mpz_add(out, out, t.e.z); }
static void xctx(const XD &D, XC &X) { static thread_local M s; mpz_set_ui(X.base.z, 1); for (int t = 0; t < 3; t++) { X.h[t] = D.h[t]; mpz_cdiv_q_2exp(s.z, D.h[t].z, 80); mpz_add(X.base.z, X.base.z, s.z); mpz_add_ui(X.base.z, X.base.z, 1); } for (int p = 0; p < 6; p++) { mpz_mul(X.hh[p].z, D.h[PS[p]].z, D.h[PT[p]].z); mpz_cdiv_q_2exp(s.z, X.hh[p].z, 160); mpz_add(X.base.z, X.base.z, s.z); mpz_add_ui(X.base.z, X.base.z, 1); } }
// exact kcheck; kill: Im(KN conj KD): c and rest (doubles)
#if FORM == 3
static M XLHS[12];   // left sides of the last exact test (scale 2^160)
#endif
static bool xcheck(const Chart &C, const XD &D, XW &W, double &worst, bool *t1, double *kc, double *krest) {
  if (!W.init) { W.NC.resize(C.nn); W.NX.resize(C.nn); W.kr.resize(C.nn); W.ki.resize(C.nn); for (int i = 0; i < C.nn; i++) if (C.op[i] == 'c') { mpz_set_str(W.kr[i].z, C.sr[i].c_str(), 10); mpz_set_str(W.ki[i].z, C.si[i].c_str(), 10); } W.init = true; }
  XC X; xctx(D, X); xeval(C, D, X, false, W.NC, W, C.nC, C.nF); xeval(C, D, X, true, W.NX, W, C.nX, C.nS);
  static thread_local XT y[12][12], acc, t1_, S1; static thread_local M m, lhs, rhs, sc; mpz_set_ui(sc.z, 1); mpz_mul_2exp(sc.z, sc.z, 80);
  for (int a = 0; a < 12; a++) for (int c = 0; c < 12; c++) { xzero(y[a][c]); y[a][c].c = D.Y[a][c]; for (int t = 0; t < 3; t++) y[a][c].l[t] = D.Y1[t][a][c]; xfin(y[a][c], X); }
  static thread_local XT NS[12][12]; // rows c, column b
  for (int c = 0; c < 12; c++) for (int b = 0; b < 12; b++) { const XZ &z = W.NX[C.S[6 * (c % 6) + (b % 6)]]; bool cr = c < 6, br = b < 6; NS[c][b] = (cr == br) ? z.r : z.i; if (cr && !br) xneg(NS[c][b]); }
  bool ok = true; worst = 0;
  for (int a = 0; a < 12; a++) { xzero(acc); for (int c = 0; c < 12; c++) { const XZ &F = W.NC[C.F[c % 6]]; xmul(y[a][c], c < 6 ? F.r : F.i, t1_, X); xadd(acc, t1_, acc, 1); } xfin(acc, X); xmag(acc, m.z); mpz_mul_2exp(lhs.z, m.z, 80);
    for (int b = 0; b < 12; b++) { xzero(acc); for (int c = 0; c < 12; c++) { xmul(y[a][c], NS[c][b], t1_, X); xadd(acc, t1_, acc, 1); } xneg(acc); if (a == b) mpz_add(acc.c.z, acc.c.z, sc.z); xfin(acc, X); xmag(acc, m.z); mpz_addmul(lhs.z, m.z, D.r[b].z); }
#if FORM == 3
    mpz_mul_2exp(rhs.z, D.r[a].z, 80); if (mpz_cmp(lhs.z, rhs.z) >= 0 || mpz_sgn(D.r[a].z) <= 0) ok = false; worst = max(worst, mpz_get_d(lhs.z) / mpz_get_d(rhs.z)); XLHS[a] = lhs; }
  if (t1 && ok) { // nodes of the kill factors in the tube
#else
    mpz_mul_2exp(rhs.z, D.r[a].z, 80); if (mpz_cmp(lhs.z, rhs.z) >= 0 || mpz_sgn(D.r[a].z) <= 0) ok = false; worst = max(worst, mpz_get_d(lhs.z) / mpz_get_d(rhs.z)); }
  if (t1) { // nodes of the kill factors in the tube
#endif
    vector<char> nd(C.nn, 0); for (int i = 0; i < C.nn; i++) nd[i] = C.nK[i] && !(i < C.nS && C.nX[i]); xeval(C, D, X, true, W.NX, W, nd, C.nn); const XZ &N = W.NX[C.K[0]], &K = W.NX[C.K[1]]; XT a1, a2, im; XT ki = K.i; xneg(ki); xmul(N.r, ki, a1, X); xmul(N.i, K.r, a2, X); xadd(a1, a2, im, 1); xfin(im, X);
    mpz_set(m.z, im.lm.z); mpz_add(m.z, m.z, im.qm.z); mpz_add(m.z, m.z, im.e.z); *kc = mpz_get_d(im.c.z) / S80; *krest = mpz_get_d(m.z) / S80; *t1 = fabs(*kc) > 1.05 * *krest; }
  return ok;
}
static void setd(M &m, double v) { mpz_set_d(m.z, rint(v * S80)); }
static void setq(M &m, Q v) { char b[128]; quadmath_snprintf(b, sizeof b, "%.0Qf", rintq(v * (Q)S80)); mpz_set_str(m.z, b, 10); }
static string ms(const M &m) { char *s = mpz_get_str(nullptr, 10, m.z); string r = s; free(s); return r; }

// ---------- cell ----------
struct Cell { string idx, js; M lo[3], hi[3]; string cells[6]; string wmax, wmaxhi, sigcut, r2min; double W1, W2, SCUT, R2; };
static string i128s(I128 v) { if (v == 0) return "0"; bool n = v < 0; if (n) v = -v; string s; while (v) { s += char('0' + (int)(v % 10)); v /= 10; } if (n) s += '-'; reverse(s.begin(), s.end()); return s; }
static I128 s128(const string &s) { I128 v = 0; for (char c : s) v = v * 10 + (c - '0'); return v; }
struct Leaf { I128 lo[3], hi[3]; vector<pair<int, I128>> path; bool drop; int why; };
int main(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage\n"); return 2; }
#if FORM == 3
  Chart C = load(argv[1]); C.nn = C.op.size(); int seed = atoi(argv[3]); const char *outf = argv[4]; int LV[3] = {11, 11, 11}; for (int d = 0; d < 3 && 5 + d < argc; d++) LV[d] = atoi(argv[5 + d]);
  if (getenv("THETA")) THETA = atof(getenv("THETA")); if (getenv("G2")) G2 = atof(getenv("G2")); if (getenv("GROW")) GROW = atof(getenv("GROW"));
#else
  Chart C = load(argv[1]); C.nn = C.op.size(); int seed = atoi(argv[3]); const char *outf = argv[4]; int LV[3] = {5, 4, 5}; for (int d = 0; d < 3 && 5 + d < argc; d++) LV[d] = atoi(argv[5 + d]);
  if (getenv("THETA")) THETA = atof(getenv("THETA"));
#endif
  // cell file: idx ; slo shi rlo rhi tlo thi (fractions) ; six whole numbers ; wmax wmaxhi sigcut r2min
  FILE *f = fopen(argv[2], "r"); if (!f) return 2; char b[8][256]; string cf[6]; I128 CLO[3], CHI[3]; string idx, win[4]; if (fscanf(f, "%s", b[0]) != 1) return 2; idx = b[0];
  for (int i = 0; i < 6; i++) { if (fscanf(f, "%s", b[0]) != 1) return 2; cf[i] = b[0]; } for (int d = 0; d < 3; d++) { if (fscanf(f, "%s %s", b[0], b[1]) != 2) return 2; CLO[d] = s128(b[0]); CHI[d] = s128(b[1]); } for (int i = 0; i < 4; i++) { if (fscanf(f, "%s", b[0]) != 1) return 2; win[i] = b[0]; } fclose(f);
  double W1 = frac(win[0]), W2 = frac(win[1]), SCUT = frac(win[2]), R2M = frac(win[3]); Work W(C.nn);
  const Root *R0 = nullptr; for (auto &r : C.roots) if (r.seed == seed) R0 = &r; if (!R0) { fprintf(stderr, "no seed\n"); return 2; }
  double T_0 = now(); auto D2 = [&](I128 v) { return (double)v / S80; };
  auto chartp = [&](double s, double r, double t, double *p) { p[0] = pow(s, C.g) / pow(r, C.a); p[1] = r; p[2] = t; };
  // limit root
  Pt L0; L0.p[0] = 0; L0.p[1] = pow(C.R0, 1.0 / 6); L0.p[2] = C.T0; for (int j = 0; j < 6; j++) L0.x[j] = cd((double)R0->xr[j], (double)R0->xi[j]); { cd x0[6]; for (int j = 0; j < 6; j++) x0[j] = L0.x[j]; if (!settle(C, W, L0)) { fprintf(stderr, "limit root failed\n"); return 4; } double m = 0; for (int j = 0; j < 6; j++) m = max(m, abs(x0[j] - L0.x[j])); fprintf(stderr, "limit root moved %.2e\n", m); }
  // name of the branch
  string branch; if (C.a2typ == "A") branch = C.eps > 0 ? "A+" : "A-"; else { cd be = cd(1, C.T0) / cd(1, -C.T0), w = C.cls == "mx1" ? 1.0 / be : C.cls == "mx2" ? 1.0 / (be * be) : C.cls == "mx3" ? be : cd(1); branch = (L0.x[0] * w / cd(0, 1)).real() > 0 ? "P+" : "P-"; }
  double c0[3], c1[3]; for (int d = 0; d < 3; d++) { c0[d] = D2(CLO[d]); c1[d] = D2(CHI[d]); }
  // reference grid of roots
  const int GS = 32, GR = 8, GT = 24; vector<Pt> G((GS + 1) * (GR + 1) * (GT + 1)); auto gi = [&](int i, int j, int k) -> Pt & { return G[(i * (GR + 1) + j) * (GT + 1) + k]; }; int steps = 0, lost = 0;
  { vector<Pt> col((GR + 1) * (GT + 1)); int j0 = GR / 2, k0 = GT / 2; auto pr = [&](int j) { return c0[1] + (c1[1] - c0[1]) * j / GR; }; auto pt = [&](int k) { return c0[2] + (c1[2] - c0[2]) * k / GT; };
    Pt P = L0; double q[3] = {0, pr(j0), pt(k0)}; if (!track(C, W, P, q, steps)) { fprintf(stderr, "track to the cell failed\n"); return 4; } col[j0 * (GT + 1) + k0] = P;
    auto mv = [&](int jf, int kf, int j, int k) { Pt R = col[jf * (GT + 1) + kf]; if (!R.ok) return; double z[3] = {0, pr(j), pt(k)}; if (track(C, W, R, z, steps)) col[j * (GT + 1) + k] = R; };
    for (int k = k0 + 1; k <= GT; k++) mv(j0, k - 1, j0, k); for (int k = k0 - 1; k >= 0; k--) mv(j0, k + 1, j0, k); for (int k = 0; k <= GT; k++) { for (int j = j0 + 1; j <= GR; j++) mv(j - 1, k, j, k); for (int j = j0 - 1; j >= 0; j--) mv(j + 1, k, j, k); }
    for (int j = 0; j <= GR; j++) for (int k = 0; k <= GT; k++) { Pt R = col[j * (GT + 1) + k]; double r = pr(j), t = pt(k); bool good = R.ok; if (!good) lost++;
        for (int i = 0; i <= GS && good; i++) { double s = c0[0] + (c1[0] - c0[0]) * i / GS, z[3]; chartp(s, r, t, z); if (z[0] != R.p[0]) good = track(C, W, R, z, steps); if (good) gi(i, j, k) = R; else lost++; } } }
  // consistency of neighbours
  int incons = 0; for (int i = 0; i <= GS; i++) for (int j = 0; j <= GR; j++) for (int k = 0; k <= GT; k++) { Pt &A = gi(i, j, k); if (!A.ok) continue; for (int w = 0; w < 2; w++) { int j2 = j + (w == 0), k2 = k + (w == 1); if (j2 > GR || k2 > GT) continue; Pt &B = gi(i, j2, k2); if (!B.ok) continue; Pt R = A; int st = 0; if (!track(C, W, R, B.p, st)) { incons++; continue; } double m = 0, s = 0; for (int q = 0; q < 6; q++) { m = max(m, abs(R.x[q] - B.x[q])); s = max(s, abs(B.x[q])); } if (m > 1e-7 * (1 + s)) incons++; } }
  fprintf(stderr, "grid %.2f s, steps %d, lost %d, inconsistent %d\n", now() - T_0, steps, lost, incons);
#if FORM == 1
  auto guess = [&](double s, double r, double t, const double *p, cd *x) -> bool { double fi = (s - c0[0]) / (c1[0] - c0[0]) * GS, fj = (r - c0[1]) / (c1[1] - c0[1]) * GR, fk = (t - c0[2]) / (c1[2] - c0[2]) * GT; int i = min(GS, max(0, (int)lround(fi))), j = min(GR, max(0, (int)lround(fj))), k = min(GT, max(0, (int)lround(fk))); Pt P = gi(i, j, k); if (!P.ok) return false; int st = 0; bool g = track(C, W, P, p, st); if (!g) return false; for (int q = 0; q < 6; q++) x[q] = P.x[q]; return true; };
#elif FORM == 2
  auto guess = [&](double s, double r, double t, const double *p, cd *x) -> bool { double fi = (s - c0[0]) / (c1[0] - c0[0]) * GS, fj = (r - c0[1]) / (c1[1] - c0[1]) * GR, fk = (t - c0[2]) / (c1[2] - c0[2]) * GT; int i = min(GS, max(0, (int)lround(fi))), j = min(GR, max(0, (int)lround(fj))), k = min(GT, max(0, (int)lround(fk))); Pt P = gi(i, j, k); int st = 0; if (P.ok && track(C, W, P, p, st)) { for (int q = 0; q < 6; q++) x[q] = P.x[q]; return true; }
    // the nearest grid node is lost (or its path fails): start from the next good nodes, nearest first; nodes beyond a place where the root is infinite (outside the mass window) must not leave the boxes on this side open
    static thread_local vector<array<int, 4>> ord; if (ord.empty()) { for (int di = -4; di <= 4; di++) for (int dj = -2; dj <= 2; dj++) for (int dk = -2; dk <= 2; dk++) if (di || dj || dk) ord.push_back({di * di + 6 * dj * dj + 3 * dk * dk, di, dj, dk}); sort(ord.begin(), ord.end()); }
    int tr = 0; for (auto &o : ord) { int i2 = i + o[1], j2 = j + o[2], k2 = k + o[3]; if (i2 < 0 || i2 > GS || j2 < 0 || j2 > GR || k2 < 0 || k2 > GT) continue; P = gi(i2, j2, k2); if (!P.ok) continue; st = 0; if (track(C, W, P, p, st)) { for (int q = 0; q < 6; q++) x[q] = P.x[q]; return true; } if (++tr >= 6) return false; }
    return false; };
#else
  auto guess = [&](double s, double r, double t, const double *p, cd *x) -> bool { double fi = (s - c0[0]) / (c1[0] - c0[0]) * GS, fj = (r - c0[1]) / (c1[1] - c0[1]) * GR, fk = (t - c0[2]) / (c1[2] - c0[2]) * GT; int i = min(GS, max(0, (int)lround(fi))), j = min(GR, max(0, (int)lround(fj))), k = min(GT, max(0, (int)lround(fk))); Pt P = gi(i, j, k); int st = 0; if (P.ok && track(C, W, P, p, st)) { for (int q = 0; q < 6; q++) x[q] = P.x[q]; return true; }
    if (!lost) return false; vector<pair<double, int>> cd_; for (int a = max(0, i - 6); a <= min(GS, i + 6); a++) for (int b_ = max(0, j - 2); b_ <= min(GR, j + 2); b_++) for (int c_ = max(0, k - 2); c_ <= min(GT, k + 2); c_++) if (gi(a, b_, c_).ok) cd_.push_back({pow(a - fi, 2) + 4 * pow(b_ - fj, 2) + 4 * pow(c_ - fk, 2), (a * (GR + 1) + b_) * (GT + 1) + c_});
    sort(cd_.begin(), cd_.end()); for (size_t z = 0; z < cd_.size() && z < 6; z++) { Pt P2 = G[cd_[z].second]; if (track(C, W, P2, p, st)) { for (int q = 0; q < 6; q++) x[q] = P2.x[q]; return true; } } return false; };
#endif
  auto dropr = [&](I128 lo0, I128 lo1) -> int { double s = D2(lo0), r = D2(lo1); if (!(s > 0)) return 0; // exact comparison is repeated below for the chosen leaves
    if (R2M * pow(s, 12) > 1 + 1e-12) return 1; double w = s >= SCUT ? W2 : W1; if (pow(r, 6) * pow(s, 12) > w * (1 + 1e-12)) return 2; return 0; };
#if FORM == 3
  vector<Leaf> leaves; long ntest = 0; int unres = 0; int ADD = getenv("ADD") ? atoi(getenv("ADD")) : 2; int CAPB = getenv("CAPB") ? atoi(getenv("CAPB")) : 21;
  auto mkbox = [&](double sl, double sh, double rl, double rh, double tl, double th, Box &B) { double u0 = pow(sl, C.g) / pow(rh, C.a), u1 = pow(sh, C.g) / pow(rl, C.a); B.p[0] = (u0 + u1) / 2; B.h[0] = (u1 - u0) / 2; B.p[1] = (rl + rh) / 2; B.h[1] = (rh - rl) / 2; B.p[2] = (tl + th) / 2; B.h[2] = (th - tl) / 2; };
  // smallest number of halvings of direction d for which thin boxes pass (sample points in the box); LV = that + ADD
  auto needlev = [&](const I128 *lo, const I128 *hi, int *lv) { const int TH = 11, MX = 11; double a[3], w[3]; for (int d = 0; d < 3; d++) { a[d] = D2(lo[d]); w[d] = D2(hi[d]) - a[d]; } int mx[3] = {0, 0, 0}; const double fs[5] = {0.02, 0.27, 0.52, 0.77, 0.98};
    for (int i = 0; i < 5; i++) for (int j = 0; j < 5; j++) for (int k = 0; k < 3; k++) { double fr[3] = {fs[i], fs[j], k == 0 ? 0.03 : k == 1 ? 0.5 : 0.97}; if (R2M * pow(a[0] + fr[0] * w[0], 12) > 1 || pow(a[1] + fr[1] * w[1], 6) * pow(a[0] + fr[0] * w[0], 12) > (a[0] + fr[0] * w[0] >= SCUT ? W2 : W1)) continue;
        for (int d = 0; d < 3; d++) { int lvl = MX + 1; bool open = true; for (int L0_ = MX; L0_ >= 0 && open; L0_ -= LW) { int n = 0; Box bx[LW]; cd xs[LW][6]; bool ok[LW]; int lv_[LW]; for (int L = L0_; L >= 0 && n < LW; L--) { double b0[3], b1[3]; for (int e = 0; e < 3; e++) { int M_ = e == d ? L : TH; double st = w[e] / (1 << M_); double ix = floor(fr[e] * (1 << M_)); b0[e] = a[e] + ix * st; b1[e] = b0[e] + st; } mkbox(b0[0], b1[0], b0[1], b1[1], b0[2], b1[2], bx[n]); double sm = pow(bx[n].p[0] * pow(bx[n].p[1], C.a), 1.0 / C.g); if (!guess(sm, bx[n].p[1], bx[n].p[2], bx[n].p, xs[n])) { open = false; break; } lv_[n++] = L; } if (n) { testB(C, W, n, bx, xs, ok, nullptr); ntest += n; for (int z = 0; z < n; z++) { if (ok[z] && open) lvl = lv_[z]; else open = false; } } } mx[d] = max(mx[d], lvl); } }
    for (int d = 0; d < 3; d++) lv[d] = min(LV[d], min(MX, mx[d] + ADD)); while (lv[0] + lv[1] + lv[2] > CAPB - 3) { int e = 0; for (int d = 1; d < 3; d++) if (lv[d] > lv[e]) e = d; lv[e]--; } fprintf(stderr, "halvings needed by thin boxes %d %d %d, used %d %d %d\n", mx[0], mx[1], mx[2], lv[0], lv[1], lv[2]); };
#else
  vector<Leaf> leaves; long ntest = 0; int unres = 0;
#endif
  // dynamic programme on one box with 2^LV cells per direction; boundaries by repeated floor halving
  function<bool(const I128 *, const I128 *, vector<pair<int, I128>>, const int *, int)> solve = [&](const I128 *lo, const I128 *hi, vector<pair<int, I128>> path, const int *lv, int rec) -> bool {
    vector<I128> Bd[3]; for (int d = 0; d < 3; d++) { int n = 1 << lv[d]; Bd[d].assign(n + 1, 0); Bd[d][0] = lo[d]; Bd[d][n] = hi[d]; for (int st = n; st > 1; st /= 2) for (int i = 0; i < n; i += st) Bd[d][i + st / 2] = (Bd[d][i] + Bd[d][i + st]) >> 1; }
    int NL = (lv[0] + 1) * (lv[1] + 1) * (lv[2] + 1); vector<vector<signed char>> st(NL); vector<vector<float>> cost(NL); vector<vector<signed char>> best(NL);
    auto li = [&](int a, int b, int c) { return (a * (lv[1] + 1) + b) * (lv[2] + 1) + c; };
    for (int a = 0; a <= lv[0]; a++) for (int b = 0; b <= lv[1]; b++) for (int c = 0; c <= lv[2]; c++) { size_t n = (size_t)1 << (a + b + c); st[li(a, b, c)].assign(n, -1); cost[li(a, b, c)].assign(n, 0); best[li(a, b, c)].assign(n, -1); }
    // status: -1 not needed, 0 to test, 1 leaf, 2 fails, 3 dropped
    st[li(0, 0, 0)][0] = 0;
    for (int sum = 0; sum <= lv[0] + lv[1] + lv[2]; sum++) {
      struct It { int a, b, c, i, j, k; }; vector<It> q; Box bx[LW]; cd xs[LW][6]; It its[LW]; int n = 0;
      auto flush = [&]() { if (!n) return; bool ok[LW]; testB(C, W, n, bx, xs, ok, nullptr); ntest += n; for (int z = 0; z < n; z++) { It &t = its[z]; size_t id = (((size_t)t.i << t.b) + t.j << t.c) + t.k; st[li(t.a, t.b, t.c)][id] = ok[z] ? 1 : 2; } n = 0; };
      for (int a = 0; a <= lv[0]; a++) for (int b = 0; b <= lv[1]; b++) { int c = sum - a - b; if (c < 0 || c > lv[2]) continue; auto &S = st[li(a, b, c)]; int na = 1 << a, nb = 1 << b, nc = 1 << c;
          for (int i = 0; i < na; i++) for (int j = 0; j < nb; j++) for (int k = 0; k < nc; k++) { size_t id = (((size_t)i << b) + j << c) + k; if (S[id] != 0) continue;
                int sa = lv[0] - a, sb = lv[1] - b, sc = lv[2] - c; I128 l0 = Bd[0][i << sa], h0 = Bd[0][(i + 1) << sa], l1 = Bd[1][j << sb], h1 = Bd[1][(j + 1) << sb], l2 = Bd[2][k << sc], h2 = Bd[2][(k + 1) << sc];
                if (dropr(l0, l1)) { S[id] = 3; continue; }
                double sl = D2(l0), sh = D2(h0), rl = D2(l1), rh = D2(h1), tl = D2(l2), th = D2(h2); Box &B = bx[n]; double u0 = pow(sl, C.g) / pow(rh, C.a), u1 = pow(sh, C.g) / pow(rl, C.a); B.p[0] = (u0 + u1) / 2; B.h[0] = (u1 - u0) / 2; B.p[1] = (rl + rh) / 2; B.h[1] = (rh - rl) / 2; B.p[2] = (tl + th) / 2; B.h[2] = (th - tl) / 2;
                double sm = pow(B.p[0] * pow(B.p[1], C.a), 1.0 / C.g); if (!guess(sm, B.p[1], B.p[2], B.p, xs[n])) { S[id] = 2; continue; } its[n++] = {a, b, c, i, j, k}; if (n == LW) flush(); } }
      flush();
      for (int a = 0; a <= lv[0]; a++) for (int b = 0; b <= lv[1]; b++) { int c = sum - a - b; if (c < 0 || c > lv[2]) continue; auto &S = st[li(a, b, c)]; for (size_t id = 0; id < S.size(); id++) if (S[id] == 2) { size_t k = id & ((1 << c) - 1), j = (id >> c) & ((1 << b) - 1), i = id >> (b + c);
              if (a < lv[0]) { auto &D = st[li(a + 1, b, c)]; for (int e = 0; e < 2; e++) { size_t x = (((2 * i + e) << b) + j << c) + k; if (D[x] < 0) D[x] = 0; } }
              if (b < lv[1]) { auto &D = st[li(a, b + 1, c)]; for (int e = 0; e < 2; e++) { size_t x = ((i << (b + 1)) + (2 * j + e) << c) + k; if (D[x] < 0) D[x] = 0; } }
              if (c < lv[2]) { auto &D = st[li(a, b, c + 1)]; for (int e = 0; e < 2; e++) { size_t x = ((i << b) + j << (c + 1)) + 2 * k + e; if (D[x] < 0) D[x] = 0; } } } } }
    for (int sum = lv[0] + lv[1] + lv[2]; sum >= 0; sum--) for (int a = 0; a <= lv[0]; a++) for (int b = 0; b <= lv[1]; b++) { int c = sum - a - b; if (c < 0 || c > lv[2]) continue; int L = li(a, b, c); auto &S = st[L]; for (size_t id = 0; id < S.size(); id++) { if (S[id] < 0) continue; if (S[id] == 1) { cost[L][id] = 1; continue; } if (S[id] == 3) { cost[L][id] = 0.05f; continue; }
            size_t k = id & ((1 << c) - 1), j = (id >> c) & ((1 << b) - 1), i = id >> (b + c); float bc = 1e30f; int bd = -1; float v;
            if (a < lv[0]) { int M = li(a + 1, b, c); v = cost[M][(((2 * i) << b) + j << c) + k] + cost[M][(((2 * i + 1) << b) + j << c) + k]; if (v < bc) { bc = v; bd = 0; } }
            if (b < lv[1]) { int M = li(a, b + 1, c); v = cost[M][((i << (b + 1)) + 2 * j << c) + k] + cost[M][((i << (b + 1)) + 2 * j + 1 << c) + k]; if (v < bc) { bc = v; bd = 1; } }
            if (c < lv[2]) { int M = li(a, b, c + 1); v = cost[M][((i << b) + j << (c + 1)) + 2 * k] + cost[M][((i << b) + j << (c + 1)) + 2 * k + 1]; if (v < bc) { bc = v; bd = 2; } }
#if FORM == 3
            if (bd < 0) bc = 200.f; cost[L][id] = bc; best[L][id] = bd; } }
#else
            if (bd < 0) bc = 40.f; cost[L][id] = bc; best[L][id] = bd; } }
#endif
    bool allok = true;
    function<void(int, int, int, size_t, size_t, size_t, vector<pair<int, I128>> &)> walk = [&](int a, int b, int c, size_t i, size_t j, size_t k, vector<pair<int, I128>> &p) { int L = li(a, b, c); size_t id = ((i << b) + j << c) + k; int S = st[L][id]; int sa = lv[0] - a, sb = lv[1] - b, sc = lv[2] - c; I128 l[3] = {Bd[0][i << sa], Bd[1][j << sb], Bd[2][k << sc]}, h[3] = {Bd[0][(i + 1) << sa], Bd[1][(j + 1) << sb], Bd[2][(k + 1) << sc]};
      if (S == 1 || S == 3) { Leaf lf; for (int d = 0; d < 3; d++) { lf.lo[d] = l[d]; lf.hi[d] = h[d]; } lf.path = p; lf.drop = S == 3; lf.why = S == 3 ? dropr(l[0], l[1]) : 0; leaves.push_back(lf); return; }
#if FORM == 3
      int d = best[L][id]; if (d < 0) { if (rec > 0) { int lv2[3]; needlev(l, h, lv2); if (lv2[0] + lv2[1] + lv2[2] == 0) lv2[0] = lv2[1] = lv2[2] = 1; if (!solve(l, h, p, lv2, rec - 1)) allok = false; } else { allok = false; unres++; Leaf lf; for (int e = 0; e < 3; e++) { lf.lo[e] = l[e]; lf.hi[e] = h[e]; } lf.path = p; lf.drop = false; lf.why = -1; leaves.push_back(lf); } return; }
#else
      int d = best[L][id]; if (d < 0) { if (rec > 0) { int lv2[3] = {2, 2, 2}; if (!solve(l, h, p, lv2, rec - 1)) allok = false; } else { allok = false; unres++; Leaf lf; for (int e = 0; e < 3; e++) { lf.lo[e] = l[e]; lf.hi[e] = h[e]; } lf.path = p; lf.drop = false; lf.why = -1; leaves.push_back(lf); } return; }
#endif
      I128 m = (l[d] + h[d]) >> 1; p.push_back({d, m}); size_t x[3] = {i, j, k}; int n[3] = {a, b, c}; n[d]++; x[d] *= 2; walk(n[0], n[1], n[2], x[0], x[1], x[2], p); x[d]++; walk(n[0], n[1], n[2], x[0], x[1], x[2], p); p.pop_back(); };
    walk(0, 0, 0, 0, 0, 0, path); return allok; };
#if FORM == 3
  { int lv0[3]; needlev(CLO, CHI, lv0); solve(CLO, CHI, {}, lv0, 2); }
#else
  solve(CLO, CHI, {}, LV, 2);
#endif
  double T_1 = now(); int nl = 0, nd = 0, nf = 0, nt1 = 0; for (auto &l : leaves) { if (l.drop) nd++; else if (l.why < 0) nf++; else nl++; }
  fprintf(stderr, "search %.1f s, tests %ld, leaves %d, dropped %d, open %d\n", T_1 - T_0, ntest, nl, nd, nf);
#if FORM == 3
  if (getenv("LEAFTXT")) { FILE *lt = fopen(getenv("LEAFTXT"), "w"); for (auto &l : leaves) fprintf(lt, "%.9g %.9g %.9g %.9g %.9g %.9g %d\n", D2(l.lo[0]), D2(l.hi[0]), D2(l.lo[1]), D2(l.hi[1]), D2(l.lo[2]), D2(l.hi[2]), l.why < 0 ? -1 : (int)l.drop); fclose(lt); }
  if (getenv("MAXLEAVES") && nl > atoi(getenv("MAXLEAVES"))) { printf("%s c%d %s seed %d cell %s leaves %d T1 0 drop %d open %d xfail 0 BIG search %.1f s exact 0 s tests %ld incons %d lost %d\n", C.cls.c_str(), C.ci, C.key.c_str(), seed, idx.c_str(), nl, nd, nf, T_1 - T_0, ntest, incons, lost); return 6; }
#endif
  if (!strcmp(outf, "-")) { int hist[3][16] = {{0}}; for (auto &l : leaves) if (!l.drop) { int n[3] = {0, 0, 0}; for (auto &p : l.path) n[p.first]++; for (int d = 0; d < 3; d++) hist[d][min(15, n[d])]++; } for (int d = 0; d < 3; d++) { fprintf(stderr, "dim %d:", d); for (int i = 0; i < 12; i++) fprintf(stderr, " %d", hist[d][i]); fprintf(stderr, "\n"); }
    printf("%s c%d %s seed %d cell %s leaves %d drop %d open %d search %.1f s tests %ld incons %d lost %d\n", C.cls.c_str(), C.ci, C.key.c_str(), seed, idx.c_str(), nl, nd, nf, T_1 - T_0, ntest, incons, lost); return 0; }
  // ---------- exact records ----------
  FILE *o = fopen(outf, "w"); if (!o) return 2; XW XWk; int xfail = 0, regrow = 0; double wmaxr = 0; string rootj = "{\"cls\": \"" + C.cls + "\", \"ci\": " + to_string(C.ci) + ", \"key\": \"" + C.key + "\", \"seed\": " + to_string(seed) + ", \"branch\": \"" + branch + "\", \"chart\": \"chart_" + C.cls + "_c" + to_string(C.ci) + "_" + C.key + ".json\", \"g\": " + to_string(C.g) + ", \"a\": " + to_string(C.a) + "}";
  auto j3 = [&](const I128 *v) { return "[" + i128s(v[0]) + ", " + i128s(v[1]) + ", " + i128s(v[2]) + "]"; };
  string basej = "{\"idx\": " + idx + ", \"sig\": [\"" + cf[0] + "\", \"" + cf[1] + "\"], \"r\": [\"" + cf[2] + "\", \"" + cf[3] + "\"], \"tau\": [\"" + cf[4] + "\", \"" + cf[5] + "\"], \"lo\": " + j3(CLO) + ", \"hi\": " + j3(CHI) + "}";
  auto mz = [](M &m, I128 v) { mpz_set_str(m.z, i128s(v).c_str(), 10); };
#if FORM == 3
  int halved = 0, nrec = 0;
  function<void(const Leaf &, int)> put = [&](const Leaf &l, int dep) { string pj = "["; for (size_t i = 0; i < l.path.size(); i++) pj += (i ? ", [" : "[") + to_string(l.path[i].first) + ", " + i128s(l.path[i].second) + "]"; pj += "]"; string tj = "{\"lo\": " + j3(l.lo) + ", \"hi\": " + j3(l.hi) + ", \"path\": " + pj + "}";
#else
  for (auto &l : leaves) { string pj = "["; for (size_t i = 0; i < l.path.size(); i++) pj += (i ? ", [" : "[") + to_string(l.path[i].first) + ", " + i128s(l.path[i].second) + "]"; pj += "]"; string tj = "{\"lo\": " + j3(l.lo) + ", \"hi\": " + j3(l.hi) + ", \"path\": " + pj + "}";
#endif
    if (l.drop) { // exact window test: 19 slo^12 > 1 or rlo^6 slo^12 > wmax
      M s, r, a, b2, p1; mz(s, l.lo[0]); mz(r, l.lo[1]); auto fr = [&](const string &q, M &n, M &d) { size_t p = q.find('/'); mpz_set_str(n.z, q.substr(0, p).c_str(), 10); mpz_set_str(d.z, p == string::npos ? "1" : q.substr(p + 1).c_str(), 10); }; M s12, r6, n, d; mpz_pow_ui(s12.z, s.z, 12); mpz_pow_ui(r6.z, r.z, 6); bool ex = false; bool hi = false; M sn, sd; fr(win[2], sn, sd); mpz_mul(a.z, s.z, sd.z); mpz_mul_2exp(b2.z, sn.z, 80); hi = mpz_cmp(a.z, b2.z) >= 0;
      if (l.why == 1) { fr(win[3], n, d); mpz_mul(a.z, s12.z, n.z); mpz_set(b2.z, d.z); mpz_mul_2exp(b2.z, b2.z, 960); ex = mpz_cmp(a.z, b2.z) > 0; } else { fr(hi ? win[1] : win[0], n, d); mpz_mul(a.z, r6.z, s12.z); mpz_mul(a.z, a.z, d.z); mpz_mul_2exp(b2.z, n.z, 1440); ex = mpz_cmp(a.z, b2.z) > 0; }
      if (!ex) { fprintf(stderr, "window test not exact\n"); xfail++; }
      if (l.why == 1) fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"DROP_W\", \"reason\": \"R2MIN sig_lo^12 > 1 (rho2 < R2MIN)\", \"r2min\": \"%s\", \"wmax\": null}\n", rootj.c_str(), basej.c_str(), tj.c_str(), win[3].c_str());
      else fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"DROP_W\", \"reason\": \"%s\", \"wmax\": \"%s\", \"sigcut\": %s}\n", rootj.c_str(), basej.c_str(), tj.c_str(), hi ? "r_lo^6 sig_lo^12 > WMAXHI (sig_lo >= SIGCUT)" : "r_lo^6 sig_lo^12 > WMAX", (hi ? win[1] : win[0]).c_str(), hi ? ("\"" + win[2] + "\"").c_str() : "null");
#if FORM == 3
      return; }
    if (l.why < 0) { fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"CERT_FAIL\", \"worst\": null}\n", rootj.c_str(), basej.c_str(), tj.c_str()); return; }
#else
      continue; }
    if (l.why < 0) { fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"CERT_FAIL\", \"worst\": null}\n", rootj.c_str(), basej.c_str(), tj.c_str()); continue; }
#endif
    // exact chart box
    XD D; M a, b2, c2, clo[3], chi[3]; mz(a, l.lo[0]); mpz_pow_ui(a.z, a.z, C.g); mpz_mul_2exp(a.z, a.z, 80 * (C.a + 1)); mz(b2, l.hi[1]); mpz_pow_ui(b2.z, b2.z, C.a); mpz_mul_2exp(b2.z, b2.z, 80 * C.g); mpz_fdiv_q(clo[0].z, a.z, b2.z);
    mz(a, l.hi[0]); mpz_pow_ui(a.z, a.z, C.g); mpz_mul_2exp(a.z, a.z, 80 * (C.a + 1)); mz(b2, l.lo[1]); mpz_pow_ui(b2.z, b2.z, C.a); mpz_mul_2exp(b2.z, b2.z, 80 * C.g); mpz_cdiv_q(chi[0].z, a.z, b2.z); for (int d = 1; d < 3; d++) { mz(clo[d], l.lo[d]); mz(chi[d], l.hi[d]); }
    Box B; for (int d = 0; d < 3; d++) { mpz_add(a.z, clo[d].z, chi[d].z); mpz_fdiv_q_2exp(D.pc[d].z, a.z, 1); mpz_sub(a.z, chi[d].z, clo[d].z); mpz_add_ui(a.z, a.z, 1); mpz_fdiv_q_2exp(D.h[d].z, a.z, 1); B.p[d] = mpz_get_d(D.pc[d].z) / S80; B.h[d] = mpz_get_d(D.h[d].z) / S80; }
#if FORM == 3
    cd xs[LW][6]; bool ok[LW]; Cert ce; double sm = pow(B.p[0] * pow(B.p[1], C.a), 1.0 / C.g); bool good = guess(sm, B.p[1], B.p[2], B.p, xs[0]); if (good) testB(C, W, 1, &B, xs, ok, &ce); auto halve = [&]() { // the direction whose two halves have the smaller worst ratio
      double br = 1e301; int bd = 0; for (int d = 0; d < 3; d++) { if (l.hi[d] - l.lo[d] < 4) continue; I128 m = (l.lo[d] + l.hi[d]) >> 1; double w = 0; for (int e = 0; e < 2; e++) { double a_[3], b_[3]; for (int q = 0; q < 3; q++) { a_[q] = D2(q == d && e ? m : l.lo[q]); b_[q] = D2(q == d && !e ? m : l.hi[q]); } Box B2; mkbox(a_[0], b_[0], a_[1], b_[1], a_[2], b_[2], B2); double sm2 = pow(B2.p[0] * pow(B2.p[1], C.a), 1.0 / C.g); cd x2[LW][6]; bool k2[LW]; Cert c2_; if (guess(sm2, B2.p[1], B2.p[2], B2.p, x2[0])) { testB(C, W, 1, &B2, x2, k2, &c2_); w = max(w, c2_.ratio); } else w = 1e300; } if (w < br) { br = w; bd = d; } }
      I128 m = (l.lo[bd] + l.hi[bd]) >> 1; Leaf l1 = l, l2 = l; l1.hi[bd] = m; l2.lo[bd] = m; l1.path.push_back({bd, m}); l2.path.push_back({bd, m}); halved++; for (Leaf *q : {&l1, &l2}) { int w = dropr(q->lo[0], q->lo[1]); if (w) { q->drop = true; q->why = w; } put(*q, dep + 1); } };
    if (!good || !ok[0]) { if (dep < 6) { halve(); return; } xfail++; fprintf(stderr, "leaf lost\n"); fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"CERT_FAIL\", \"worst\": null}\n", rootj.c_str(), basej.c_str(), tj.c_str()); return; }
#else
    cd xs[LW][6]; bool ok[LW]; Cert ce; double sm = pow(B.p[0] * pow(B.p[1], C.a), 1.0 / C.g); bool good = guess(sm, B.p[1], B.p[2], B.p, xs[0]); if (good) testB(C, W, 1, &B, xs, ok, &ce); if (!good || !ok[0]) { xfail++; fprintf(stderr, "leaf lost\n"); continue; }
#endif
    // centre root to 30 digits
    Q p[3], xr[6], xi[6]; for (int d = 0; d < 3; d++) { char *s = mpz_get_str(nullptr, 10, D.pc[d].z); p[d] = strtoflt128(s, 0) / (Q)S80; free(s); } for (int j = 0; j < 6; j++) { xr[j] = ce.x[j].real(); xi[j] = ce.x[j].imag(); } static vector<Q> qr, qi; qr.resize(C.nn); qi.resize(C.nn);
    for (int it = 0; it < 4; it++) { // constants need full precision here
#if FORM == 3
      for (int i = 0; i < C.nF; i++) { if (!C.nC[i]) continue; int a_ = C.A[i], b_ = C.B[i]; switch (C.op[i]) { case 'v': if (a_ < 3) { qr[i] = p[a_]; qi[i] = 0; } else { qr[i] = xr[a_ - 3]; qi[i] = xi[a_ - 3]; } break; case 'c': qr[i] = strtoflt128(C.sr[i].c_str(), 0) / (Q)S80; qi[i] = strtoflt128(C.si[i].c_str(), 0) / (Q)S80; break; case '+': qr[i] = qr[a_] + qr[b_]; qi[i] = qi[a_] + qi[b_]; break; case '-': qr[i] = qr[a_] - qr[b_]; qi[i] = qi[a_] - qi[b_]; break; case '*': { Q x = qr[a_] * qr[b_] - qi[a_] * qi[b_], y = qr[a_] * qi[b_] + qi[a_] * qr[b_]; qr[i] = x; qi[i] = y; break; } case 'n': qr[i] = -qr[a_]; qi[i] = -qi[a_]; break; case 'j': qr[i] = qr[a_]; qi[i] = -qi[a_]; break; } }
#else
      for (int i = 0; i < C.nF; i++) { if (!C.nC[i]) continue; int a_ = C.A[i], b_ = C.B[i]; switch (C.op[i]) { case 'v': if (a_ < 3) { qr[i] = p[a_]; qi[i] = 0; } else { qr[i] = xr[a_ - 3]; qi[i] = xi[a_ - 3]; } break; case 'c': qr[i] = strtoflt128(C.sr[i].c_str(), 0) / (Q)S80; qi[i] = strtoflt128(C.si[i].c_str(), 0) / (Q)S80; break; case '+': qr[i] = qr[a_] + qr[b_]; qi[i] = qi[a_] + qi[b_]; break; case '-': qr[i] = qr[a_] - qr[b_]; qi[i] = qi[a_] - qi[b_]; break; case '*': { Q x = qr[a_] * qr[b_] - qi[a_] * qi[b_], y = qr[a_] * qi[b_] + qi[a_] * qr[b_]; qr[i] = x; qi[i] = y; break; } case 'n': qr[i] = -qr[a_]; qi[i] = -qi[a_]; break; } }
#endif
      for (int j = 0; j < 6; j++) { Q dr = 0, di = 0; for (int i = 0; i < 6; i++) { Q yr = ce.Y0[j][i].real(), yi = ce.Y0[j][i].imag(), fr = qr[C.F[i]], fi = qi[C.F[i]]; dr += yr * fr - yi * fi; di += yr * fi + yi * fr; } xr[j] -= dr; xi[j] -= di; } }
    for (int j = 0; j < 6; j++) { setq(D.cR[j], xr[j]); setq(D.cI[j], xi[j]); for (int t = 0; t < 3; t++) { setd(D.v[j][t], ce.v[j][t].real()); setd(D.v[6 + j][t], ce.v[j][t].imag()); }
      for (int i = 0; i < 6; i++) { setd(D.Y[j][i], ce.Y0[j][i].real()); setd(D.Y[j][6 + i], -ce.Y0[j][i].imag()); setd(D.Y[6 + j][i], ce.Y0[j][i].imag()); setd(D.Y[6 + j][6 + i], ce.Y0[j][i].real()); for (int t = 0; t < 3; t++) { cd y = ce.Y1[t][j][i]; setd(D.Y1[t][j][i], y.real()); setd(D.Y1[t][j][6 + i], -y.imag()); setd(D.Y1[t][6 + j][i], y.imag()); setd(D.Y1[t][6 + j][6 + i], y.real()); } } }
#if FORM == 3
    double worst = 0, kc = 0, kr = 0; bool t1 = false, xok = false; for (int a_ = 0; a_ < 12; a_++) { mpz_set_d(D.r[a_].z, ceil(ce.r[a_] * S80)); mpz_add_ui(D.r[a_].z, D.r[a_].z, 2); }
    int ft = 0; for (; ft < 14 && !xok; ft++) { xok = xcheck(C, D, XWk, worst, &t1, &kc, &kr); if (xok) break; if (!(worst < 50)) break; for (int a_ = 0; a_ < 12; a_++) { M u; mpz_mul_ui(u.z, XLHS[a_].z, 1035); mpz_fdiv_q_ui(u.z, u.z, 1000); mpz_fdiv_q_2exp(u.z, u.z, 80); mpz_add_ui(u.z, u.z, 1); if (mpz_cmp(u.z, D.r[a_].z) > 0) D.r[a_] = u; } } if (ft > 0) regrow++;
    if (!xok) { if (dep < 6) { halve(); return; } xfail++; fprintf(stderr, "exact test fails, worst %.4f (float %.4f)\n", worst, ce.ratio); fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"CERT_FAIL\", \"worst\": %.6g}\n", rootj.c_str(), basej.c_str(), tj.c_str(), worst); return; }
    wmaxr = max(wmaxr, worst); nrec++; if (t1) nt1++;
#else
    double worst = 0, kc = 0, kr = 0; bool t1 = false, xok = false; double fac[6] = {1, 1.15, 1.4, 1.8, 2.5, 4}; int ft = 0; for (; ft < 6 && !xok; ft++) { for (int a_ = 0; a_ < 12; a_++) { mpz_set_d(D.r[a_].z, ceil(ce.r[a_] * fac[ft] * S80)); mpz_add_ui(D.r[a_].z, D.r[a_].z, 2); } xok = xcheck(C, D, XWk, worst, &t1, &kc, &kr); } if (ft > 1) regrow++;
    if (!xok) { xfail++; fprintf(stderr, "exact test fails, worst %.4f (float %.4f)\n", worst, ce.ratio); fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"status\": \"CERT_FAIL\", \"worst\": %.6g}\n", rootj.c_str(), basej.c_str(), tj.c_str(), worst); continue; }
    wmaxr = max(wmaxr, worst); if (t1) nt1++;
#endif
    // bounds of E, D35, B and the kill angle at the centre
    auto bnd = [&](int j) { string s = "["; for (int pa = 0; pa < 2; pa++) { M li_, u, x1; mpz_set_ui(li_.z, 0); for (int t = 0; t < 3; t++) { mpz_abs(u.z, D.v[6 * pa + j][t].z); mpz_addmul(li_.z, u.z, D.h[t].z); } mpz_cdiv_q_2exp(li_.z, li_.z, 80); mpz_add(li_.z, li_.z, D.r[6 * pa + j].z); const M &cc = pa ? D.cI[j] : D.cR[j]; mpz_sub(x1.z, cc.z, li_.z); char bf[80]; snprintf(bf, 80, "%s%.17g", pa ? ", " : "", mpz_get_d(x1.z) / S80); s += bf; mpz_add(x1.z, cc.z, li_.z); snprintf(bf, 80, ", %.17g", mpz_get_d(x1.z) / S80); s += bf; } return s + "]"; };
    double xrd[6], xid[6]; for (int j = 0; j < 6; j++) { xrd[j] = (double)xr[j]; xid[j] = (double)xi[j]; } evalP<double>(C, B.p, xrd, xid, W.re.data(), W.im.data(), &C.nK, C.nn); cd ka(W.re[C.K[0]], W.im[C.K[0]]), kb(W.re[C.K[1]], W.im[C.K[1]]); double t1c = abs(ka) * abs(kb) > 0 ? fabs((ka * conj(kb)).imag()) / (abs(ka) * abs(kb)) : 0;
    auto arr = [&](const M *m, int n) { string s = "["; for (int i = 0; i < n; i++) { if (i) s += ", "; s += ms(m[i]); } return s + "]"; };
    string v = "[", y = "[", y1 = "["; for (int i = 0; i < 12; i++) { v += (i ? ", " : "") + arr(D.v[i], 3); y += (i ? ", " : "") + arr(D.Y[i], 12); } v += "]"; y += "]"; for (int t = 0; t < 3; t++) { y1 += t ? ", [" : "["; for (int i = 0; i < 12; i++) y1 += (i ? ", " : "") + arr(D.Y1[t][i], 12); y1 += "]"; } y1 += "]";
    string kj; { char bf[200]; if (t1) { snprintf(bf, 200, "{\"leaves\": 1, \"killed\": 1, \"margin\": 1.05, \"c\": %.17g, \"rest\": %.17g, \"residue_subcells\": []}", kc, kr); kj = bf; } else { snprintf(bf, 200, ", %.17g, %.17g]]}", kc, kr); char b3[160]; snprintf(b3, 160, "{\"leaves\": 1, \"killed\": 0, \"margin\": 1.05, \"c\": %.17g, \"rest\": %.17g, \"residue_subcells\": [[", kc, kr); kj = string(b3) + arr(D.pc, 3) + ", " + arr(D.h, 3) + bf; } }
#if FORM == 3
    fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"chart_box\": [%s, %s], \"status\": \"%s\", \"D\": {\"k\": 3, \"n\": 6, \"pc\": %s, \"h\": %s, \"cR\": %s, \"cI\": %s, \"V\": %s, \"Y\": %s, \"Y1\": %s, \"rR\": %s, \"rI\": %s}, \"check\": {\"mirror\": \"whole numbers\", \"kcheck_ok\": true, \"worst\": %.17g, \"by\": \"cuts\"}, \"bounds\": {\"E\": %s, \"D35\": %s, \"B\": %s}, \"t1_centre\": %.17g, \"kill\": %s}\n",
#else
    fprintf(o, "{\"fmt\": \"leaf\", \"root\": %s, \"base\": %s, \"tile\": %s, \"chart_box\": [%s, %s], \"status\": \"%s\", \"D\": {\"k\": 3, \"n\": 6, \"pc\": %s, \"h\": %s, \"cR\": %s, \"cI\": %s, \"V\": %s, \"Y\": %s, \"Y1\": %s, \"rR\": %s, \"rI\": %s}, \"check\": {\"mirror\": \"whole numbers\", \"kcheck_ok\": true, \"worst\": %.17g, \"by\": \"cuts\"}, \"bounds\": {\"E\": %s, \"D35\": %s, \"B\": %s}, \"t1_centre\": %.17g, \"kill\": %s}\n",
#endif
            rootj.c_str(), basej.c_str(), tj.c_str(), arr(clo, 3).c_str(), arr(chi, 3).c_str(), t1 ? "T1" : "RESIDUE", arr(D.pc, 3).c_str(), arr(D.h, 3).c_str(), arr(D.cR, 6).c_str(), arr(D.cI, 6).c_str(), v.c_str(), y.c_str(), y1.c_str(), arr(D.r, 6).c_str(), arr(D.r + 6, 6).c_str(), worst, bnd(1).c_str(), bnd(2).c_str(), bnd(0).c_str(), t1c, kj.c_str());
#if FORM == 3
  }; for (auto &l : leaves) put(l, 0); nl = nrec;
#else
  }
#endif
  bool ioerr = ferror(o); ioerr = fclose(o) != 0 || ioerr;
#if FORM == 3
  printf("%s c%d %s seed %d cell %s leaves %d T1 %d drop %d open %d xfail %d regrow %d halved %d worst %.4f search %.1f s exact %.1f s tests %ld incons %d lost %d%s\n", C.cls.c_str(), C.ci, C.key.c_str(), seed, idx.c_str(), nl, nt1, nd, nf, xfail, regrow, halved, wmaxr, T_1 - T_0, now() - T_1, ntest, incons, lost, ioerr ? " IOERR" : "");
#else
  printf("%s c%d %s seed %d cell %s leaves %d T1 %d drop %d open %d xfail %d regrow %d worst %.4f search %.1f s exact %.1f s tests %ld incons %d lost %d%s\n", C.cls.c_str(), C.ci, C.key.c_str(), seed, idx.c_str(), nl, nt1, nd, nf, xfail, regrow, wmaxr, T_1 - T_0, now() - T_1, ntest, incons, lost, ioerr ? " IOERR" : "");
#endif
  return (nf || xfail || ioerr) ? 5 : 0;
}
