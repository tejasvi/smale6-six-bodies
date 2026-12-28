
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include "../../whole_numbers.h"
#include <iostream>
#include <omp.h>
#include <quadmath.h>
#include <sstream>
#include <string>
#include <vector>
namespace kpc {
using namespace std;




















#ifndef NU
#define NU 11
#endif
#define STR1(x) #x
#define XSTR(x) STR1(x)
#ifndef LW
#define LW 8
#endif
typedef double V __attribute__((vector_size(LW * 8)));
typedef long long VI __attribute__((vector_size(LW * 8)));
typedef __int128 I128; typedef __float128 Q; typedef complex<double> cd;
static const double S80 = 1208925819614629174706176.0;
static inline V vs(double x) { V r; for (int i = 0; i < LW; i++) r[i] = x; return r; }
static inline V vabs(V x) { VI m; for (int i = 0; i < LW; i++) m[i] = 0x7fffffffffffffffLL; return (V)((VI)x & m); }
static inline V vmax(V a, V b) { return a > b ? a : b; }
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

struct Root { int seed, eps; Q xr[NU], xi[NU]; };
struct Chart {
  string cls, key, a2typ; int ci = 0, g = 0, a = 0, nn = 0, nF = 0, nS = 0, eps = 0; vector<char> op; vector<int> A, B; vector<double> cr, cii; vector<string> sr, si;
  int F[NU], S[NU * NU], K[2]; double al[NU]; double R0, T0; Q R0q, T0q; vector<Root> roots; vector<char> nX, nC, nK;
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
    if (t == "F") for (int i = 0; i < NU; i++) { if (fscanf(f, "%d", &C.F[i]) != 1) exit(2); }
    else if (t == "S") for (int i = 0; i < NU * NU; i++) { if (fscanf(f, "%d", &C.S[i]) != 1) exit(2); }
    else if (t == "K") { if (fscanf(f, "%d %d", &C.K[0], &C.K[1]) != 2) exit(2); }
    else if (t == "A") for (int i = 0; i < NU; i++) { if (fscanf(f, "%s", b2) != 1) exit(2); C.al[i] = frac(b2); }
    else if (t == "P") { if (fscanf(f, "%s", b2) != 1) exit(2); C.R0q = strtoflt128(b2, 0); C.R0 = (double)C.R0q; if (fscanf(f, "%s", b2) != 1) exit(2); C.T0q = strtoflt128(b2, 0); C.T0 = (double)C.T0q; }
    else if (t == "T") { if (fscanf(f, "%s %d", b2, &C.eps) != 2) exit(2); C.a2typ = b2; }
    else if (t == "root") { Root R; if (fscanf(f, "%d %d", &R.seed, &R.eps) != 2) exit(2);
      for (int j = 0; j < NU; j++) { if (fscanf(f, "%s %s", b1, b2) != 2) exit(2); Q sc = powq(C.R0q, (Q)0 + (Q)C.al[j]); 

        R.xr[j] = strtoflt128(b1, 0) / sc; R.xi[j] = strtoflt128(b2, 0) / sc; } C.roots.push_back(R); }
  }
  fclose(f);
  auto mark = [&](vector<char> &m, int n) { vector<int> st{n}; while (!st.empty()) { int x = st.back(); st.pop_back(); if (m[x]) continue; m[x] = 1; char o = C.op[x]; if (o == 'c' || o == 'v') continue; st.push_back(C.A[x]); if (o != 'n' && o != 'j') st.push_back(C.B[x]); } };
  C.nX.assign(C.nn, 0); C.nC.assign(C.nn, 0); C.nK.assign(C.nn, 0);
  for (int i = 0; i < NU * NU; i++) mark(C.nX, C.S[i]); for (int i = 0; i < NU; i++) mark(C.nC, C.F[i]); mark(C.nK, C.K[0]); mark(C.nK, C.K[1]);
  return C;
}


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
static bool inv6(cd M[NU][NU], cd I[NU][NU]) {
  for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) I[i][j] = i == j ? 1.0 : 0.0;
  for (int c = 0; c < NU; c++) {
    int p = c; double b = 0; for (int r = c; r < NU; r++) { double n = norm(M[r][c]); if (n > b) { b = n; p = r; } }
    if (!(b > 1e-280)) return false;
    if (p != c) for (int j = 0; j < NU; j++) { swap(M[p][j], M[c][j]); swap(I[p][j], I[c][j]); }
    cd d = 1.0 / M[c][c]; for (int j = 0; j < NU; j++) { M[c][j] *= d; I[c][j] *= d; }
    for (int r = 0; r < NU; r++) if (r != c) { cd f = M[r][c]; if (f == 0.0) continue; for (int j = 0; j < NU; j++) { M[r][j] -= f * M[c][j]; I[r][j] -= f * I[c][j]; } }
  }
  return true;
}

struct Work { vector<double> re, im; vector<V> vr, vi; Work(int n) : re(n), im(n), vr(n), vi(n) {} };
static bool newton1(const Chart &C, Work &W, const double *p, cd *x, cd Y[NU][NU], double &dxn, bool upd) {
  double xr[NU], xi[NU]; for (int j = 0; j < NU; j++) { xr[j] = x[j].real(); xi[j] = x[j].imag(); }
  evalP<double>(C, p, xr, xi, W.re.data(), W.im.data(), nullptr, C.nS);
  cd J[NU][NU]; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) J[i][j] = cd(W.re[C.S[NU * i + j]], W.im[C.S[NU * i + j]]);
  if (!inv6(J, Y)) return false;
  dxn = 0; if (upd) for (int j = 0; j < NU; j++) { cd d = 0; for (int i = 0; i < NU; i++) d += Y[j][i] * cd(W.re[C.F[i]], W.im[C.F[i]]); x[j] -= d; dxn = max(dxn, abs(d)); }
  return isfinite(dxn);
}
static bool newton(const Chart &C, Work &W, const double *p, cd *x, cd Y[NU][NU], double *corr = nullptr) {
  double d = 0, tot = 0, prev = 1e300; for (int it = 0; it < 30; it++) { if (!newton1(C, W, p, x, Y, d, true)) return false; tot += d; double s = 0; for (int j = 0; j < NU; j++) s = max(s, abs(x[j]));
    if (d < 1e-13 * (1 + s)) { if (corr) *corr = tot; return true; } if (it > 6 && d > prev) { if (d < 1e-10 * (1 + s)) { if (corr) *corr = tot; return true; } return false; } prev = d; }
  return false;
}

static void lin(const Chart &C, const double *p, const cd *x, const cd V0[NU][3], const vector<char> &need, int upto, vector<cd> &c, vector<cd> &l) {
  c.resize(C.nn); l.resize(3 * C.nn);
  for (int i = 0; i < upto; i++) { if (!need[i]) continue; int a = C.A[i], b = C.B[i]; cd *L = &l[3 * i];
    switch (C.op[i]) {
      case 'v': if (a < 3) { c[i] = p[a]; for (int t = 0; t < 3; t++) L[t] = t == a ? 1.0 : 0.0; } else { c[i] = x[a - 3]; for (int t = 0; t < 3; t++) L[t] = V0[a - 3][t]; } break;
      case 'c': c[i] = cd(C.cr[i], C.cii[i]); L[0] = L[1] = L[2] = 0; break;
      case '+': c[i] = c[a] + c[b]; for (int t = 0; t < 3; t++) L[t] = l[3 * a + t] + l[3 * b + t]; break;
      case '-': c[i] = c[a] - c[b]; for (int t = 0; t < 3; t++) L[t] = l[3 * a + t] - l[3 * b + t]; break;
      case '*': { cd ca = c[a], cb = c[b]; for (int t = 0; t < 3; t++) L[t] = ca * l[3 * b + t] + cb * l[3 * a + t]; c[i] = ca * cb; break; }
      case 'n': c[i] = -c[a]; for (int t = 0; t < 3; t++) L[t] = -l[3 * a + t]; break;
      default: fprintf(stderr, "conj in rows\n"); exit(3); } }
}
struct Pt { cd x[NU]; cd v[NU][3]; double p[3]; bool ok = false; };
static vector<char> ALLN;
static bool tangent(const Chart &C, const double *p, const cd *x, const cd Y[NU][NU], cd v[NU][3]) {
  static thread_local vector<cd> c, l; cd z[NU][3]; for (auto &r : z) for (auto &e : r) e = 0; lin(C, p, x, z, C.nC, C.nF, c, l);
  for (int j = 0; j < NU; j++) for (int t = 0; t < 3; t++) { cd s = 0; for (int i = 0; i < NU; i++) s += Y[j][i] * l[3 * C.F[i] + t]; v[j][t] = -s; } return true;
}
static bool settle(const Chart &C, Work &W, Pt &P) { cd Y[NU][NU]; if (!newton(C, W, P.p, P.x, Y)) { P.ok = false; return false; } tangent(C, P.p, P.x, Y, P.v); P.ok = true; return true; }

static bool track(const Chart &C, Work &W, Pt &P, const double *q, int &steps) {
  double s = 0, ds = 1.0; double p0[3] = {P.p[0], P.p[1], P.p[2]}; int n = 0;
  while (s < 1) {
    if (++n > 4000) return false; double s2 = min(1.0, s + ds); Pt R = P; double d[3]; for (int t = 0; t < 3; t++) { R.p[t] = p0[t] + (q[t] - p0[t]) * s2; d[t] = R.p[t] - P.p[t]; }
    if (s2 >= 1) for (int t = 0; t < 3; t++) R.p[t] = q[t];
    double mv = 0, sc = 0; for (int j = 0; j < NU; j++) { cd e = 0; for (int t = 0; t < 3; t++) e += P.v[j][t] * d[t]; R.x[j] += e; mv = max(mv, abs(e)); sc = max(sc, abs(P.x[j])); }
    double co = 0; cd Y[NU][NU]; bool ok = newton(C, W, R.p, R.x, Y, &co) && co < 0.02 * (sc + 1e-3) && mv < 0.25 * (sc + 1e-3) && (co < 0.3 * mv + 1e-9 * (1 + sc));
    steps++;
    if (!ok) { ds *= 0.5; if (ds < 1e-7) return false; continue; }
    tangent(C, R.p, R.x, Y, R.v); R.ok = true; P = R; s = s2; if (co < 0.05 * mv + 1e-10) ds *= 1.7;
  }
  return true;
}


struct T { V c, l[3], q[6], e, lm, tot; };
struct Z { T r, i; };
static const int PS[6] = {0, 0, 0, 1, 1, 2}, PT[6] = {0, 1, 2, 1, 2, 2};
struct HB { V h[3], hh[6]; };
static inline void fin(T &t, const HB &H) { V a = vabs(t.l[0]) * H.h[0] + vabs(t.l[1]) * H.h[1] + vabs(t.l[2]) * H.h[2]; V b = vabs(t.q[0]) * H.hh[0]; for (int p = 1; p < 6; p++) b += vabs(t.q[p]) * H.hh[p]; t.lm = a; t.tot = a + b + t.e; }
static inline V rest(const T &a, const T &b) { return vabs(a.c) * b.e + vabs(b.c) * a.e + a.tot * b.tot - a.lm * b.lm; }
static inline void mulacc(const T &a, const T &b, T &r, double sg) {
  if (sg > 0) { r.c += a.c * b.c; for (int t = 0; t < 3; t++) r.l[t] += a.c * b.l[t] + b.c * a.l[t]; for (int p = 0; p < 6; p++) { int s = PS[p], t = PT[p]; V x = a.l[s] * b.l[t]; if (s != t) x += a.l[t] * b.l[s]; r.q[p] += a.c * b.q[p] + b.c * a.q[p] + x; } }
  else { r.c -= a.c * b.c; for (int t = 0; t < 3; t++) r.l[t] -= a.c * b.l[t] + b.c * a.l[t]; for (int p = 0; p < 6; p++) { int s = PS[p], t = PT[p]; V x = a.l[s] * b.l[t]; if (s != t) x += a.l[t] * b.l[s]; r.q[p] -= a.c * b.q[p] + b.c * a.q[p] + x; } }
  r.e += rest(a, b);
}
static inline void zero(T &t) { V z = vs(0); t.c = z; for (auto &x : t.l) x = z; for (auto &x : t.q) x = z; t.e = z; }
static void evalT(const Chart &C, const V *pc, const HB &H, const V *xr, const V *xi, const V v[2 * NU][3], const V *rr, const V *ri, bool withr, vector<Z> &N, const vector<char> &need, int upto) {
  V z = vs(0);
  for (int i = 0; i < upto; i++) { if (!need[i]) continue; int a = C.A[i], b = C.B[i]; Z &R = N[i];
    switch (C.op[i]) {
      case 'v': zero(R.r); zero(R.i); if (a < 3) { R.r.c = pc[a]; R.r.l[a] = vs(1); } else { int j = a - 3; R.r.c = xr[j]; R.i.c = xi[j]; for (int t = 0; t < 3; t++) { R.r.l[t] = v[j][t]; R.i.l[t] = v[NU + j][t]; } if (withr) { R.r.e = rr[j]; R.i.e = ri[j]; } } fin(R.r, H); fin(R.i, H); break;
      case 'c': zero(R.r); zero(R.i); R.r.c = vs(C.cr[i]); R.i.c = vs(C.cii[i]); fin(R.r, H); fin(R.i, H); break;
      case '+': case '-': { const Z &P = N[a], &O = N[b]; bool m = C.op[i] == '-';
        auto f = [&](const T &x, const T &y, T &r) { if (m) { r.c = x.c - y.c; for (int t = 0; t < 3; t++) r.l[t] = x.l[t] - y.l[t]; for (int p = 0; p < 6; p++) r.q[p] = x.q[p] - y.q[p]; } else { r.c = x.c + y.c; for (int t = 0; t < 3; t++) r.l[t] = x.l[t] + y.l[t]; for (int p = 0; p < 6; p++) r.q[p] = x.q[p] + y.q[p]; } r.e = x.e + y.e; fin(r, H); };
        f(P.r, O.r, R.r); f(P.i, O.i, R.i); break; }
      case '*': { const Z &P = N[a], &O = N[b]; zero(R.r); zero(R.i); mulacc(P.r, O.r, R.r, 1); mulacc(P.i, O.i, R.r, -1); mulacc(P.r, O.i, R.i, 1); mulacc(P.i, O.r, R.i, 1); fin(R.r, H); fin(R.i, H); break; }
      case 'n': case 'j': { const Z &P = N[a]; R = P; auto g = [&](T &r) { r.c = z - r.c; for (auto &x : r.l) x = z - x; for (auto &x : r.q) x = z - x; }; if (C.op[i] == 'n') g(R.r); g(R.i); break; } } }
}
struct Box { double p[3], h[3]; };
struct Cert { cd x[NU]; cd Y0[NU][NU], Y1[3][NU][NU], v[NU][3]; double r[2 * NU]; double ratio; };
static bool KMODE = false; static double R6LO = 0, R6HI = 1e300; static double THETA = 0.97; static double GROW = 1.25; static long NEVAL = 0;

static void testB(const Chart &C, Work &W, int n, const Box *bx, cd x[][NU], bool *ok, Cert *cert) {
  static thread_local vector<Z> NC, NX; NC.resize(C.nn); NX.resize(C.nn);
  static thread_local vector<cd> c, l;
  V pc[3], xr[NU], xi[NU], v[2 * NU][3]; HB H; T Yr[NU][NU], Yi[NU][NU]; bool good[LW];
  for (int q = 0; q < LW; q++) { int k = q < n ? q : 0; const Box &b = bx[k]; cd Y[NU][NU]; cd xx[NU]; for (int j = 0; j < NU; j++) xx[j] = x[k][j]; bool g = true;
    if (q < n) { g = newton(C, W, b.p, xx, Y); if (g) for (int j = 0; j < NU; j++) x[k][j] = xx[j]; } else { g = good[0]; if (g) { double d; g = newton1(C, W, b.p, xx, Y, d, false); } }
    good[q] = g; if (!g) { for (int j = 0; j < NU; j++) { xx[j] = 1; for (int i = 0; i < NU; i++) Y[j][i] = 0; } }
    cd vv[NU][3], Y1[3][NU][NU]; if (g) { tangent(C, b.p, xx, Y, vv); lin(C, b.p, xx, vv, C.nX, C.nS, c, l);
      for (int t = 0; t < 3; t++) { cd YJ[NU][NU]; for (int a = 0; a < NU; a++) for (int j = 0; j < NU; j++) { cd s = 0; for (int i = 0; i < NU; i++) s += Y[a][i] * l[3 * C.S[NU * i + j] + t]; YJ[a][j] = s; }
        for (int a = 0; a < NU; a++) for (int j = 0; j < NU; j++) { cd s = 0; for (int i = 0; i < NU; i++) s += YJ[a][i] * Y[i][j]; Y1[t][a][j] = -s; } } }
    else { for (auto &r : vv) for (auto &e : r) e = 0; for (auto &m : Y1) for (auto &r : m) for (auto &e : r) e = 0; }
    for (int t = 0; t < 3; t++) { pc[t][q] = b.p[t]; H.h[t][q] = b.h[t]; }
    for (int j = 0; j < NU; j++) { xr[j][q] = xx[j].real(); xi[j][q] = xx[j].imag(); for (int t = 0; t < 3; t++) { v[j][t][q] = vv[j][t].real(); v[NU + j][t][q] = vv[j][t].imag(); }
      for (int i = 0; i < NU; i++) { Yr[j][i].c[q] = Y[j][i].real(); Yi[j][i].c[q] = Y[j][i].imag(); for (int t = 0; t < 3; t++) { Yr[j][i].l[t][q] = Y1[t][j][i].real(); Yi[j][i].l[t][q] = Y1[t][j][i].imag(); } } }
    if (cert && q < n) { for (int j = 0; j < NU; j++) { cert[k].x[j] = xx[j]; for (int i = 0; i < NU; i++) { cert[k].Y0[j][i] = Y[j][i]; for (int t = 0; t < 3; t++) cert[k].Y1[t][j][i] = Y1[t][j][i]; } for (int t = 0; t < 3; t++) cert[k].v[j][t] = vv[j][t]; } } }
  for (int p = 0; p < 6; p++) H.hh[p] = H.h[PS[p]] * H.h[PT[p]];
  for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { for (int p = 0; p < 6; p++) Yr[a][b].q[p] = Yi[a][b].q[p] = vs(0); Yr[a][b].e = Yi[a][b].e = vs(0); fin(Yr[a][b], H); fin(Yi[a][b], H); }
  evalT(C, pc, H, xr, xi, v, nullptr, nullptr, false, NC, C.nC, C.nF); NEVAL += n;
  V YF[2 * NU]; for (int a = 0; a < NU; a++) { T sr, si; zero(sr); zero(si); for (int k = 0; k < NU; k++) { const Z &F = NC[C.F[k]]; mulacc(Yr[a][k], F.r, sr, 1); mulacc(Yi[a][k], F.i, sr, -1); mulacc(Yi[a][k], F.r, si, 1); mulacc(Yr[a][k], F.i, si, 1); }
    fin(sr, H); fin(si, H); YF[a] = vabs(sr.c) + sr.tot; YF[NU + a] = vabs(si.c) + si.tot; }
  V r[2 * NU]; for (int a = 0; a < 2 * NU; a++) r[a] = YF[a] * 1.6 + 1e-22;
  bool done[LW], res[LW]; for (int q = 0; q < LW; q++) { done[q] = !good[q] || q >= n; res[q] = false; }
  double ratio[LW]; for (auto &z : ratio) z = 1e300;
  for (int it = 0; it < 12; it++) {
    evalT(C, pc, H, xr, xi, v, r, r + NU, true, NX, C.nX, C.nS); V M[2 * NU][NU];
    for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) { T sr, si; zero(sr); zero(si); for (int k = 0; k < NU; k++) { const Z &F = NX[C.S[NU * k + b]]; mulacc(Yr[a][k], F.r, sr, 1); mulacc(Yi[a][k], F.i, sr, -1); mulacc(Yi[a][k], F.r, si, 1); mulacc(Yr[a][k], F.i, si, 1); }
        if (a == b) sr.c = sr.c - 1.0; fin(sr, H); fin(si, H); M[a][b] = vabs(sr.c) + sr.tot; M[NU + a][b] = vabs(si.c) + si.tot; }
    auto app = [&](const V *u, V *w) { for (int a = 0; a < NU; a++) { V s = YF[a], t = YF[NU + a]; for (int b = 0; b < NU; b++) { s += M[a][b] * u[b] + M[NU + a][b] * u[NU + b]; t += M[NU + a][b] * u[b] + M[a][b] * u[NU + b]; } w[a] = s; w[NU + a] = t; } };
    V w[2 * NU]; app(r, w); bool all = true;
    for (int q = 0; q < n; q++) if (!done[q]) { double m = 0; for (int a = 0; a < 2 * NU; a++) m = max(m, w[a][q] / r[a][q]); if (!(m == m)) m = 1e300; if (m < ratio[q]) ratio[q] = m; if (m < THETA) { done[q] = true; res[q] = true; ratio[q] = m; if (cert) for (int a = 0; a < 2 * NU; a++) cert[q].r[a] = r[a][q]; } else if (m > 1e3 || it == 11) done[q] = true; }

    V u[2 * NU]; for (int a = 0; a < 2 * NU; a++) u[a] = r[a]; double g = it < 6 ? GROW : 1.12; for (int s = 0; s < 40; s++) { app(u, w); for (int a = 0; a < 2 * NU; a++) u[a] = vmax(r[a], w[a] * g); }
    for (int q = 0; q < n; q++) if (!done[q]) { double f = 0; for (int a = 0; a < 2 * NU; a++) f = max(f, u[a][q] / r[a][q]); if (!(f < 1e4)) done[q] = true; }
    for (int a = 0; a < 2 * NU; a++) for (int q = 0; q < LW; q++) if (!done[q]) r[a][q] = u[a][q];
    for (int q = 0; q < n; q++) all = all && done[q]; if (all) break; }
  for (int q = 0; q < n; q++) { ok[q] = res[q]; if (cert) cert[q].ratio = ratio[q]; }
}


struct M { mpz_t z; M() { mpz_init(z); } M(const M &o) { mpz_init_set(z, o.z); } M &operator=(const M &o) { mpz_set(z, o.z); return *this; } ~M() { mpz_clear(z); } };
struct XT { M c, l[3], q[6], e, lm, qm; bool lz = false, qz = false; };
struct XZ { XT r, i; };
struct XC { M h[3], hh[6], base; };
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
struct XD { M pc[3], h[3], cR[NU], cI[NU], v[2 * NU][3], Y[2 * NU][2 * NU], Y1[3][2 * NU][2 * NU], r[2 * NU];  M s[2 * NU]; bool uq = false; };
struct XW { vector<XZ> NC, NX; vector<M> kr, ki; bool init = false; };
static void xeval(const Chart &C, const XD &D, const XC &X, bool withr, vector<XZ> &N, const XW &W, const vector<char> &need, int upto) {
  static thread_local XT t1, t2;
  for (int i = 0; i < upto; i++) { if (!need[i]) continue; int a = C.A[i], b = C.B[i]; XZ &R = N[i];
    switch (C.op[i]) {
      case 'v': xzero(R.r); xzero(R.i); if (a < 3) { R.r.c = D.pc[a]; mpz_set_ui(R.r.l[a].z, 1); mpz_mul_2exp(R.r.l[a].z, R.r.l[a].z, 80); } else { int j = a - 3; R.r.c = D.cR[j]; R.i.c = D.cI[j]; for (int t = 0; t < 3; t++) { R.r.l[t] = D.v[j][t]; R.i.l[t] = D.v[NU + j][t]; } if (withr) { R.r.e = D.r[j]; R.i.e = D.r[NU + j]; } } xfin(R.r, X); xfin(R.i, X); break;
      case 'c': xzero(R.r); xzero(R.i); R.r.c = W.kr[i]; R.i.c = W.ki[i]; break;
      case '+': case '-': { int s = C.op[i] == '+' ? 1 : -1; xadd(N[a].r, N[b].r, R.r, s); xadd(N[a].i, N[b].i, R.i, s); xfin(R.r, X); xfin(R.i, X); break; }
      case '*': xmul(N[a].r, N[b].r, t1, X); xmul(N[a].i, N[b].i, t2, X); xadd(t1, t2, R.r, -1); xfin(R.r, X); xmul(N[a].r, N[b].i, t1, X); xmul(N[a].i, N[b].r, t2, X); xadd(t1, t2, R.i, 1); xfin(R.i, X); break;
      case 'n': R = N[a]; xneg(R.r); xneg(R.i); break;
      case 'j': R = N[a]; xneg(R.i); break; } }
}
static void xmag(const XT &t, mpz_t out) { mpz_abs(out, t.c.z); mpz_add(out, out, t.lm.z); mpz_add(out, out, t.qm.z); mpz_add(out, out, t.e.z); }
static void xctx(const XD &D, XC &X) { static thread_local M s; mpz_set_ui(X.base.z, 1); for (int t = 0; t < 3; t++) { X.h[t] = D.h[t]; mpz_cdiv_q_2exp(s.z, D.h[t].z, 80); mpz_add(X.base.z, X.base.z, s.z); mpz_add_ui(X.base.z, X.base.z, 1); } for (int p = 0; p < 6; p++) { mpz_mul(X.hh[p].z, D.h[PS[p]].z, D.h[PT[p]].z); mpz_cdiv_q_2exp(s.z, X.hh[p].z, 160); mpz_add(X.base.z, X.base.z, s.z); mpz_add_ui(X.base.z, X.base.z, 1); } }

static bool xcheck(const Chart &C, const XD &D, XW &W, double &worst, bool *t1, double *kc, double *krest) {
  if (!W.init) { W.NC.resize(C.nn); W.NX.resize(C.nn); W.kr.resize(C.nn); W.ki.resize(C.nn); for (int i = 0; i < C.nn; i++) if (C.op[i] == 'c') { mpz_set_str(W.kr[i].z, C.sr[i].c_str(), 10); mpz_set_str(W.ki[i].z, C.si[i].c_str(), 10); } W.init = true; }
  XC X; xctx(D, X); xeval(C, D, X, false, W.NC, W, C.nC, C.nF); xeval(C, D, X, true, W.NX, W, C.nX, C.nS);
  static thread_local XT y[2 * NU][2 * NU], acc, t1_, S1; static thread_local M m, lhs, rhs, sc; mpz_set_ui(sc.z, 1); mpz_mul_2exp(sc.z, sc.z, 80);
  for (int a = 0; a < 2 * NU; a++) for (int c = 0; c < 2 * NU; c++) { xzero(y[a][c]); y[a][c].c = D.Y[a][c]; for (int t = 0; t < 3; t++) y[a][c].l[t] = D.Y1[t][a][c]; xfin(y[a][c], X); }
  static thread_local XT NS[2 * NU][2 * NU];
  for (int c = 0; c < 2 * NU; c++) for (int b = 0; b < 2 * NU; b++) { const XZ &z = W.NX[C.S[NU * (c % NU) + (b % NU)]]; bool cr = c < NU, br = b < NU; NS[c][b] = (cr == br) ? z.r : z.i; if (cr && !br) xneg(NS[c][b]); }
  const M *wq = D.uq ? D.s : D.r; bool ok = true; worst = 0;
  for (int a = 0; a < 2 * NU; a++) { xzero(acc); for (int c = 0; c < 2 * NU; c++) { const XZ &F = W.NC[C.F[c % NU]]; xmul(y[a][c], c < NU ? F.r : F.i, t1_, X); xadd(acc, t1_, acc, 1); } xfin(acc, X); xmag(acc, m.z); mpz_mul_2exp(lhs.z, m.z, 80); if (D.uq) mpz_set_ui(lhs.z, 0);
    for (int b = 0; b < 2 * NU; b++) { xzero(acc); for (int c = 0; c < 2 * NU; c++) { xmul(y[a][c], NS[c][b], t1_, X); xadd(acc, t1_, acc, 1); } xneg(acc); if (a == b) mpz_add(acc.c.z, acc.c.z, sc.z); xfin(acc, X); xmag(acc, m.z); mpz_addmul(lhs.z, m.z, wq[b].z); }
    mpz_mul_2exp(rhs.z, wq[a].z, 80); if (mpz_cmp(lhs.z, rhs.z) >= 0 || mpz_sgn(wq[a].z) <= 0 || mpz_sgn(D.r[a].z) <= 0) ok = false; worst = max(worst, mpz_get_d(lhs.z) / mpz_get_d(rhs.z)); }
  if (t1) {
    vector<char> nd(C.nn, 0); for (int i = 0; i < C.nn; i++) nd[i] = C.nK[i] && !(i < C.nS && C.nX[i]); xeval(C, D, X, true, W.NX, W, nd, C.nn); const XZ &N = W.NX[C.K[0]], &K = W.NX[C.K[1]]; XT a1, a2, im; XT ki = K.i; xneg(ki); xmul(N.r, ki, a1, X); xmul(N.i, K.r, a2, X); xadd(a1, a2, im, 1); xfin(im, X);
    mpz_set(m.z, im.lm.z); mpz_add(m.z, m.z, im.qm.z); mpz_add(m.z, m.z, im.e.z); *kc = mpz_get_d(im.c.z) / S80; *krest = mpz_get_d(m.z) / S80; *t1 = fabs(*kc) > 1.05 * *krest; }
  return ok;
}
static void setd(M &m, double v) { mpz_set_d(m.z, rint(v * S80)); }
static void setq(M &m, Q v) { char b[128]; quadmath_snprintf(b, sizeof b, "%.0Qf", rintq(v * (Q)S80)); mpz_set_str(m.z, b, 10); }
static string ms(const M &m) { char *s = mpz_get_str(nullptr, 10, m.z); string r = s; free(s); return r; }








static string i128s(I128 v) { if (v == 0) return "0"; bool n = v < 0; if (n) v = -v; string s; while (v) { s += char('0' + (int)(v % 10)); v /= 10; } if (n) s += '-'; reverse(s.begin(), s.end()); return s; }
static I128 s128(const string &s) { I128 v = 0; bool n = s[0] == '-'; for (char c : s) if (c != '-') v = v * 10 + (c - '0'); return n ? -v : v; }
static thread_local const double *WIDE = nullptr;
static const bool UQ_ON = !getenv("UQ") || atoi(getenv("UQ")); static const double UQ_TH = getenv("UQT") ? atof(getenv("UQT")) : .975; static thread_local double UQ_S[2 * NU];

static bool testW(const Chart &C, Work &W, const Box &b, cd *x, Cert &ce, const double *w0) {
  cd xs[LW][NU]; for (int j = 0; j < NU; j++) xs[0][j] = x[j]; bool ok[LW]; testB(C, W, 1, &b, xs, ok, &ce); for (int j = 0; j < NU; j++) x[j] = xs[0][j]; if (!w0) return ok[0];

  static thread_local vector<Z> NX; NX.resize(C.nn); V pc[3], xr[NU], xi[NU], v[2 * NU][3]; HB H; T Yr[NU][NU], Yi[NU][NU]; for (int t = 0; t < 3; t++) { pc[t] = vs(b.p[t]); H.h[t] = vs(b.h[t]); } for (int p = 0; p < 6; p++) H.hh[p] = H.h[PS[p]] * H.h[PT[p]];
  for (int j = 0; j < NU; j++) { xr[j] = vs(ce.x[j].real()); xi[j] = vs(ce.x[j].imag()); for (int t = 0; t < 3; t++) { v[j][t] = vs(ce.v[j][t].real()); v[NU + j][t] = vs(ce.v[j][t].imag()); } for (int i = 0; i < NU; i++) { zero(Yr[j][i]); zero(Yi[j][i]); Yr[j][i].c = vs(ce.Y0[j][i].real()); Yi[j][i].c = vs(ce.Y0[j][i].imag()); for (int t = 0; t < 3; t++) { Yr[j][i].l[t] = vs(ce.Y1[t][j][i].real()); Yi[j][i].l[t] = vs(ce.Y1[t][j][i].imag()); } fin(Yr[j][i], H); fin(Yi[j][i], H); } }
  V r[2 * NU], YF[2 * NU]; { vector<Z> NC(C.nn); evalT(C, pc, H, xr, xi, v, nullptr, nullptr, false, NC, C.nC, C.nF); for (int a = 0; a < NU; a++) { T sr, si; zero(sr); zero(si); for (int k = 0; k < NU; k++) { const Z &F = NC[C.F[k]]; mulacc(Yr[a][k], F.r, sr, 1); mulacc(Yi[a][k], F.i, sr, -1); mulacc(Yi[a][k], F.r, si, 1); mulacc(Yr[a][k], F.i, si, 1); } fin(sr, H); fin(si, H); YF[a] = vabs(sr.c) + sr.tot; YF[NU + a] = vabs(si.c) + si.tot; } }
  for (int a = 0; a < 2 * NU; a++) r[a] = vmax(vs(w0[a]), YF[a] * 1.6 + 1e-22); ce.ratio = 1e300;
  if (UQ_ON) for (int a = 0; a < 2 * NU; a++) r[a] = vs(w0[a] > 0 ? w0[a] : 1e-22);
  for (int it = 0; it < 14; it++) { evalT(C, pc, H, xr, xi, v, r, r + NU, true, NX, C.nX, C.nS); V M_[2 * NU][NU];
    for (int a = 0; a < NU; a++) for (int c = 0; c < NU; c++) { T sr, si; zero(sr); zero(si); for (int k = 0; k < NU; k++) { const Z &F = NX[C.S[NU * k + c]]; mulacc(Yr[a][k], F.r, sr, 1); mulacc(Yi[a][k], F.i, sr, -1); mulacc(Yi[a][k], F.r, si, 1); mulacc(Yr[a][k], F.i, si, 1); } if (a == c) sr.c = sr.c - 1.0; fin(sr, H); fin(si, H); M_[a][c] = vabs(sr.c) + sr.tot; M_[NU + a][c] = vabs(si.c) + si.tot; }
    auto app = [&](const V *u, V *w) { for (int a = 0; a < NU; a++) { V s = YF[a], t = YF[NU + a]; for (int c = 0; c < NU; c++) { s += M_[a][c] * u[c] + M_[NU + a][c] * u[NU + c]; t += M_[NU + a][c] * u[c] + M_[a][c] * u[NU + c]; } w[a] = s; w[NU + a] = t; } };
    if (UQ_ON) { double A[2 * NU][2 * NU], z[2 * NU], u[2 * NU]; for (int a = 0; a < NU; a++) for (int c = 0; c < NU; c++) { const double p = M_[a][c][0], q = M_[NU + a][c][0]; A[a][c] = p; A[a][NU + c] = q; A[NU + a][c] = q; A[NU + a][NU + c] = p; } for (int a = 0; a < 2 * NU; a++) z[a] = r[a][0];
      double f = 0; bool cv = false; for (int s = 0; s < 1500; s++) { double d = 0; f = 0; for (int a = 0; a < 2 * NU; a++) { double x = 0; for (int c = 0; c < 2 * NU; c++) x += A[a][c] * z[c]; u[a] = r[a][0] + x / UQ_TH; if (!(u[a] < 1e30)) { ce.ratio = 9; return false; } d = max(d, u[a] / z[a]); f = max(f, u[a] / r[a][0]); } for (int a = 0; a < 2 * NU; a++) z[a] = u[a]; if (d < 1 + 1e-4) { cv = true; break; } if (f > 1e9) break; }
      double g = 0; for (int a = 0; a < 2 * NU; a++) { double x = 0; for (int c = 0; c < 2 * NU; c++) x += A[a][c] * z[c]; g = max(g, x / z[a]); } ce.ratio = g; if (!cv || !(g < UQ_TH + .01)) return false; for (int a = 0; a < 2 * NU; a++) { ce.r[a] = r[a][0]; UQ_S[a] = z[a]; } return true; }
    V w[2 * NU]; app(r, w); double m = 0; for (int a = 0; a < 2 * NU; a++) m = max(m, w[a][0] / r[a][0]); if (!(m == m)) return false; ce.ratio = min(ce.ratio, m); if (m < THETA) { for (int a = 0; a < 2 * NU; a++) ce.r[a] = r[a][0]; return true; } if (m > 1e4) return false;
    V u[2 * NU]; for (int a = 0; a < 2 * NU; a++) u[a] = r[a]; for (int s = 0; s < 30; s++) { app(u, w); for (int a = 0; a < 2 * NU; a++) u[a] = vmax(r[a], w[a] * 1.12); } double f = 0; for (int a = 0; a < 2 * NU; a++) f = max(f, u[a][0] / r[a][0]); if (!(f < 1e4)) return false; for (int a = 0; a < 2 * NU; a++) r[a] = u[a]; }
  return false; }
static string run1(const Chart *CH, const string &ln, bool shrt) {
  static thread_local Work *WK[2] = {nullptr, nullptr}; static thread_local XW *XK[2] = {nullptr, nullptr}; istringstream g(ln); string nm, s; int cls; g >> nm >> cls; const Chart &C = CH[cls - 1]; if (!WK[cls - 1]) { WK[cls - 1] = new Work(C.nn); XK[cls - 1] = new XW; } Work &W = *WK[cls - 1];
  I128 lo[3], hi[3]; for (auto &x : lo) { g >> s; x = s128(s); } for (auto &x : hi) { g >> s; x = s128(s); } cd x[NU]; for (auto &z : x) { double a, b; g >> a >> b; z = cd(a, b); } double w0[2 * NU]; bool wd = false; for (auto &z : w0) { g >> z; if (z > 0) wd = true; } if (!g) return nm + "\tinput\t\t";
  XD D; Box B; auto mz = [](M &m, I128 v) { mpz_set_str(m.z, i128s(v).c_str(), 10); }; for (int d = 0; d < 3; d++) { mz(D.pc[d], (lo[d] + hi[d]) >> 1); mz(D.h[d], (hi[d] - lo[d] + 1) >> 1); B.p[d] = mpz_get_d(D.pc[d].z) / S80; B.h[d] = mpz_get_d(D.h[d].z) / S80; }
  Cert ce; cd Y[NU][NU]; if (!newton(C, W, B.p, x, Y)) return nm + "\tnewton\t\t"; if (!testW(C, W, B, x, ce, wd ? w0 : nullptr)) { char b[60]; snprintf(b, 60, "\tfloat %.3g\t\t", ce.ratio); return nm + b; }
  Q p[3], xr[NU], xi[NU]; for (int d = 0; d < 3; d++) { char *z = mpz_get_str(nullptr, 10, D.pc[d].z); p[d] = strtoflt128(z, 0) / (Q)S80; free(z); } for (int j = 0; j < NU; j++) { xr[j] = ce.x[j].real(); xi[j] = ce.x[j].imag(); } static thread_local vector<Q> qr, qi; qr.resize(C.nn); qi.resize(C.nn);
  for (int it = 0; it < 4; it++) { for (int i = 0; i < C.nF; i++) { if (!C.nC[i]) continue; int a_ = C.A[i], b_ = C.B[i]; switch (C.op[i]) { case 'v': if (a_ < 3) { qr[i] = p[a_]; qi[i] = 0; } else { qr[i] = xr[a_ - 3]; qi[i] = xi[a_ - 3]; } break; case 'c': qr[i] = strtoflt128(C.sr[i].c_str(), 0) / (Q)S80; qi[i] = strtoflt128(C.si[i].c_str(), 0) / (Q)S80; break; case '+': qr[i] = qr[a_] + qr[b_]; qi[i] = qi[a_] + qi[b_]; break; case '-': qr[i] = qr[a_] - qr[b_]; qi[i] = qi[a_] - qi[b_]; break; case '*': { Q u = qr[a_] * qr[b_] - qi[a_] * qi[b_], y = qr[a_] * qi[b_] + qi[a_] * qr[b_]; qr[i] = u; qi[i] = y; break; } } }
    for (int j = 0; j < NU; j++) { Q dr = 0, di = 0; for (int i = 0; i < NU; i++) { Q yr = ce.Y0[j][i].real(), yi = ce.Y0[j][i].imag(), fr = qr[C.F[i]], fi = qi[C.F[i]]; dr += yr * fr - yi * fi; di += yr * fi + yi * fr; } xr[j] -= dr; xi[j] -= di; } }
  for (int j = 0; j < NU; j++) { setq(D.cR[j], xr[j]); setq(D.cI[j], xi[j]); for (int t = 0; t < 3; t++) { setd(D.v[j][t], ce.v[j][t].real()); setd(D.v[NU + j][t], ce.v[j][t].imag()); }
    for (int i = 0; i < NU; i++) { setd(D.Y[j][i], ce.Y0[j][i].real()); setd(D.Y[j][NU + i], -ce.Y0[j][i].imag()); setd(D.Y[NU + j][i], ce.Y0[j][i].imag()); setd(D.Y[NU + j][NU + i], ce.Y0[j][i].real()); for (int t = 0; t < 3; t++) { cd y = ce.Y1[t][j][i]; setd(D.Y1[t][j][i], y.real()); setd(D.Y1[t][j][NU + i], -y.imag()); setd(D.Y1[t][NU + j][i], y.imag()); setd(D.Y1[t][NU + j][NU + i], y.real()); } } }
  D.uq = wd && UQ_ON; if (D.uq) { double mx = 0; for (double z : UQ_S) mx = max(mx, z); for (int a = 0; a < 2 * NU; a++) { mpz_set_d(D.s[a].z, ceil(UQ_S[a] / mx * 1.2676506002282294e30)); mpz_add_ui(D.s[a].z, D.s[a].z, 1); } }
  double worst = 0; bool ok = false; for (double fac : {1., 1.15, 1.4, 1.8, 2.5, 4.}) { for (int a = 0; a < 2 * NU; a++) { mpz_set_d(D.r[a].z, ceil(ce.r[a] * fac * S80)); mpz_add_ui(D.r[a].z, D.r[a].z, 2); } if ((ok = xcheck(C, D, *XK[cls - 1], worst, nullptr, nullptr, nullptr))) break; if (wd) break; }
  if (!ok) { char b[60]; snprintf(b, 60, "\texact %.3g\t\t", worst); return nm + b; }
  string o = nm + "\tok\t"; auto add = [&](const M *m, int n) { for (int i = 0; i < n; i++) { o += ms(m[i]); o += ' '; } }; add(D.pc, 3); add(D.h, 3); add(D.cR, NU); add(D.cI, NU); add(D.r, 2 * NU); for (int i = 0; i < 2 * NU; i++) add(D.v[i], 3); o.back() = '\t'; if (shrt) return o;
  auto arr = [&](const M *m, int n) { string z = "["; for (int i = 0; i < n; i++) { if (i) z += ", "; z += ms(m[i]); } return z + "]"; }; string v = "[", y = "[", y1 = "["; for (int i = 0; i < 2 * NU; i++) { v += (i ? ", " : "") + arr(D.v[i], 3); y += (i ? ", " : "") + arr(D.Y[i], 2 * NU); } v += "]"; y += "]"; for (int t = 0; t < 3; t++) { y1 += t ? ", [" : "["; for (int i = 0; i < 2 * NU; i++) y1 += (i ? ", " : "") + arr(D.Y1[t][i], 2 * NU); y1 += "]"; } y1 += "]";
  auto j3 = [&](const I128 *z) { return "[" + i128s(z[0]) + ", " + i128s(z[1]) + ", " + i128s(z[2]) + "]"; }; char wb[40]; snprintf(wb, 40, "%.6g", worst);
  return o + "{\"name\": \"" + nm + "\", \"cls\": " + to_string(cls) + ", \"chart_box\": [" + j3(lo) + ", " + j3(hi) + "], \"worst\": " + wb + ", \"D\": {\"k\": 3, \"n\": 11, \"pc\": " + arr(D.pc, 3) + ", \"h\": " + arr(D.h, 3) + ", \"cR\": " + arr(D.cR, NU) + ", \"cI\": " + arr(D.cI, NU) + ", \"V\": " + v + ", \"Y\": " + y + ", \"Y1\": " + y1 + ", \"rR\": " + arr(D.r, NU) + ", \"rI\": " + arr(D.r + NU, NU) + (D.uq ? ", \"s\": " + arr(D.s, 2 * NU) : string()) + "}}"; }

static Chart *CHP = nullptr;
}

void kp_init(const char *a, const char *b) { kpc::CHP = new kpc::Chart[2]{kpc::load(a), kpc::load(b)}; }
bool kp_new(int cls, const __int128 *lo, const __int128 *hi, const double *x, const double *w0, double *rec, std::string &line) {
  std::string s = "n " + std::to_string(cls); for (int t = 0; t < 3; t++) s += " " + kpc::i128s(lo[t]); for (int t = 0; t < 3; t++) s += " " + kpc::i128s(hi[t]); char b[40]; for (int i = 0; i < 22; i++) { snprintf(b, 40, " %.17g", x[i]); s += b; } for (int i = 0; i < 22; i++) { snprintf(b, 40, " %.6g", w0 ? w0[i] : 0.); s += b; }
  std::string r = kpc::run1(kpc::CHP, s, false); if (r.compare(0, 5, "n\tok\t")) return false; size_t p = r.find('\t', 5); std::istringstream g(r.substr(5, p - 5)); std::string w; for (int i = 0; i < 116; i++) { g >> w; rec[i] = strtod(w.c_str(), 0) / 1208925819614629174706176.0; } line = r.substr(p + 1); return true; }
