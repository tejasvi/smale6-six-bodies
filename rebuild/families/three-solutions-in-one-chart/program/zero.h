// zero.h : the zero at the centre of a box and the inverse of the Jacobian, both rounded to multiples of 2^-64, from a rough zero: Newton steps in double, then with 33 digits, or with 66 where an
// error estimate or a rounding close to one half asks for it.
#pragma once
#include <quadmath.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using std::string; using std::vector;
typedef __int128 I128; typedef unsigned __int128 U128; typedef int64_t L64; typedef uint64_t M64;
#define FAIL(x) throw std::runtime_error(x)
#ifndef NU
#define NU 18
#endif
#define N2 (2 * NU)
struct Ins { char op; int a, b; long kr, ki; };                       // v a | c kr ki | a a b | s a b | m a b | n a | k a kr ki | p a b
struct Prog { vector<Ins> in; int out[NU]; };
typedef __float128 Q;
struct QQ { Q h, l; QQ(Q a = 0, Q b = 0) : h(a), l(b) {} QQ(double a) : h(a), l(0) {} QQ(long a) : h(a), l(0) {} };
inline QQ two(Q a, Q b) { Q s = a + b, t = s - a; return QQ(s, (a - (s - t)) + (b - t)); }
inline QQ fast(Q a, Q b) { Q s = a + b; return QQ(s, b - (s - a)); }
inline QQ prd(Q a, Q b) { const Q c = (Q)((1ull << 57) + 1); Q p = a * b, t = c * a, x = t - (t - a), y = a - x, u = c * b, z = u - (u - b), w = b - z; return QQ(p, ((x * z - p) + x * w + y * z) + y * w); }
inline QQ operator+(const QQ& a, const QQ& b) { QQ s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = fast(s.h, s.l); s.l += t.l; return fast(s.h, s.l); }
inline QQ operator-(const QQ& a) { return QQ(-a.h, -a.l); }
inline QQ operator-(const QQ& a, const QQ& b) { return a + (-b); }
inline QQ operator*(const QQ& a, const QQ& b) { QQ p = prd(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return fast(p.h, p.l); }
inline QQ operator/(const QQ& a, const QQ& b) { Q q = a.h / b.h; QQ r = a - b * QQ(q); Q t = r.h / b.h; r = r - b * QQ(t); Q u = r.h / b.h; QQ s = fast(q, t); return s + QQ(u); }
inline double dbl(double x) { return x; } inline double dbl(Q x) { return (double)x; } inline double dbl(const QQ& x) { return (double)x.h; }
template <class F> struct Cx { F r, i; };
template <class F> inline Cx<F> operator+(const Cx<F>& a, const Cx<F>& b) { return {a.r + b.r, a.i + b.i}; }
template <class F> inline Cx<F> operator-(const Cx<F>& a, const Cx<F>& b) { return {a.r - b.r, a.i - b.i}; }
template <class F> inline Cx<F> operator*(const Cx<F>& a, const Cx<F>& b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
template <class F> inline Cx<F> operator/(const Cx<F>& a, const Cx<F>& b) { F d = b.r * b.r + b.i * b.i; return {(a.r * b.r + a.i * b.i) / d, (a.i * b.r - a.r * b.i) / d}; }
template <class F> inline Cx<F> mk(double a, double b = 0) { return {F(a), F(b)}; }
template <class F> inline double ab(const Cx<F>& a) { return hypot(dbl(a.r), dbl(a.i)); }
template <class F> inline Cx<F> scl(const Cx<F>& a, double k) { F f(k); return {a.r * f, a.i * f}; }
// values and, when G is given, derivatives by the eight unknowns
template <class F> void eval(const Prog& P, const Cx<F>* E, vector<Cx<F>>& R, vector<Cx<F>>* G) {
  int n = P.in.size(); R.resize(n); if (G) G->assign(n * NU, mk<F>(0));
  for (int i = 0; i < n; i++) {
    const Ins& t = P.in[i]; Cx<F>* g = G ? &(*G)[NU * i] : nullptr; auto D = [&](int r) { return &(*G)[NU * r]; };
    switch (t.op) {
      case 'v': R[i] = E[t.a]; if (g && t.a >= 3) g[t.a - 3] = mk<F>(1); break;
      case 'c': R[i] = mk<F>(t.kr, t.ki); break;
      case 'a': R[i] = R[t.a] + R[t.b]; if (g) for (int j = 0; j < NU; j++) g[j] = D(t.a)[j] + D(t.b)[j]; break;
      case 's': R[i] = R[t.a] - R[t.b]; if (g) for (int j = 0; j < NU; j++) g[j] = D(t.a)[j] - D(t.b)[j]; break;
      case 'm': R[i] = R[t.a] * R[t.b]; if (g) for (int j = 0; j < NU; j++) g[j] = D(t.a)[j] * R[t.b] + R[t.a] * D(t.b)[j]; break;
      case 'k': { Cx<F> x = R[t.a]; if (t.ki == 0) { R[i] = scl(x, t.kr); if (g) for (int j = 0; j < NU; j++) g[j] = scl(D(t.a)[j], t.kr); } else { Cx<F> k = mk<F>(t.kr, t.ki); R[i] = x * k; if (g) for (int j = 0; j < NU; j++) g[j] = D(t.a)[j] * k; } break; }
      case 'p': { Cx<F> x = R[t.a], q = x; for (int j = 2; j < t.b; j++) q = q * x; R[i] = q * x; if (g) { q = scl(q, t.b); for (int j = 0; j < NU; j++) g[j] = q * D(t.a)[j]; } break; }
      case 'n': R[i] = scl(R[t.a], -1); if (g) for (int j = 0; j < NU; j++) g[j] = scl(D(t.a)[j], -1); break;
      default: FAIL("instruction");
    }
  }
}
template <class F> bool inverse(Cx<F> M[NU][NU], Cx<F> Y[NU][NU]) {
  for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) Y[i][j] = mk<F>(i == j);
  for (int i = 0; i < NU; i++) { double m = 0; for (int j = 0; j < NU; j++) m = std::max(m, ab(M[i][j])); if (!(m > 0) || !std::isfinite(m)) return false; double s = exp2(-ilogb(m)); for (int j = 0; j < NU; j++) M[i][j] = scl(M[i][j], s); Y[i][i] = mk<F>(s); }
  for (int c = 0; c < NU; c++) {
    int p = c; for (int i = c + 1; i < NU; i++) if (ab(M[i][c]) > ab(M[p][c])) p = i; if (!(ab(M[p][c]) > 0)) return false;
    if (p != c) for (int j = 0; j < NU; j++) { std::swap(M[p][j], M[c][j]); std::swap(Y[p][j], Y[c][j]); }
    Cx<F> d = mk<F>(1) / M[c][c]; for (int j = 0; j < NU; j++) { M[c][j] = M[c][j] * d; Y[c][j] = Y[c][j] * d; }
    for (int i = 0; i < NU; i++) if (i != c) { Cx<F> f = M[i][c]; if (dbl(f.r) == 0 && dbl(f.i) == 0) continue; for (int j = 0; j < NU; j++) { M[i][j] = M[i][j] - f * M[c][j]; Y[i][j] = Y[i][j] - f * Y[c][j]; } }
  }
  return true;
}
template <class F> struct Num { static F par(I128 v); static bool rnd(const F& x, double tol, I128& r); };
inline Q q128(I128 v) { return (Q)v; }
template <> inline Q Num<Q>::par(I128 v) { return scalbnq((Q)v, -64); }
template <> inline bool Num<Q>::rnd(const Q& x, double tol, I128& r) { Q y = scalbnq(x, 64), z = rintq(y); r = (I128)z; return fabs((double)(y - z)) < .5 - tol; }
template <> inline QQ Num<QQ>::par(I128 v) { return QQ(scalbnq((Q)v, -64)); }
template <> inline bool Num<QQ>::rnd(const QQ& x, double tol, I128& r) { Q h = scalbnq(x.h, 64), l = scalbnq(x.l, 64), z = rintq(h), d = (h - z) + l; if (d > (Q).5) { z += 1; d -= 1; } else if (d < -(Q).5) { z -= 1; d += 1; } r = (I128)z; return fabs((double)d) < .5 - tol; }
// from doubles U: steps with the inverse Jacobian J1 in double, the rows in F, until the step no longer counts; then the inverse in F
template <class F> bool refine(const Prog& P, const I128* pc, const Cx<double>* U, Cx<double> J1[NU][NU], double tol, I128* x0, I128* y0) {
  Cx<F> E[NU + 3]; vector<Cx<F>> R, G; for (int i = 0; i < 3; i++) E[i] = {Num<F>::par(pc[i]), F(0.)}; for (int j = 0; j < NU; j++) E[3 + j] = {F(U[j].r), F(U[j].i)};
  double last = 1e300; bool end = false;
  for (int k = 0; k < 24 && !end; k++) {
    eval(P, E, R, (vector<Cx<F>>*)nullptr); Cx<double> r[NU]; for (int i = 0; i < NU; i++) r[i] = {dbl(R[P.out[i]].r), dbl(R[P.out[i]].i)}; double m = 0;
    for (int j = 0; j < NU; j++) { Cx<double> d{0, 0}; for (int i = 0; i < NU; i++) d = d + J1[j][i] * r[i]; m = std::max(m, ab(d) / (ab(U[j]) + 1e-3)); E[3 + j] = {E[3 + j].r - F(d.r), E[3 + j].i - F(d.i)}; }
    if (!(m < 1e300)) return false; if (m < 1e-36 || (k > 2 && m > last * .3)) end = true; if (k > 2 && m > 1e-24 && m > last) return false; last = m;
  }
  eval(P, E, R, &G); Cx<F> M[NU][NU], Y[NU][NU]; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) M[i][j] = G[NU * P.out[i] + j]; if (!inverse(M, Y)) return false; bool ok = true;
  for (int j = 0; j < NU; j++) { ok &= Num<F>::rnd(E[3 + j].r, tol, x0[2 * j]); ok &= Num<F>::rnd(E[3 + j].i, tol, x0[2 * j + 1]); for (int k = 0; k < NU; k++) { ok &= Num<F>::rnd(Y[j][k].r, tol, y0[2 * (NU * j + k)]); ok &= Num<F>::rnd(Y[j][k].i, tol, y0[2 * (NU * j + k) + 1]); } }
  return ok;
}
// Newton steps in double from U (sixteen numbers) at the centre pc; first = size of the first step against the zero, J1 = inverse Jacobian there
inline bool steps(const Prog& P, const I128* pc, const double* U0, Cx<double>* Z, Cx<double> J1[NU][NU], double* first, double* size = nullptr) {
  Cx<double> E[NU + 3]; vector<Cx<double>> R, G; for (int i = 0; i < 3; i++) E[i] = {(double)pc[i] / 18446744073709551616., 0}; for (int j = 0; j < NU; j++) E[3 + j] = {U0[2 * j], U0[2 * j + 1]}; double last = 9; *first = 9;
  for (int k = 0; k < 40; k++) {
    eval(P, E, R, &G); Cx<double> M[NU][NU]; double A[NU][NU]; for (int i = 0; i < NU; i++) for (int j = 0; j < NU; j++) { M[i][j] = G[NU * P.out[i] + j]; A[i][j] = ab(M[i][j]); } if (!inverse(M, J1)) return false;
    if (k && (last < 1e-12)) { if (size) { *size = 0; for (int a = 0; a < NU; a++) { double w[NU]; for (int c = 0; c < NU; c++) { w[c] = 0; for (int b = 0; b < NU; b++) w[c] += ab(J1[a][b]) * A[b][c]; } for (int c = 0; c < NU; c++) { double s = 0; for (int b = 0; b < NU; b++) s += w[b] * ab(J1[b][c]); *size = std::max(*size, s); } double z = 0; for (int c = 0; c < NU; c++) z += w[c] * ab(E[3 + c]); *size = std::max(*size, z); } } break; }
    double m = 0;
    for (int j = 0; j < NU; j++) { Cx<double> d{0, 0}; for (int i = 0; i < NU; i++) d = d + J1[j][i] * R[P.out[i]]; E[3 + j] = E[3 + j] - d; m = std::max(m, ab(d) / (ab(E[3 + j]) + 1e-3)); } if (!(m < 1e6)) return false; if (!k) *first = m; if (k > 8 && m < 1e-7 && m > last * .5) last = 0; else last = m;
  }
  for (int j = 0; j < NU; j++) Z[j] = E[3 + j]; return last <= 1e-6;
}
// the zero near U and the inverse, rounded to 2^-64
inline bool zero(const Prog& P, const I128* pc, const double* U0, I128* x0, I128* y0, int* prec) {
  Cx<double> Z[NU], J1[NU][NU]; double f, size = 1e300; if (!steps(P, pc, U0, Z, J1, &f, &size)) return false; *prec = 1;
  // size = the largest entry of |Y| |M| |Y| and |Y| |M| |z| : times 2^-113 the error of the 113-bit numbers.  Below 1e-7 of the last place they are used, and only where no rounding is closer than 1e-4
  if (ldexp(size, 64 - 113) < 1e-7 && refine<Q>(P, pc, Z, J1, 1e-4, x0, y0)) return true; *prec = 2; return refine<QQ>(P, pc, Z, J1, 1e-12, x0, y0);
}
