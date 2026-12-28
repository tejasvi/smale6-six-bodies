/* The quotient or the power of a complex number is formed in the order of steps of CPython (Objects/complexobject.c), written again here for single numbers:
   Copyright (c) 2001-2025 Python Software Foundation, PSF-2.0; the licence text stands in THIRD_PARTY of this release. */
// records.cpp: the long numbers of the K and P files, in C++; the same digits as numbers_of_parts.py (corner_polyc_v4.py, gk_tmD_v1.py, corner_chart_v1.py, plain_matrix.py), some hundred times faster.
//
// The order of the double-precision steps in inverse() and product() is the one that plain_matrix.py writes out: that of OpenBLAS 0.3 (Copyright (c) 2011-2014, The OpenBLAS Project,
// BSD 3-clause licence) for small complex matrices, on processors with and without AVX-512; powu() multiplies in the order of CPython's integer powers of complex numbers (Python
// Software Foundation License). No code of either is copied here. formulas.h holds the matrix of derivatives as sympy 1.14 prints it.
//
// Three kinds of arithmetic, as there:
//   Real      fixed point with 192 binary places: the solution at the centre of a part and its Taylor polynomial (there: 40 decimal digits; both are rounded to 80 binary places)
//   double    the approximate inverse of the matrix of derivatives and its two derivatives, step by step in the order of plain_matrix.py; std::fma has to be a true fused step
//   Int       whole numbers in units of 2^-80, exact: the Taylor model of order 3 that finds the radii
//
// Input, one line each:   CHART n   (then n nodes of the trees: c re im | v i | + a b | - a b | * a b | n a | j a)   ROWS 7 nodes   SLOPES 49 nodes   SCALE k (-1: plain chart)
//   KIND 0|1  (Haswell | SkylakeX)    PARENT pc(2) h(2) cr(7) ci(7) degree     PART s j w1 w2   -> one line: the packed number in hexadecimal, or  FAULT and a reason
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>
#include <iostream>
typedef unsigned __int128 u128; typedef uint64_t u64;
struct Fault : std::runtime_error { using std::runtime_error::runtime_error; };

// ---------------------------------------------------------------- whole numbers of N limbs, two's complement
template <int N> struct Int {
  u64 w[N];
  Int() { memset(w, 0, sizeof w); }
  Int(long long v) { w[0] = (u64)v; for (int i = 1; i < N; i++) w[i] = v < 0 ? ~0ull : 0; }
  bool negative() const { return w[N - 1] >> 63; }
  bool zero() const { for (int i = 0; i < N; i++) if (w[i]) return false; return true; }
  Int &operator+=(const Int &b) { u64 c = 0; for (int i = 0; i < N; i++) { u128 s = (u128)w[i] + b.w[i] + c; w[i] = (u64)s; c = (u64)(s >> 64); } return *this; }
  Int &operator-=(const Int &b) { u64 c = 0; for (int i = 0; i < N; i++) { u128 s = (u128)w[i] - b.w[i] - c; w[i] = (u64)s; c = (u64)(s >> 64) & 1; } return *this; }
  Int operator+(const Int &b) const { Int r = *this; r += b; return r; }
  Int operator-(const Int &b) const { Int r = *this; r -= b; return r; }
  Int operator-() const { Int r; r -= *this; return r; }
  Int abs() const { return negative() ? -*this : *this; }
  bool operator<(const Int &b) const { bool p = negative(), q = b.negative(); if (p != q) return p; for (int i = N - 1; i >= 0; i--) if (w[i] != b.w[i]) return w[i] < b.w[i]; return false; }
  bool operator==(const Int &b) const { return !memcmp(w, b.w, sizeof w); }
  Int shr(int s) const {              // floor of the division by 2^s
    Int r; int q = s / 64, b = s % 64; u64 f = negative() ? ~0ull : 0;
    for (int i = 0; i < N; i++) { u64 lo = i + q < N ? w[i + q] : f, hi = i + q + 1 < N ? w[i + q + 1] : f; r.w[i] = b ? lo >> b | hi << (64 - b) : lo; }
    return r;
  }
  Int shl(int s) const { Int r; int q = s / 64, b = s % 64; for (int i = N - 1; i >= 0; i--) { u64 hi = i - q >= 0 ? w[i - q] : 0, lo = i - q - 1 >= 0 ? w[i - q - 1] : 0; r.w[i] = b ? hi << b | lo >> (64 - b) : hi; } return r; }
  int bits() const { for (int i = N - 1; i >= 0; i--) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]); return 0; }     // of a number >= 0
  template <int M> Int<M> to() const { Int<M> r; u64 f = negative() ? ~0ull : 0; for (int i = 0; i < M; i++) r.w[i] = i < N ? w[i] : f; if (M < N) { u64 g = r.negative() ? ~0ull : 0; for (int i = M; i < N; i++) if (w[i] != g) throw Fault("a whole number is too long"); } return r; }
};
template <int A, int B> static Int<A + B> umul(const Int<A> &a, const Int<B> &b) {          // both >= 0
  Int<A + B> r; int m = B; while (m && !b.w[m - 1]) m--;
  for (int i = 0; i < A; i++) { u64 x = a.w[i], c = 0; if (!x) continue; for (int j = 0; j < m; j++) { u128 s = (u128)x * b.w[j] + r.w[i + j] + c; r.w[i + j] = (u64)s; c = (u64)(s >> 64); } for (int j = i + m; c && j < A + B; j++) { u128 s = (u128)r.w[j] + c; r.w[j] = (u64)s; c = (u64)(s >> 64); } }
  return r;
}
template <int A, int B> static Int<A + B> smul(const Int<A> &a, const Int<B> &b) { bool n = a.negative() != b.negative(); Int<A + B> r = umul(a.abs(), b.abs()); return n ? -r : r; }
template <int N> static Int<N> ceil_shift(const Int<N> &a, int s) { return -(-a).shr(s); }
template <int N> static Int<N> parse(const std::string &t) {
  Int<N> r; size_t i = t[0] == '-'; for (; i < t.size(); i++) { if (t[i] < '0' || t[i] > '9') throw Fault("no whole number: " + t); u64 c = t[i] - '0'; for (int k = 0; k < N; k++) { u128 s = (u128)r.w[k] * 10 + c; r.w[k] = (u64)s; c = (u64)(s >> 64); } if (c || r.negative()) throw Fault("a whole number is too long"); }
  return t[0] == '-' ? -r : r;
}
typedef Int<4> I; typedef Int<8> J8;

// ---------------------------------------------------------------- fixed point, 192 binary places
static const int FB = 192, UNIT = 80;
struct Real {
  Int<5> v;
  Real() {} explicit Real(const Int<5> &x) : v(x) {}
  static Real of(const I &n) { return Real(n.to<5>().shl(FB - UNIT)); }                       // n in units of 2^-80
  Real operator+(const Real &b) const { return Real(v + b.v); } Real operator-(const Real &b) const { return Real(v - b.v); } Real operator-() const { return Real(-v); }
  Real operator*(const Real &b) const { return Real(smul(v, b.v).shr(FB).to<5>()); }
  Real twice(int k) const { return k >= 0 ? Real(v.shl(k)) : Real(v.shr(-k)); }
  I nearest() const { Int<5> h; h.w[1] = 1ull << (FB - UNIT - 1 - 64); return (v + h).shr(FB - UNIT).to<4>(); }                       // round(x 2^80)
};
static double to_double(const Real &x) {                                                       // nearest, ties to even
  bool n = x.v.negative(); Int<5> a = x.v.abs(); int b = a.bits(); if (!b) return 0.0;
  if (b <= 53) return (n ? -1 : 1) * std::ldexp((double)a.w[0], -FB);
  int s = b - 53; Int<5> q = a.shr(s), rest = a - q.shl(s), half; half.w[(s - 1) / 64] = 1ull << (s - 1) % 64; u64 m = q.w[0];
  if (half < rest || (half == rest && (m & 1))) m++;
  return (n ? -1 : 1) * std::ldexp((double)m, s - FB);
}
static Real from_double(double d) { if (d == 0) return Real(); int e; double m = std::frexp(std::fabs(d), &e); Int<5> r((long long)std::ldexp(m, 53)); int s = e - 53 + FB; r = s >= 0 ? r.shl(s) : r.shr(-s); return Real(d < 0 ? -r : r); }
struct Cx { Real re, im; Cx operator+(const Cx &b) const { return {re + b.re, im + b.im}; } Cx operator-(const Cx &b) const { return {re - b.re, im - b.im}; } Cx operator-() const { return {-re, -im}; }
  Cx operator*(const Cx &b) const { return {re * b.re - im * b.im, re * b.im + im * b.re}; } bool zero() const { return re.v.zero() && im.v.zero(); } };

// ---------------------------------------------------------------- double steps of Python and of the matrix library
struct cd { double re, im; };
static inline double neg(double a) { return -a; } static inline cd neg(cd a) { return {-a.re, -a.im}; }
static inline double mul(double a, double b) { return a * b; } static inline cd mul(double a, cd b) { return {a * b.re, a * b.im}; } static inline cd mul(cd a, double b) { return {a.re * b, a.im * b}; }
static inline cd mul(cd a, cd b) { return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static inline double add(double a, double b) { return a + b; } static inline cd add(cd a, cd b) { return {a.re + b.re, a.im + b.im}; } static inline cd add(double a, cd b) { return {a + b.re, b.im}; } static inline cd add(cd a, double b) { return {a.re + b, a.im}; }
static inline double sub(double a, double b) { return a - b; } static inline cd sub(cd a, cd b) { return {a.re - b.re, a.im - b.im}; } static inline cd sub(double a, cd b) { return {a - b.re, -b.im}; } static inline cd sub(cd a, double b) { return {a.re - b, a.im}; }
static cd powu(cd x, int n) { cd r{1.0, 0.0}, p = x; for (int m = 1; n >= m; m <<= 1) { if (n & m) r = mul(r, p); p = mul(p, p); } return r; }
static double power(double x, int n) { volatile double e = n; return std::pow(x, e); }        // the C library's pow, as Python takes it
#include "formulas.h"
static inline cd lmul(cd a, cd b, bool sky) { if (sky) return {std::fma(a.re, b.re, -(a.im * b.im)), std::fma(a.re, b.im, a.im * b.re)}; return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static cd dot(const cd *a, const cd *b, int n, int form) {
  if (form == 0) {
    double p = a[0].re * b[0].re, q = a[0].im * b[0].im, r = a[0].im * b[0].re, s = a[0].re * b[0].im;
    for (int k = 1; k < n; k++) { p = std::fma(a[k].re, b[k].re, p); q = std::fma(a[k].im, b[k].im, q); r = std::fma(a[k].im, b[k].re, r); s = std::fma(a[k].re, b[k].im, s); }
    return {p - q, r + s};
  }
  double c = 0.0, d = 0.0;
  if (form == 1) { for (int k = 0; k < n; k++) { c = std::fma(a[k].im, b[k].im, -std::fma(a[k].re, b[k].re, -c)); d = std::fma(a[k].re, b[k].im, std::fma(a[k].im, b[k].re, d)); } return {-c, d}; }
  for (int k = 0; k < n; k++) { c = std::fma(a[k].re, b[k].re, -std::fma(a[k].im, b[k].im, -c)); d = std::fma(a[k].im, b[k].re, std::fma(a[k].re, b[k].im, d)); }
  return {c, d};
}
static const int n7 = 7;
static void product(const cd A[7][7], const cd *B, int m, bool sky, cd *out) {                // A @ B, B with m columns, by rows
  for (int j = 0; j < n7;) { int g = n7 - j >= 6 ? 6 : n7 - j >= 2 ? 2 : 1;
    for (int i = 0; i < m; i++) { bool four = i < m - m % 4; int f = sky ? (four ? 0 : 2) : (four && g >= 4 ? 1 : 0); cd col[7]; for (int t = 0; t < n7; t++) col[t] = B[t * m + i]; for (int h = j; h < j + g; h++) out[h * m + i] = dot(col, A[h], n7, f); }
    j += g; }
}
static cd reciprocal(cd a, bool sky) {
  double r = a.re, i = a.im, q, d;
  if (std::fabs(r) >= std::fabs(i)) { q = i / r; d = 1.0 / (r * (sky ? std::fma(q, q, 1.0) : 1.0 + q * q)); return {d, -q * d}; }
  q = r / i; d = 1.0 / (i * (sky ? std::fma(q, q, 1.0) : 1.0 + q * q)); return {q * d, -d};
}
static void inverse(const cd M[7][7], bool sky, cd out[7][7]) {
  const int n = n7; cd A[7][7]; int piv[7];                                                   // A[column][row]
  for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) A[j][i] = M[i][j];
  for (int j = 0; j < n; j++) { cd *b = A[j];
    for (int i = 0; i < j; i++) std::swap(b[i], b[piv[i]]);
    for (int i = 0; i < j; i++) { cd x{-b[i].re, -b[i].im}; for (int t = i + 1; t < j; t++) { cd u = lmul(x, A[i][t], sky); b[t] = {b[t].re + u.re, b[t].im + u.im}; } }
    if (j) { int m = n - j;
      for (int t = j; t < n; t++) { double yr = 0.0, yi = 0.0;
        if (t < n - m % 4) for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; cd p[4]; for (int c = 0; c < g; c++) p[c] = A[s + c][t]; cd u = dot(p, b + s, g, 0); yr = yr + u.re; yi = yi + u.im; s += g; }
        else for (int c = 0; c < j; c++) { cd u = lmul(A[c][t], b[c], sky); yr = yr + u.re; yi = yi + u.im; }
        b[t] = {b[t].re - yr, b[t].im - yi}; } }
    int p = j; double best = std::fabs(b[j].re) + std::fabs(b[j].im); for (int t = j + 1; t < n; t++) { double v = std::fabs(b[t].re) + std::fabs(b[t].im); if (v > best) best = v, p = t; }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) std::swap(A[c][j], A[c][p]);
    cd q = reciprocal(b[j], false); for (int t = j + 1; t < n; t++) b[t] = lmul(q, b[t], false);
  }
  cd X[7][7]; for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) X[j][i] = {i == j ? 1.0 : 0.0, 0.0};
  for (int i = 0; i < n; i++) for (int c = 0; c < n; c++) std::swap(X[c][i], X[c][piv[i]]);
  cd diag[7]; for (int j = 0; j < n; j++) diag[j] = reciprocal(A[j][j], sky);
  static const int blocks[3][2] = {{0, 4}, {4, 6}, {6, 7}};
  for (int k = 0; k < n; k++) { cd *c = X[k], p[7];
    for (auto &bl : blocks) { int lo = bl[0], hi = bl[1];
      if (lo) for (int t = lo; t < hi; t++) { for (int s = 0; s < lo; s++) p[s] = A[s][t]; cd u = dot(p, c, lo, hi - lo == 4 || !sky ? 0 : 2); c[t] = {c[t].re - u.re, c[t].im - u.im}; }
      for (int s = lo; s < hi; s++) { cd v = lmul({1.0, 0.0}, c[s], sky); c[s] = v; for (int t = s + 1; t < hi; t++) { cd u = lmul(v, A[s][t], sky); c[t] = {c[t].re - u.re, c[t].im - u.im}; } } }
    for (int q = 2; q >= 0; q--) { int lo = blocks[q][0], hi = blocks[q][1];
      if (hi < n) for (int t = lo; t < hi; t++) { for (int s = hi; s < n; s++) p[s - hi] = A[s][t]; cd u = dot(p, c + hi, n - hi, hi - lo == 4 || !sky ? 0 : 2); c[t] = {c[t].re - u.re, c[t].im - u.im}; }
      for (int s = hi - 1; s >= lo; s--) { cd v = lmul(diag[s], c[s], sky); c[s] = v; for (int t = lo; t < s; t++) { cd u = lmul(v, A[s][t], sky); c[t] = {c[t].re - u.re, c[t].im - u.im}; } } }
  }
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) out[i][j] = X[j][i];
}

// ---------------------------------------------------------------- the trees of a chart
struct Node { char op; int a, b; I re, im; };
static std::vector<Node> G; static int ROWS[7], SLOPES[7][7], SCALE = -1; static bool SKY = false;
static std::vector<char> in_rows, in_slopes;
static void mark(std::vector<char> &m, int k) { if (m[k]) return; m[k] = 1; const Node &x = G[k]; if (x.op != 'c' && x.op != 'v') { mark(m, x.a); if (x.op != 'n' && x.op != 'j') mark(m, x.b); } }
static const int MI[10] = {0, 1, 0, 2, 1, 0, 3, 2, 1, 0}, MJ[10] = {0, 0, 1, 0, 1, 2, 0, 1, 2, 3};    // the monomials up to degree 3, as MONO in numbers_of_parts.py
static int idx(int i, int j) { int d = i + j; return d * (d + 1) / 2 + j; }

// values and derivatives of the seven rows; d[0..6] by the unknowns, d[7], d[8] by the two parameters
struct Dual { Cx v, d[9]; };
static void rows_at(const Real p[2], const Cx x[7], Dual out[7]) {
  static std::vector<Dual> V; V.resize(G.size());
  for (size_t k = 0; k < G.size(); k++) { if (!in_rows[k]) continue; const Node &g = G[k]; Dual &r = V[k]; r = Dual();
    if (g.op == 'c') r.v = {Real::of(g.re), Real::of(g.im)};
    else if (g.op == 'v') { Real one = Real::of(I(1).shl(UNIT)); if (g.a < 2) r.v.re = p[g.a], r.d[7 + g.a].re = one; else r.v = x[g.a - 2], r.d[g.a - 2].re = one; }
    else if (g.op == '+') { r.v = V[g.a].v + V[g.b].v; for (int i = 0; i < 9; i++) r.d[i] = V[g.a].d[i] + V[g.b].d[i]; }
    else if (g.op == '-') { r.v = V[g.a].v - V[g.b].v; for (int i = 0; i < 9; i++) r.d[i] = V[g.a].d[i] - V[g.b].d[i]; }
    else if (g.op == 'n') { r.v = -V[g.a].v; for (int i = 0; i < 9; i++) r.d[i] = -V[g.a].d[i]; }
    else if (g.op == '*') { const Dual &a = V[g.a], &b = V[g.b]; r.v = a.v * b.v; for (int i = 0; i < 9; i++) { if (!b.d[i].zero()) r.d[i] = a.v * b.d[i]; if (!a.d[i].zero()) r.d[i] = r.d[i] + a.d[i] * b.v; } }
    else throw Fault("a conjugate in a row"); }
  for (int i = 0; i < 7; i++) out[i] = V[ROWS[i]];
}
static void jacobian_of(const Dual r[7], cd J[7][7]) { for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) J[i][j] = {to_double(r[i].d[j].re), to_double(r[i].d[j].im)}; }
static void refine(const Real p[2], Cx x[7]) {                                                 // Newton's method
  Dual r[7]; cd J[7][7], Y[7][7]; double last = 1e300;
  for (int it = 0; it < 80; it++) { rows_at(p, x, r); if (it < 6) { jacobian_of(r, J); inverse(J, false, Y); } double big = 0;
    for (int i = 0; i < 7; i++) { Cx s; for (int j = 0; j < 7; j++) s = s + Cx{from_double(Y[i][j].re), from_double(Y[i][j].im)} * r[j].v; x[i] = x[i] - s; big = std::max(big, std::fabs(to_double(s.re)) + std::fabs(to_double(s.im))); }
    if (!(big < 1e12)) throw Fault("Newton's method runs away");
    if (big < 1e-52) return; if (it > 12 && big > last / 4 && big < 1e-48) return; last = big; }
  throw Fault("Newton's method does not end");
}
struct Poly { Cx c[10]; };
static void taylor(const Real p[2], const Cx x[7], int degree, Poly X[7], Dual at[7]) {
  rows_at(p, x, at); cd J[7][7], Yd[7][7]; jacobian_of(at, J); inverse(J, false, Yd); Cx Y[7][7];
  for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) Y[i][j] = {from_double(Yd[i][j].re), from_double(Yd[i][j].im)};
  Real two = Real::of(I(2).shl(UNIT));
  for (int it = 0; it < 4; it++) { Cx E[7][7], Z[7][7];                                        // Y <- Y (2 - J Y)
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { Cx s; for (int k = 0; k < 7; k++) if (!at[i].d[k].zero()) s = s + at[i].d[k] * Y[k][j]; E[i][j] = -s; if (i == j) E[i][j].re = E[i][j].re + two; }
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { Cx s; for (int k = 0; k < 7; k++) s = s + Y[i][k] * E[k][j]; Z[i][j] = s; } memcpy((void *)Y, (void *)Z, sizeof Y); }
  for (int j = 0; j < 7; j++) { X[j] = Poly(); X[j].c[0] = x[j]; }
  static std::vector<Poly> V; V.resize(G.size()); Real one = Real::of(I(1).shl(UNIT));
  for (int d = 1; d <= degree; d++) { int M = (d + 1) * (d + 2) / 2;
    for (size_t k = 0; k < G.size(); k++) { if (!in_rows[k]) continue; const Node &g = G[k]; Poly &r = V[k]; r = Poly();
      if (g.op == 'c') r.c[0] = {Real::of(g.re), Real::of(g.im)};
      else if (g.op == 'v') { if (g.a < 2) r.c[0].re = p[g.a], r.c[1 + g.a].re = one; else r = X[g.a - 2]; }
      else if (g.op == '+') for (int m = 0; m < M; m++) r.c[m] = V[g.a].c[m] + V[g.b].c[m];
      else if (g.op == '-') for (int m = 0; m < M; m++) r.c[m] = V[g.a].c[m] - V[g.b].c[m];
      else if (g.op == 'n') for (int m = 0; m < M; m++) r.c[m] = -V[g.a].c[m];
      else for (int m = 0; m < M; m++) { if (V[g.a].c[m].zero()) continue; for (int q = 0; q < M; q++) { int i = MI[m] + MI[q], j = MJ[m] + MJ[q]; if (i + j > d || V[g.b].c[q].zero()) continue; Cx &t = r.c[idx(i, j)]; t = t + V[g.a].c[m] * V[g.b].c[q]; } } }
    for (int i = 0; i <= d; i++) { int m = idx(d - i, i); for (int j = 0; j < 7; j++) { Cx s; for (int q = 0; q < 7; q++) s = s + Y[j][q] * V[ROWS[q]].c[m]; X[j].c[m] = X[j].c[m] - s; } } }
}

// ---------------------------------------------------------------- the Taylor model of order 3, exact
struct Tm { I c[10]; I e; };
static Int<8> HP[28]; static I RSUM;                                                           // h0^i h1^j for i + j <= 6
static int HI[28], HJ[28];
static void set_box(const I h[2]) {
  int n = 0; for (int d = 0; d <= 6; d++) for (int j = 0; j <= d; j++) HI[n] = d - j, HJ[n++] = j;
  Int<8> a[7], b[7]; a[0] = b[0] = Int<8>(1); for (int i = 1; i <= 6; i++) { a[i] = umul(a[i - 1], h[0]).to<8>(); b[i] = umul(b[i - 1], h[1]).to<8>(); }
  for (int k = 0; k < 28; k++) HP[k] = umul(a[HI[k]], b[HJ[k]]).to<8>();
  RSUM = I(); for (int k = 1; k < 10; k++) RSUM += ceil_shift(HP[k], UNIT * (HI[k] + HJ[k])).to<4>() + I(1);
}
static I bound(const I &c, int k) { return ceil_shift(umul(c.abs(), HP[k]), UNIT * (HI[k] + HJ[k])).to<4>(); }           // |c| h^a / 2^(80 |a|), rounded up
static I mag(const I *c) { I s; for (int k = 0; k < 10; k++) if (!c[k].zero()) s += k ? bound(c[k], k) : c[0].abs(); return s; }
static void mul_part(const I *a, const I *b, I *P, I &hib) {                                   // the polynomial part of a product; hib = bound of the monomials of degree 4 to 6 + 1 + RSUM
  Int<8> full[28]; for (int m = 0; m < 10; m++) { if (a[m].zero()) continue; for (int q = 0; q < 10; q++) { if (b[q].zero()) continue; full[idx(MI[m] + MI[q], MJ[m] + MJ[q])] += smul(a[m], b[q]); } }
  for (int k = 0; k < 10; k++) P[k] = full[k].shr(UNIT).to<4>();
  I hi; for (int k = 10; k < 28; k++) if (!full[k].zero()) hi += bound(ceil_shift(full[k].abs(), UNIT).to<4>(), k);
  hib = hi + I(1) + RSUM;
}
static I err_part(const I &ma, const I &ea, const I &mb, const I &eb) { return ceil_shift(umul(ma, eb) + umul(mb, ea) + umul(ea, eb), UNIT).to<4>(); }
struct Tc { Tm p[2]; I m[2], h[4]; };                                                           // real and imaginary part, their magnitudes, the bounds of the four products
static void eval_poly(const std::vector<char> &use, const I pc[2], const I P[14][10], std::vector<Tc> &V) {
  V.resize(G.size()); I one = I(1).shl(UNIT);
  for (size_t k = 0; k < G.size(); k++) { if (!use[k]) continue; const Node &g = G[k]; Tc &r = V[k]; r = Tc();
    if (g.op == 'c') r.p[0].c[0] = g.re, r.p[1].c[0] = g.im;
    else if (g.op == 'v') { int t = g.a < 9 ? g.a : g.a - 9; if (t < 2) r.p[0].c[0] = pc[t], r.p[0].c[1 + t] = one; else for (int i = 0; i < 10; i++) r.p[0].c[i] = P[t - 2][i], r.p[1].c[i] = P[t + 5][i]; }
    else if (g.op == '+') for (int q = 0; q < 2; q++) for (int i = 0; i < 10; i++) r.p[q].c[i] = V[g.a].p[q].c[i] + V[g.b].p[q].c[i];
    else if (g.op == '-') for (int q = 0; q < 2; q++) for (int i = 0; i < 10; i++) r.p[q].c[i] = V[g.a].p[q].c[i] - V[g.b].p[q].c[i];
    else if (g.op == 'n') for (int q = 0; q < 2; q++) for (int i = 0; i < 10; i++) r.p[q].c[i] = -V[g.a].p[q].c[i];
    else if (g.op == 'j') { r.p[0] = V[g.a].p[0]; for (int i = 0; i < 10; i++) r.p[1].c[i] = -V[g.a].p[1].c[i]; }
    else { const Tc &a = V[g.a], &b = V[g.b]; I u[10], v[10]; mul_part(a.p[0].c, b.p[0].c, u, r.h[0]); mul_part(a.p[1].c, b.p[1].c, v, r.h[1]); for (int i = 0; i < 10; i++) r.p[0].c[i] = u[i] - v[i];
      mul_part(a.p[0].c, b.p[1].c, u, r.h[2]); mul_part(a.p[1].c, b.p[0].c, v, r.h[3]); for (int i = 0; i < 10; i++) r.p[1].c[i] = u[i] + v[i]; }
    r.m[0] = mag(r.p[0].c); r.m[1] = mag(r.p[1].c); }
}
static void eval_error(const std::vector<char> &use, const I *r, std::vector<Tc> &V) {         // r: the 14 radii, or none
  for (size_t k = 0; k < G.size(); k++) { if (!use[k]) continue; const Node &g = G[k]; Tc &x = V[k]; I &e = x.p[0].e, &f = x.p[1].e;
    if (g.op == 'c') e = f = I();
    else if (g.op == 'v') { int t = g.a < 9 ? g.a : g.a - 9; if (t < 2 || !r) e = f = I(); else e = r[t - 2], f = r[t + 5]; }
    else if (g.op == 'n' || g.op == 'j') e = V[g.a].p[0].e, f = V[g.a].p[1].e;
    else if (g.op != '*') e = V[g.a].p[0].e + V[g.b].p[0].e, f = V[g.a].p[1].e + V[g.b].p[1].e;
    else { const Tc &a = V[g.a], &b = V[g.b]; const I &p = a.p[0].e, &q = a.p[1].e, &s = b.p[0].e, &t = b.p[1].e;
      e = x.h[0] + err_part(a.m[0], p, b.m[0], s) + x.h[1] + err_part(a.m[1], q, b.m[1], t); f = x.h[2] + err_part(a.m[0], p, b.m[1], t) + x.h[3] + err_part(a.m[1], q, b.m[0], s); } }
}
static void radii(const I pc[2], const I h[2], const I P[14][10], const I Y[14][14], const I Y1[2][14][14], I r[14]) {
  static std::vector<Tc> R, S; set_box(h); eval_poly(in_rows, pc, P, R); eval_error(in_rows, nullptr, R); eval_poly(in_slopes, pc, P, S);
  static I yt[14][14][10], my[14][14]; for (int a = 0; a < 14; a++) for (int c = 0; c < 14; c++) { yt[a][c][0] = Y[a][c]; yt[a][c][1] = Y1[0][a][c]; yt[a][c][2] = Y1[1][a][c]; my[a][c] = mag(yt[a][c]); }
  I Ym[14]; for (int a = 0; a < 14; a++) { I acc[10], e; for (int c = 0; c < 14; c++) { const Tc &z = R[ROWS[c % 7]]; const Tm &f = z.p[c / 7]; I p[10], hb; mul_part(yt[a][c], f.c, p, hb); for (int i = 0; i < 10; i++) acc[i] += p[i]; e += hb + err_part(my[a][c], I(), z.m[c / 7], f.e); } Ym[a] = mag(acc) + e; }
  static I Sc[14][14][10], fix[14][14]; static const I *se[14][14];
  for (int c = 0; c < 14; c++) for (int b = 0; b < 14; b++) { const Tc &z = S[SLOPES[c % 7][b % 7]]; int q = (c < 7) != (b < 7), minus = c < 7 && b >= 7; for (int i = 0; i < 10; i++) Sc[c][b][i] = minus ? -z.p[q].c[i] : z.p[q].c[i]; }
  I one = I(1).shl(UNIT);
  for (int a = 0; a < 14; a++) for (int b = 0; b < 14; b++) { I acc[10], e; for (int c = 0; c < 14; c++) { I p[10], hb; mul_part(yt[a][c], Sc[c][b], p, hb); for (int i = 0; i < 10; i++) acc[i] += p[i]; e += hb; } for (int i = 0; i < 10; i++) acc[i] = -acc[i]; if (a == b) acc[0] += one; fix[a][b] = mag(acc) + e; }
  for (int c = 0; c < 14; c++) for (int b = 0; b < 14; b++) se[c][b] = &S[SLOPES[c % 7][b % 7]].p[(c < 7) != (b < 7)].e;
  for (int a = 0; a < 14; a++) r[a] = I(1);
  for (int it = 0; it < 40; it++) { eval_error(in_slopes, r, S); J8 T[14]; bool ok = true; double worst = -1e300;
    for (int a = 0; a < 14; a++) { J8 t = Ym[a].to<8>().shl(UNIT); for (int b = 0; b < 14; b++) { I m = fix[a][b]; for (int c = 0; c < 14; c++) m += ceil_shift(umul(my[a][c], *se[c][b]), UNIT).to<4>(); t += umul(m, r[b]); } T[a] = t;
      J8 l = r[a].to<8>().shl(UNIT); if (!(t < l)) ok = false; double u = 0, v = 0; for (int i = 7; i >= 0; i--) u = u * 0x1p64 + (double)t.w[i], v = v * 0x1p64 + (double)l.w[i]; worst = std::max(worst, u / v); }
    if (ok) return; if (it >= 8 && worst > 1e6) throw Fault("no record over this part");
    for (int a = 0; a < 14; a++) { J8 q = umul(T[a], Int<1>(1250)).shr(UNIT).to<8>(); u64 c = 0; for (int i = 7; i >= 0; i--) { u128 s = (u128)c << 64 | q.w[i]; q.w[i] = (u64)(s / 1000); c = (u64)(s % 1000); } I n = q.to<4>() + I(1); if (r[a] < n) r[a] = n; } }
  throw Fault("no record over this part");
}

// ---------------------------------------------------------------- one part
static I PC[2], H[2]; static int DEGREE; static Poly ROOT[7];
static I round40(const I &v) { I q = v.shr(40), rest = v - q.shl(40); if (!(rest < I(1ll << 39))) q += I(1); return q.shl(40); }
static I int_round(double v, int k) {                                                          // int(round(v 2^80)), for a scaled chart then int(round(.. / 2^k))
  double t = std::nearbyint(v * 0x1p80); if (k > 0) t = std::nearbyint(std::ldexp(t, -k)); if (t == 0) return I(); int e; double m = std::frexp(std::fabs(t), &e); I r((long long)std::ldexp(m, 53)); r = e >= 53 ? r.shl(e - 53) : r.shr(53 - e); return t < 0 ? -r : r;
}
struct Pack { std::vector<u64> w; long at; void put(const I &v, int bits, const char *what) { I u = v + I(1).shl(bits - 1); if (u.negative() || u.bits() > bits) throw Fault(std::string("a field is too wide: ") + what); long q = at / 64; int s = at % 64; if ((size_t)(q + 6) > w.size()) w.resize(q + 6); for (int i = 0; i < 4; i++) { w[q + i] |= u.w[i] << s; if (s) w[q + i + 1] |= u.w[i] >> (64 - s); } at += bits; } };
static void part(int s, int j, int w1, int w2) {
  auto fdiv = [](const I &a, int b) { I q; bool n = a.negative(); I x = n ? -a : a; u64 c = 0; for (int i = 3; i >= 0; i--) { u128 t = (u128)c << 64 | x.w[i]; q.w[i] = (u64)(t / b); c = (u64)(t % b); } return n ? -(q + I(c ? 1 : 0)) : q; };
  auto edge = [&](int t, int i) { I a = PC[t] - H[t], b = PC[t] + H[t]; return i == s ? b : a + fdiv(smul(b - a, I(i)).to<4>(), s); };
  int k = j / s, l = j % s; I c[2], half[2]; for (int t = 0; t < 2; t++) { int i = t ? l : k; I lo = edge(t, i), hi = edge(t, i + 1); c[t] = (lo + hi).shr(1); half[t] = hi - c[t]; }
  Real p[2] = {Real::of(c[0]), Real::of(c[1])}, q[2] = {Real::of(c[0] - PC[0]), Real::of(c[1] - PC[1])}; Cx x[7]; Real pw[10]; pw[0] = Real::of(I(1).shl(UNIT)); for (int m = 1; m < 10; m++) pw[m] = MI[m] ? pw[idx(MI[m] - 1, MJ[m])] * q[0] : pw[idx(0, MJ[m] - 1)] * q[1];
  for (int i = 0; i < 7; i++) for (int m = 0; m < 10; m++) x[i] = x[i] + Cx{ROOT[i].c[m].re * pw[m], ROOT[i].c[m].im * pw[m]};
  refine(p, x); Poly X[7]; Dual at[7]; taylor(p, x, DEGREE, X, at); I P[14][10]; for (int i = 0; i < 7; i++) for (int m = 0; m < 10; m++) P[i][m] = X[i].c[m].re.nearest(), P[i + 7][m] = X[i].c[m].im.nearest();
  // the approximate inverse and its derivatives, in double steps
  int K = SCALE < 0 ? 0 : SCALE; cd J0[7][7], Y0[7][7], N0[7][7], P0[14], D[14]; jacobian_of(at, J0); inverse(J0, SKY, Y0);
  for (int i = 0; i < 7; i++) for (int t = 0; t < 2; t++) { Cx z = at[i].d[7 + t]; P0[2 * i + t] = {to_double(z.re.twice(K)), to_double(z.im.twice(K))}; }
  for (int i = 0; i < 7; i++) for (int m = 0; m < 7; m++) N0[i][m] = neg(Y0[i][m]); product(N0, P0, 2, SKY, D);
  double a0, b0; if (SCALE < 0) a0 = to_double(p[0]), b0 = to_double(p[1]); else { I wx = -(I(1).shl(79)), wy = parse<4>("1046960471077192669696698"); a0 = to_double(Real::of(wx) + p[0].twice(-K)); b0 = to_double(Real::of(wy) + p[1].twice(-K)); }
  cd xf[7]; for (int i = 0; i < 7; i++) xf[i] = {to_double(x[i].re), to_double(x[i].im)}; static I Y[14][14], Y1[2][14][14];
  auto blocks = [&](const cd M[7][7], int k2, I out[14][14]) { for (int i = 0; i < 7; i++) for (int m = 0; m < 7; m++) { I re = round40(int_round(M[i][m].re, k2)), im = round40(int_round(M[i][m].im, k2)), mi = round40(int_round(-M[i][m].im, k2)); out[i][m] = out[i + 7][m + 7] = re; out[i][m + 7] = mi; out[i + 7][m] = im; } };
  blocks(Y0, 0, Y);
  for (int t = 0; t < 2; t++) { const double hh = 1e-7; double dp[2] = {0.0, 0.0}; dp[t] = hh; cd xp[7], xn[7], Jp[7][7], Jn[7][7], M[49], A[49], B[49];
    for (int i = 0; i < 7; i++) { cd d = mul(D[2 * i + t], hh); xp[i] = add(xf[i], d); xn[i] = sub(xf[i], d); } jacobian_double(a0 + dp[0], b0 + dp[1], xp, Jp); jacobian_double(a0 - dp[0], b0 - dp[1], xn, Jn);
    volatile double two = 2 * hh; double e = 1.0 / two; for (int i = 0; i < 7; i++) for (int m = 0; m < 7; m++) { cd d = sub(Jp[i][m], Jn[i][m]); M[7 * i + m] = {d.re * e, d.im * e}; }
    product(N0, M, 7, SKY, A); cd A2[7][7], Z[49]; memcpy(A2, A, sizeof A2); for (int i = 0; i < 7; i++) for (int m = 0; m < 7; m++) Z[7 * i + m] = Y0[i][m]; product(A2, Z, 7, SKY, B); cd B2[7][7]; memcpy(B2, B, sizeof B2); blocks(B2, K, Y1[t]); }
  I r[14]; radii(c, half, P, Y, Y1, r);
  Pack o; o.at = 0; o.put(I(), w1, "0"); o.put(c[0], w1, "centre"); o.put(c[1], w1, "centre"); o.put(half[0], w1, "half width"); o.put(half[1], w1, "half width"); for (int i = 0; i < 14; i++) for (int m = 0; m < 10; m++) o.put(P[i][m], w1, "polynomial"); for (int i = 0; i < 14; i++) o.put(r[i], w1, "radius");
  for (int t = 0; t < 3; t++) for (int i = 0; i < 14; i++) for (int m = 0; m < 14; m++) o.put((t ? Y1[t - 1] : Y)[i][m].shr(40), w2, "inverse");
  size_t n = o.w.size(); while (n > 1 && !o.w[n - 1]) n--; std::string z; char b[20]; snprintf(b, sizeof b, "%llx", (unsigned long long)o.w[n - 1]); z = b; for (size_t i = n - 1; i-- > 0;) { snprintf(b, sizeof b, "%016llx", (unsigned long long)o.w[i]); z += b; } puts(z.c_str());
}
int main() {
  std::ios::sync_with_stdio(false); std::string t; auto word = [&] { std::string s; if (!(std::cin >> s)) throw Fault("the input ends"); return s; }; auto num = [&] { return atoi(word().c_str()); };
  while (std::cin >> t) try {
    if (t == "CHART") { int n = num(); G.assign(n, Node()); for (Node &g : G) { g.op = word()[0]; if (g.op == 'c') g.re = parse<4>(word()), g.im = parse<4>(word()); else { g.a = num(); if (g.op != 'v' && g.op != 'n' && g.op != 'j') g.b = num(); } }
      in_rows.assign(n, 0); in_slopes.assign(n, 0); if (word() != "ROWS") throw Fault("ROWS"); for (int &r : ROWS) mark(in_rows, r = num()); if (word() != "SLOPES") throw Fault("SLOPES"); for (auto &r : SLOPES) for (int &x : r) mark(in_slopes, x = num()); if (word() != "SCALE") throw Fault("SCALE"); SCALE = num(); }
    else if (t == "KIND") SKY = num();
    else if (t == "PARENT") { for (I &x : PC) x = parse<4>(word()); for (I &x : H) x = parse<4>(word()); Cx x[7]; for (Cx &z : x) z.re = Real::of(parse<4>(word())); for (Cx &z : x) z.im = Real::of(parse<4>(word())); DEGREE = num(); Real p[2] = {Real::of(PC[0]), Real::of(PC[1])}; refine(p, x); Dual at[7]; taylor(p, x, DEGREE, ROOT, at); }
    else if (t == "PART") { int s = num(), j = num(), w1 = num(), w2 = num(); part(s, j, w1, w2); fflush(stdout); }
    else throw Fault("no such order: " + t);
  } catch (const Fault &f) { printf("FAULT %s\n", f.what()); fflush(stdout); }
}
