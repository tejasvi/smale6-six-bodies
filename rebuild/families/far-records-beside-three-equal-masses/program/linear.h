// linear.h: small systems of complex linear equations in double precision, every single operation in a fixed order, so that the last digits are the same on every machine.
// The order is that of OpenBLAS (Copyright (c) 2011-2014, The OpenBLAS Project), the library behind numpy, on processors with AVX-512, where the numbers were made first.
// Its licence, BSD-3-Clause, stands in OPENBLAS_LICENSE.txt beside this file.
#pragma once
#include <cmath>
struct C { double r, i; };
static inline double mad(double a, double b, double c) { return __builtin_fma(a, b, c); }
static inline double pm(double a, double b, double c, double d) { return mad(a, b, -(c * d)); }
static inline double pp(double a, double b, double c, double d) { return mad(a, b, c * d); }
static inline C reciprocal(C z, bool fused) {
  if (std::fabs(z.r) >= std::fabs(z.i)) { double q = z.i / z.r, d = 1. / (z.r * (fused ? mad(q, q, 1.) : 1. + q * q)); return {d, -q * d}; }
  double q = z.r / z.i, d = 1. / (z.i * (fused ? mad(q, q, 1.) : 1. + q * q));
  return {q * d, -d};
}
static inline void exchange(C& a, C& b) { C t = a; a = b; b = t; }
static inline void less(C u, C z, C& c) { double p = pm(u.r, z.r, u.i, z.i), q = pp(u.r, z.i, u.i, z.r); c.r -= p; c.i -= q; }
// c -= sum over k of a(., k) b(k) for M = 4, 2 or 1 rows
template <int LD> static inline void less_block(int M, int K, const C* a, const C* b, C* c) {
  for (int i = 0; i < M; i++) {
    double pr = 0, pi = 0;
    if (M == 4) {
      double rr = 0, ri = 0, ir = 0, ii = 0;
      for (int k = 0; k < K; k++) { C z = a[i + k * LD]; rr = mad(z.r, b[k].r, rr); ri = mad(z.r, b[k].i, ri); ir = mad(z.i, b[k].r, ir); ii = mad(z.i, b[k].i, ii); }
      pr = rr - ii; pi = ri + ir;
    } else
      for (int k = 0; k < K; k++) { C z = a[i + k * LD]; double t = mad(z.i, b[k].i, -pr), s = mad(z.r, b[k].i, pi); pr = mad(z.r, b[k].r, -t); pi = mad(z.i, b[k].r, s); }
    c[i].r -= pr; c[i].i -= pi;
  }
}
// elimination with exchange of rows; a by columns; N <= 9
template <int N> static inline void eliminate(C* a, int* piv) {
  for (int j = 0; j < N; j++) {
    C* b = a + j * N;
    for (int i = 0; i < j; i++) if (piv[i] != i) exchange(b[i], b[piv[i]]);
    for (int i = 0; i < j - 1; i++) {
      C d = {-b[i].r, -b[i].i};
      for (int t = i + 1; t < j; t++) { C x = a[t + i * N]; double u = pm(d.r, x.r, d.i, x.i), v = pp(d.r, x.i, d.i, x.r); b[t].r += u; b[t].i += v; }
    }
    int m = N - j, m1 = m - m % 4;
    if (j > 0) for (int i = 0; i < m; i++) {
      C s = {0, 0};
      if (i < m1)
        for (int k = 0; k < j;) {
          int g = j - k >= 4 ? 4 : j - k >= 2 ? 2 : 1;
          C z = a[j + i + k * N];
          double rr = z.r * b[k].r, ir = z.i * b[k].r, ri = z.r * b[k].i, ii = z.i * b[k].i;
          for (int l = k + 1; l < k + g; l++) { C w = a[j + i + l * N]; rr = mad(w.r, b[l].r, rr); ir = mad(w.i, b[l].r, ir); ri = mad(w.r, b[l].i, ri); ii = mad(w.i, b[l].i, ii); }
          s.r += rr - ii; s.i += ir + ri; k += g;
        }
      else
        for (int k = 0; k < j; k++) { C z = a[j + i + k * N]; s.r += pm(z.r, b[k].r, z.i, b[k].i); s.i += pp(z.r, b[k].i, z.i, b[k].r); }
      b[j + i].r -= s.r; b[j + i].i -= s.i;
    }
    int p = j; double best = -1;
    for (int i = j; i < N; i++) { double q = std::fabs(b[i].r) + std::fabs(b[i].i); if (q > best) best = q, p = i; }
    piv[j] = p;
    C t = reciprocal(b[p], false);
    if (p != j) for (int k = 0; k <= j; k++) exchange(a[j + k * N], a[p + k * N]);
    for (int i = j + 1; i < N; i++) { double u = t.r * b[i].r - t.i * b[i].i, v = t.r * b[i].i + t.i * b[i].r; b[i].r = u; b[i].i = v; }
  }
}
template <int N> static inline void substitute(const C* a, const int* piv, const C* d, C* c) {
  for (int i = 0; i < N; i++) if (piv[i] != i) exchange(c[i], c[piv[i]]);
  for (int r = 0; r < N;) {
    int M = N - r >= 4 ? 4 : N - r >= 2 ? 2 : 1;
    if (r) less_block<N>(M, r, a + r, c, c + r);
    for (int i = r; i < r + M; i++) for (int k = i + 1; k < r + M; k++) less(c[i], a[k + i * N], c[k]);
    r += M;
  }
  int done = N;
  for (int s = 0; done > 0; s++) {
    if ((s == 0 && !(N & 1)) || (s == 1 && !(N & 2))) continue;
    int M = s == 0 ? 1 : s == 1 ? 2 : 4, r = done - M;
    if (done < N) less_block<N>(M, N - done, a + r + done * N, c + done, c + r);
    for (int i = done - 1; i >= r; i--) {
      c[i] = {pm(d[i].r, c[i].r, d[i].i, c[i].i), pp(d[i].r, c[i].i, d[i].i, c[i].r)};
      for (int k = r; k < i; k++) less(c[i], a[k + i * N], c[k]);
    }
    done = r;
  }
}
// A x = b, A by rows; x in the place of b
template <int N> static inline void solve(const C* A, C* b) {
  C a[N * N], d[N]; int piv[N];
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
  eliminate<N>(a, piv);
  for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], true);
  substitute<N>(a, piv, d, b);
}
template <int N> static inline void inverse(const C* A, C* X) {
  C a[N * N], d[N], c[N]; int piv[N];
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
  eliminate<N>(a, piv);
  for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], true);
  for (int j = 0; j < N; j++) {
    for (int i = 0; i < N; i++) c[i] = {i == j ? 1. : 0., 0.};
    substitute<N>(a, piv, d, c);
    for (int i = 0; i < N; i++) X[i * N + j] = c[i];
  }
}
