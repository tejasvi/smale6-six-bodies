/* NOTICES.  This file was written for these texts, but some of its operations stand in the order of free libraries, so that the last digits are the same:
   NumPy (https://github.com/numpy/numpy; numpy/_core/src/npymath) for products and whole powers of complex numbers.  Changed: one number at a time, without the cases of infinite numbers.
   pocketfft, the library inside NumPy (https://gitlab.mpcdf.mpg.de/mtr/pocketfft; authors Martin Reinecke and Peter Bell), for the Fourier transform of length 16.  Changed: written out for this one length.
   The absolute value of a complex number is the formula with a correction of C. F. Borges, "An improved algorithm for hypot(a, b)", arXiv 1904.09481, or the root with one fused step.
   The notices of the two libraries:

   Copyright (c) 2005-2025, NumPy Developers.
   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

       * Redistributions of source code must retain the above copyright
          notice, this list of conditions and the following disclaimer.

       * Redistributions in binary form must reproduce the above
          copyright notice, this list of conditions and the following
          disclaimer in the documentation and/or other materials provided
          with the distribution.

       * Neither the name of the NumPy Developers nor the names of any
          contributors may be used to endorse or promote products derived
          from this software without specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
   "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
   LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
   A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
   OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
   SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
   LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
   DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
   THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

   Copyright (C) 2010-2022 Max-Planck-Society
   Copyright (C) 2019-2020 Peter Bell
   All rights reserved.

   Redistribution and use in source and binary forms, with or without modification,
   are permitted provided that the following conditions are met:

   * Redistributions of source code must retain the above copyright notice, this
     list of conditions and the following disclaimer.
   * Redistributions in binary form must reproduce the above copyright notice, this
     list of conditions and the following disclaimer in the documentation and/or
     other materials provided with the distribution.
   * Neither the name of the copyright holder nor the names of its contributors may
     be used to endorse or promote products derived from this software without
     specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
   ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
   WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
   DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
   ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
   (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
   LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
   ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
   SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
// floats.h: the double-precision part, step by step in the order in which the numbers were first computed (Python with numpy); compile with -ffp-contract=off.
#pragma once
#include <cmath>
#include <vector>
#include "exact.h"
struct C { double r, i; };
static inline C operator+(C a, C b) { return {a.r + b.r, a.i + b.i}; }
static inline C operator-(C a, C b) { return {a.r - b.r, a.i - b.i}; }
static inline C operator*(C a, C b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C power(C a, int n) { if (n == 1) return a; if (n == 2) return a * a; if (n == 3) return a * (a * a); if (a.r == 0 && a.i == 0) return {0, 0}; C aa = {1, 0}, p = a; for (int m = 1;;) { if (n & m) aa = aa * p; m <<= 1; if (n < m) break; p = p * p; } return aa; }
static inline double size(C a) { return std::sqrt(a.r * a.r + a.i * a.i); }      // no C library
// x^n of a real number, rounded once: whole numbers of up to 64 x 40 bits
static double powr(double x, int n) { if (x == 0 || n == 1) return x; int e; double f = std::frexp(x, &e); u64 m = (u64)std::ldexp(std::fabs(f), 53); e -= 53; while (!(m & 1)) { m >>= 1; e++; } if (m == 1) return std::ldexp((x < 0 && n % 2) ? -1.0 : 1.0, e * n);
  std::vector<u64> v{1}; for (int k = 0; k < n; k++) { u128 c = 0; for (auto &w : v) { c += (u128)w * m; w = (u64)c; c >>= 64; } if (c) v.push_back((u64)c); }
  int L = 64 * (int)v.size() - __builtin_clzll(v.back()), s = L - 53; double r; if (s <= 0) r = std::ldexp((double)v[0], e * n); else { auto bit = [&](int i) { return i < 0 ? 0 : (int)(v[i / 64] >> (i % 64) & 1); }; u64 t = 0; for (int i = 0; i < 53; i++) t |= (u64)bit(s + i) << i; bool low = false; for (int i = 0; i < s - 1 && !low; i++) low = bit(i); if (bit(s - 1) && (low || (t & 1))) t++; r = std::ldexp((double)t, s + e * n); }
  return (x < 0 && n % 2) ? -r : r; }
/* one linear system and the inverse, 6 rows, in the steps of OpenBLAS on processors with AVX-512 (fused where it fuses) */
#include "linear6.h"
#include "equations.h"
// term by term out of the expanded equations (the inverted chart is evaluated in this way)
static void terms(const Rows &R, const C *u, C s, bool real, C x, C *F, C *J) { C P[8][130]; for (int i = 0; i < 8; i++) { C b = i < 6 ? u[i] : i == 6 ? s : x; for (int e = 1; e <= R.top[i]; e++) P[i][e] = i == 6 && real ? C{powr(b.r, e), 0} : power(b, e); }
  if (F) for (int l = 0; l < 6; l++) { C v = {0, 0}; for (auto &t : R.p[l]) { C m = {(double)t.k, 0}; for (int i = 0; i < 8; i++) if (t.e[i]) m = m * P[i][t.e[i]]; v = v + m; } F[l] = v; }
  if (J) for (int l = 0; l < 6; l++) { for (int j = 0; j < 6; j++) J[6 * l + j] = {0, 0}; for (auto &t : R.p[l]) for (int j = 0; j < 6; j++) { int e = t.e[j]; if (!e) continue; C m = {(double)(t.k * e), 0}; for (int i = 0; i < 8; i++) { int f = t.e[i]; if (i == j) { if (f > 1) m = m * P[i][f - 1]; } else if (f) m = m * P[i][f]; } J[6 * l + j] = J[6 * l + j] + m; } } }
struct Way { const Eq *E; const Rows &R; Way(const Eq *e, const Rows &r) : E(e), R(r) {}
  void F(const C *u, C s, bool real, C x, C *v) const { if (E) E->F(u, s, real, x, v); else terms(R, u, s, real, x, v, nullptr); }
  void J(const C *u, C s, bool real, C x, C *v) const { if (E) E->J(u, s, real, x, v); else terms(R, u, s, real, x, nullptr, v); }
  bool newton(C *u, C s, bool real, C x, int its = 40, double tol = 1e-14) const { C F[6], J[36], d[6]; for (int k = 0; k < its; k++) { this->F(u, s, real, x, F); this->J(u, s, real, x, J); solve6(J, F, d); double a = 0, b = 0; for (int i = 0; i < 6; i++) { u[i] = u[i] - d[i]; if (!std::isfinite(u[i].r) || !std::isfinite(u[i].i)) return false; a = std::fmax(a, size(d[i])); b = std::fmax(b, size(u[i])); } if (a < tol * (1 + b)) return true; } return false; }
  // from (s0, x0) to (s, x) in equal steps of at most `step`; the parts are formed as numpy forms them: (d * k) / m = (d * k) times 1 / m
  bool go(C *u, C s0, C x0, C s, C x, double step) const { C ds = s - s0, dx = x - x0; double g = size(dx), h = size(ds); int m = (int)((g > h ? g : h) / step) + 1; if (m < 1) m = 1; double w = 1.0 / m; bool S = ds.r != 0 || ds.i != 0, X = dx.r != 0 || dx.i != 0;
    for (int k = 1; k <= m; k++) { auto part = [&](C o, C d) { return o + C{d.r * k * w, d.i * k * w}; }; if (!newton(u, S ? part(s0, ds) : s, false, X ? part(x0, dx) : x)) return false; } return true; } };
/* transform of 16 points: a pass of two, then a pass of eight */
static const double HS = 0.707106781186547524400844362104849; static const C TW[8] = {{1, 0}, {0.92387953251128675613, 0.38268343236508977173}, {0x1.6a09e667f3bccp-1, 0x1.6a09e667f3bcdp-1}, {0.38268343236508977173, 0.92387953251128675613}, {0, 1}, {-0.38268343236508977173, 0.92387953251128675613}, {-0x1.6a09e667f3bcdp-1, 0x1.6a09e667f3bccp-1}, {-0.92387953251128675613, 0.38268343236508977173}};
static inline void r90(C &a) { double t = -a.r; a.r = a.i; a.i = t; }
static inline void r45(C &a) { double t = a.r; a.r = HS * (a.r + a.i); a.i = HS * (a.i - t); }
static inline void r135(C &a) { double t = a.r; a.r = HS * (a.i - a.r); a.i = HS * (-t - a.i); }
static void fft16(C *c, int st) { C h[2][8]; for (int i = 0; i < 8; i++) { C a = c[i * st], b = c[(i + 8) * st]; h[0][i] = a + b; C d = a - b; h[1][i] = i ? C{d.r * TW[i].r + d.i * TW[i].i, d.i * TW[i].r - d.r * TW[i].i} : d; }
  for (int k = 0; k < 2; k++) { const C *x = h[k]; C a1 = x[1] + x[5], a5 = x[1] - x[5], a3 = x[3] + x[7], a7 = x[3] - x[7], t = a1; a1 = a1 + a3; a3 = t - a3; r90(a3); r90(a7); t = a5; a5 = a5 + a7; a7 = t - a7; r45(a5); r135(a7);
    C a0 = x[0] + x[4], a4 = x[0] - x[4], a2 = x[2] + x[6], a6 = x[2] - x[6], p = a0 + a2, q = a0 - a2; auto O = [&](int j) -> C & { return c[(k + 2 * j) * st]; }; O(0) = p + a1; O(4) = p - a1; O(2) = q + a3; O(6) = q - a3; r90(a6); C v = a4 + a6, w = a4 - a6; O(1) = v + a5; O(5) = v - a5; O(3) = w + a7; O(7) = w - a7; } }
/* the sixteen points of the circle: exp(2 pi i j / 16) as the C library gives them */
#include "circle.h"
struct Fit { C Y[16][16][6], J[16][16][36]; };
static bool fit(const Way &P, const C *yc, double s0, C t0, double Rs, double Rt, Fit &f) {
  for (int j = 0; j < 16; j++) { C sg = {Rs * CIRCLE[j].r, Rs * CIRCLE[j].i}, s = {s0 + sg.r, 0 + sg.i}, y[6]; for (int i = 0; i < 6; i++) y[i] = yc[i]; if (!P.go(y, {s0, 0}, t0, s, t0, Rs / 4)) return false;
    for (int k = 0; k < 16; k++) { C ta = {Rt * CIRCLE[k].r, Rt * CIRCLE[k].i}, x = t0 + ta, z[6], Jm[36]; for (int i = 0; i < 6; i++) z[i] = y[i]; if (!P.go(z, s, t0, s, x, Rt / 4)) return false; for (int i = 0; i < 6; i++) f.Y[j][k][i] = z[i]; P.J(z, s, false, x, Jm); inverse6(Jm, f.J[j][k]); } }
  for (int i = 0; i < 6; i++) { for (int k = 0; k < 16; k++) fft16(&f.Y[0][k][i], 16 * 6); for (int j = 0; j < 16; j++) fft16(&f.Y[j][0][i], 6); }
  for (int i = 0; i < 36; i++) { for (int k = 0; k < 16; k++) fft16(&f.J[0][k][i], 16 * 36); for (int j = 0; j < 16; j++) fft16(&f.J[j][0][i], 36); }
  return true; }
static inline i128 whole(double v) { v = std::ldexp(v, 60); return std::fabs(v) < 9007199254740992.0 ? (i128)std::nearbyint(v) : (i128)v; }
static void poly(TM &o, int deg, const C *c, int sa, int sb, double k) { clear(o); o.n = deg + 1; for (int a = 0; a <= deg; a++) { o.len[a] = deg + 1 - a; for (int b = 0; a + b <= deg; b++) { C v = c[a * sa + b * sb]; v = {v.r / 256, v.i / 256}; if (k != 1) v = {v.r * k, v.i * k}; o.c[a][b] = {whole(std::ldexp(v.r, -a - b)), whole(std::ldexp(v.i, -a - b))}; } } }
