/* NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
   OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
   Changed: plain C for small matrices in place of assembler and of blocks for the cache.
   NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_unary_complex.dispatch.c.src) for the absolute value of a complex number.  Changed: one number at a time, without the cases of infinite numbers.
   Their notices:

   Copyright 2009, 2010 The University of Texas at Austin.
   All rights reserved.

   Redistribution and use in source and binary forms, with or
   without modification, are permitted provided that the following
   conditions are met:

   1. Redistributions of source code must retain the above
   copyright notice, this list of conditions and the following
   disclaimer.

   2. Redistributions in binary form must reproduce the above
   copyright notice, this list of conditions and the following
   disclaimer in the documentation and/or other materials
   provided with the distribution.

   THIS  SOFTWARE IS PROVIDED  BY THE  UNIVERSITY OF  TEXAS AT
   AUSTIN  ``AS IS''  AND ANY  EXPRESS OR  IMPLIED WARRANTIES,
   INCLUDING, BUT  NOT LIMITED  TO, THE IMPLIED  WARRANTIES OF
   MERCHANTABILITY  AND FITNESS FOR  A PARTICULAR  PURPOSE ARE
   DISCLAIMED.  IN  NO EVENT SHALL THE UNIVERSITY  OF TEXAS AT
   AUSTIN OR CONTRIBUTORS BE  LIABLE FOR ANY DIRECT, INDIRECT,
   INCIDENTAL,  SPECIAL, EXEMPLARY,  OR  CONSEQUENTIAL DAMAGES
   (INCLUDING, BUT  NOT LIMITED TO,  PROCUREMENT OF SUBSTITUTE
   GOODS  OR  SERVICES; LOSS  OF  USE,  DATA,  OR PROFITS;  OR
   BUSINESS INTERRUPTION) HOWEVER CAUSED  AND ON ANY THEORY OF
   LIABILITY, WHETHER  IN CONTRACT, STRICT  LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE)  ARISING IN ANY WAY OUT
   OF  THE  USE OF  THIS  SOFTWARE,  EVEN  IF ADVISED  OF  THE
   POSSIBILITY OF SUCH DAMAGE.

   The views and conclusions contained in the software and
   documentation are those of the authors and should not be
   interpreted as representing official policies, either expressed
   or implied, of The University of Texas at Austin.

   Copyright (c) 2011-2014, The OpenBLAS Project
   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

      1. Redistributions of source code must retain the above copyright
         notice, this list of conditions and the following disclaimer.

      2. Redistributions in binary form must reproduce the above copyright
         notice, this list of conditions and the following disclaimer in
         the documentation and/or other materials provided with the
         distribution.
      3. Neither the name of the OpenBLAS project nor the names of
         its contributors may be used to endorse or promote products
         derived from this software without specific prior written
         permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
   AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
   IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
   ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
   LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
   DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
   SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
   CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
   OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE
   USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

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
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
/* The length of a complex number is formed after C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019), as the GNU C Library does it. */
// radii.h: the radii and scales of a tile.  The kernel's test is a computation with whole numbers in units of 2^-80; polynomials of degree 2, 3 or 5
// in the two parameters carry a bound for the rest.  The same computation, with the same roundings, chooses the scales sc and the radii rCert, rTube.
#include "text.h"
struct Wide { U lo; I hi; };                      // hi 2^128 + lo
static inline void addProduct(Wide& s, I a, I b) {
  bool neg = (a < 0) != (b < 0);
  U x = a < 0 ? -(U)a : (U)a, y = b < 0 ? -(U)b : (U)b;
  uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64), y0 = (uint64_t)y, y1 = (uint64_t)(y >> 64);
  U p = (U)x0 * y0, q = (U)x0 * y1, r = (U)x1 * y0, t = (U)x1 * y1;
  U m = (p >> 64) + (uint64_t)q + (uint64_t)r, lo = (m << 64) | (uint64_t)p, hi = t + (q >> 64) + (r >> 64) + (m >> 64);
  if (neg) {
    bool c = s.lo < lo;
    s.lo -= lo, s.hi = (I)((U)s.hi - hi - c);
  } else {
    s.lo += lo;
    s.hi = (I)((U)s.hi + hi + (s.lo < lo));
  }
}
static inline I down(const Wide& s) { return (I)(((U)s.hi << 48) | (s.lo >> 80)); }      // floor(s / 2^80)
static inline I up(Wide s) {                                                             // ceiling
  s.lo += (U)ONE - 1;
  s.hi += s.lo < (U)ONE - 1;
  return down(s);
}
static I ratio(I a, I b, I d) {                   // ceiling of a b / d, all positive
  Wide s = {0, 0};
  addProduct(s, a, b);
  s.lo += (U)d - 1;
  s.hi += s.lo < (U)d - 1;
  if (!s.hi) return (I)(s.lo / (U)d);
  U r = 0, q = 0;
  int top = 127;
  while (!((U)s.hi >> top & 1)) top--;
  for (int k = top; k >= 0; k--) {
    r = r << 1 | ((U)s.hi >> k & 1), q <<= 1;
    if (r >= (U)d) r -= (U)d, q |= 1;
  }
  for (int k = 127; k >= 0; k--) {
    r = r << 1 | (s.lo >> k & 1), q <<= 1;
    if (r >= (U)d) r -= (U)d, q |= 1;
  }
  return (I)q;
}
static inline I floorMul(I a, I b) { Wide s = {0, 0}; addProduct(s, a, b); return down(s); }
static inline I ceilMul(I a, I b) { Wide s = {0, 0}; addProduct(s, a, b); return up(s); }
struct C2 { I r, i; };
static inline I size(const C2& c) { return (c.r < 0 ? -c.r : c.r) + (c.i < 0 ? -c.i : c.i); }
static inline I halfDown(I a) { return a >> 1; }
template <int D> struct Poly {                    // degree D: coefficients and a bound for the rest
  static const int n = (D + 1) * (D + 2) / 2;
  C2 a[n];
  I e;
};
static const int FROM[7] = {0, 1, 3, 6, 10, 15, 21};      // the monomials of degree d are FROM[d] .. FROM[d + 1] - 1
static const int EXTRA[6] = {0, 0, 12, 20, 0, 42}, EXTRAH[6] = {0, 0, 6, 10, 0, 21};
template <int D> static void sizes(const Poly<D>& p, I* r) {   // r[d] = size of the part of degree d
  for (int d = 0; d <= D; d++) {
    r[d] = 0;
    for (int k = FROM[d]; k < FROM[d + 1]; k++) r[d] += size(p.a[k]);
  }
}
template <int D> static I bound(const Poly<D>& p) {
  I s = p.e;
  for (int k = 0; k < Poly<D>::n; k++) s += size(p.a[k]);
  return s;
}
static inline void addProduct(Wide& re, Wide& im, const C2& x, const C2& y) {
  addProduct(re, x.r, y.r), addProduct(re, -x.i, y.i);
  addProduct(im, x.r, y.i), addProduct(im, x.i, y.r);
}
template <int D> static void multiply(const Poly<D>& p, const Poly<D>& q, Poly<D>& out) {
  Poly<D> r;
  for (int k = 0; k < Poly<D>::n; k++) {
    Wide re = {0, 0}, im = {0, 0};
    for (auto& t : PAIR[k]) addProduct(re, im, p.a[t.first], q.a[t.second]);
    r.a[k] = {down(re), down(im)};
  }
  I a[D + 1], b[D + 1], sa = 0, sb = 0;
  sizes<D>(p, a), sizes<D>(q, b);
  for (int d = 0; d <= D; d++) sa += a[d], sb += b[d];
  Wide e = {0, 0};
  for (int d = 1; d <= D; d++) {
    I t = 0;
    for (int f = D + 1 - d; f <= D; f++) t += b[f];
    addProduct(e, a[d], t);
  }
  addProduct(e, sa, q.e), addProduct(e, sb, p.e), addProduct(e, p.e, q.e);
  r.e = up(e) + EXTRA[D];
  out = r;
}
template <int D> static void addLinear(const I y[3][2], const Poly<D>& q, Poly<D>& sum) {   // sum += (a + b u + c v) q
  C2 l[3] = {{y[0][0], y[0][1]}, {y[1][0], y[1][1]}, {y[2][0], y[2][1]}};
  for (int k = 0; k < Poly<D>::n; k++) {
    Wide re = {0, 0}, im = {0, 0};
    for (auto& t : PAIR[k]) if (t.first < 3) addProduct(re, im, l[t.first], q.a[t.second]);
    sum.a[k].r += down(re), sum.a[k].i += down(im);
  }
  I r1 = size(l[1]) + size(l[2]), top = 0;
  for (int k = FROM[D]; k < FROM[D + 1]; k++) top += size(q.a[k]);
  Wide e = {0, 0};
  addProduct(e, r1, top), addProduct(e, size(l[0]) + r1, q.e);
  sum.e += up(e) + EXTRA[D];
}
template <int D> static void eval(const Chart& C, const std::vector<int>& use, const Poly<D>* w, const I* box, std::vector<Poly<D>>& v) {
  v.resize(C.N.size());
  const int n = Poly<D>::n;
  for (int k : use) {
    const Node& o = C.N[k];
    Poly<D>&r = v[k];
    const Poly<D>&p = v[o.a], &q = v[o.b];
    switch (o.op) {
      case VAR: r = w[o.a]; break;
      case PX: case PT: memset(&r, 0, sizeof r); r.a[0].r = box[o.op == PX ? 0 : 2], r.a[o.op == PX ? 1 : 2].r = box[o.op == PX ? 1 : 3]; break;
      case CST: memset(&r, 0, sizeof r); r.a[0] = {o.re * ONE, o.im * ONE}; break;
      case ADD: for (int i = 0; i < n; i++) r.a[i] = {p.a[i].r + q.a[i].r, p.a[i].i + q.a[i].i}; r.e = p.e + q.e; break;
      case SUB: for (int i = 0; i < n; i++) r.a[i] = {p.a[i].r - q.a[i].r, p.a[i].i - q.a[i].i}; r.e = p.e + q.e; break;
      case NEG: for (int i = 0; i < n; i++) r.a[i] = {-p.a[i].r, -p.a[i].i}; r.e = p.e; break;
      case MUL: multiply<D>(p, q, r); break;
      case SQ: multiply<D>(p, p, r); break;
      case CB: { Poly<D> t; multiply<D>(p, p, t); multiply<D>(t, p, r); break; }
      case SCI: for (int i = 0; i < n; i++) r.a[i] = {o.re * p.a[i].r, o.re * p.a[i].i}; r.e = o.re * p.e + (D == 2 ? 0 : EXTRA[D]); break;
      case HALF: for (int i = 0; i < n; i++) r.a[i] = {halfDown(p.a[i].r), halfDown(p.a[i].i)}; r.e = -((-p.e) >> 1) + EXTRAH[D]; break;
      case MULI: for (int i = 0; i < n; i++) r.a[i] = {-p.a[i].i, p.a[i].r}; r.e = p.e; break;
    }
  }
}
template <int D, int E> static void widen(const Poly<D>& p, Poly<E>& q) {
  memset(&q, 0, sizeof q);
  memcpy(q.a, p.a, sizeof p.a);
  q.e = p.e;
}
static double length(double x, double y) {        // |x + i y|
  x = fabs(x), y = fabs(y);
  if (x < y) std::swap(x, y);
  if (y <= x * 0x1p-54) return x + y;
  double t = y + y, d = x - y;
  return t >= x ? sqrt(fma_(t, x, d * d)) : sqrt(fma_(x, x, y * y));
}
static double toDouble(I a) { return (double)a; }         // nearest double
static double norm7(const double* v, bool sky) {
  double s = 0;
  if (sky) for (int i = 0; i < 7; i++) s = fma_(v[i], v[i], s);
  else for (int i = 0; i < 7; i++) s += v[i] * v[i];
  return sqrt(s);
}
static void apply7(const double M[7][7], const double* v, double* out) {   // M v
  for (int i = 0; i < 7; i++) {
    const double* a = M[i];
    double s = (a[0] * v[0] + a[2] * v[2]) + (a[1] * v[1] + a[3] * v[3]);
    out[i] = s + fma_(a[6], v[6], fma_(a[4], v[4], a[5] * v[5]));
  }
}
// the scales and radii: first the scales |w|, and if the test does not succeed with them, better ones; false when nothing was good
static bool radii(const Chart& C, Tile& T, bool sky) {
  static thread_local std::vector<Poly<3>> v3;
  static thread_local std::vector<Poly<5>> v5;
  static thread_local std::vector<Poly<2>> v2;
  Poly<3> z3[7];
  Poly<5> z5[7];
  for (int i = 0; i < 7; i++) {
    for (int m = 0; m < 10; m++) z3[i].a[m] = {T.z[i][m][0], T.z[i][m][1]};
    z3[i].e = 0;
    widen<3, 5>(z3[i], z5[i]);
  }
  eval<3>(C, C.use3, z3, T.box, v3);
  eval<5>(C, C.use5, z5, T.box, v5);
  I yf[7];
  for (int i = 0; i < 7; i++) {                   // size of (inverse) x (equations at the centre)
    Poly<3> s3;
    Poly<5> s5;
    memset(&s3, 0, sizeof s3);
    for (int j = 0; j < 5; j++) addLinear<3>(T.y[i][j], v3[C.ROW[j]], s3);
    widen<3, 5>(s3, s5);
    for (int j = 5; j < 7; j++) addLinear<5>(T.y[i][j], v5[C.ROW[j]], s5);
    yf[i] = bound<5>(s5);
  }
  double M[7][7];
  bool have = false;
  auto attempt = [&](const I* sc) {
    have = false;
    for (int i = 0; i < 7; i++) if (sc[i] <= 0) return false;
    I alpha = 0;
    for (int i = 0; i < 7; i++) alpha = std::max(alpha, ratio(yf[i], ONE, sc[i]));
    static const int mult[4] = {65, 42, 30, 23};
    for (int t = 0; t < 4; t++) {
      I rt = std::max(alpha * mult[t] / 10 + (1 << 24), (I)1 << 28), rho[7];
      Poly<2> u[7];
      for (int i = 0; i < 7; i++) {
        memcpy(u[i].a, z3[i].a, sizeof u[i].a);
        u[i].e = floorMul(rt, sc[i]);
        for (int m = 6; m < 10; m++) u[i].e += size(z3[i].a[m]);
      }
      eval<2>(C, C.useJ, u, T.box, v2);
      bool bad = false;
      double K[7][7];
      for (int i = 0; i < 7; i++) {
        rho[i] = 0;
        for (int c = 0; c < 7; c++) {
          Poly<2> s;
          memset(&s, 0, sizeof s);
          for (int m = 0; m < 7; m++) addLinear<2>(T.y[i][m], v2[C.JAC[m][c]], s);
          if (c == i) s.a[0].r = ONE - s.a[0].r;
          I b = bound<2>(s);
          K[i][c] = ldexp(toDouble(b), -80) + 1e-18;
          rho[i] += ratio(b, sc[c], sc[i]);
        }
        if (100 * rho[i] >= 60 * ONE) bad = true;
      }
      if (bad) {
        memcpy(M, K, sizeof M);
        have = true;
        continue;
      }
      I rc = (I)1 << 22;
      for (int i = 0; i < 7; i++) rc = std::max(rc, ratio(ratio(yf[i] + 2, ONE, ONE - rho[i]) + 4 + 2, ONE, sc[i]));
      rc = std::max(rc + rc / 20 + 64, (I)1 << 24);
      bool ok = true;
      for (int i = 0; i < 7 && ok; i++) {
        I a = floorMul(rt, sc[i]), b = floorMul(rc, sc[i]), c = ceilMul(rc, sc[i]);
        ok = 10 < a && 0 < b && 100 * c < 70 * a && 100 * rho[i] < 60 * ONE && 100 * (yf[i] + ceilMul(rho[i], a)) < 85 * a && yf[i] + ceilMul(rho[i], b) < b;
      }
      if (ok && T.kind == 3) for (int i = 0; i < 7 && ok; i++) {        // the mirror image lies in the tube
        I s = 0;
        for (int m = 0; m < 10; m++) s += size({z3[SIG[i]].a[m].r - z3[i].a[m].r, -z3[SIG[i]].a[m].i - z3[i].a[m].i});
        ok = s + ceilMul(rc, sc[SIG[i]]) < floorMul(rt, sc[i]);
      }
      if (!ok) continue;
      T.rCert = rc, T.rTube = rt;
      for (int i = 0; i < 7; i++) T.sc[i] = sc[i];
      return true;
    }
    return false;
  };
  double b[7], v[7];
  I sc[7];
  for (int i = 0; i < 7; i++) b[i] = std::max(length(real(T.z[i][0][0]), real(T.z[i][0][1])), 1e-3), sc[i] = std::max((I)1, units(b[i]));
  if (attempt(sc)) return true;
  if (!have) return false;
  double y[7];
  for (int i = 0; i < 7; i++) y[i] = ldexp(toDouble(yf[i]), -80), v[i] = b[i];
  double yn = norm7(y, sky) + 1e-30;
  for (int r = 0; r < 10; r++) {
    double q = norm7(v, sky) / yn, a[7];
    apply7(M, v, a);
    for (int i = 0; i < 7; i++) v[i] = a[i] + 0.3 * y[i] * q;
    double n = norm7(v, sky);
    if (n > 0) for (int i = 0; i < 7; i++) v[i] /= n;
  }
  double s[7];
  memcpy(s, v, sizeof s);
  std::sort(s, s + 7);
  for (int i = 0; i < 7; i++) sc[i] = std::max((I)1, units(std::min(std::max(v[i], s[3] * 1e-3), s[3] * 1e3)));
  return attempt(sc);
}
