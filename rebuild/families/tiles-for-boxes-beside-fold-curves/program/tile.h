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
// tile.h: all 455 numbers of a tile certificate out of its box, its root and its seven scales, the same digits on every machine.
// The certificate was first computed with double operations in one of two orders (two forms of the matrix library); both orders are written out here step by step, with fused operations
// (one rounding for a product and a sum) named where they were used. Then the two radii follow by whole numbers in the unit 2^-80.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstring>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef uint64_t u64;
static const i128 ONE80 = (i128)1 << 80;

// ---------- complex numbers with plain double operations
struct C { double a, b; };
static inline C operator+(C p, C q) { return {p.a + q.a, p.b + q.b}; }
static inline C operator-(C p, C q) { return {p.a - q.a, p.b - q.b}; }
static inline C operator-(C p) { return {-p.a, -p.b}; }
static inline C operator*(C p, C q) { return {p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a}; }
static inline C times(double s, C p) { return {s * p.a, s * p.b}; }
static inline C turn(C p) { return {-p.b, p.a}; }      // i p
static inline double fma_(double x, double y, double z) { return __builtin_fma(x, y, z); }

// whole number in the unit 2^-80, halves upwards; and back
static i128 to80(double x) {
    if (x == 0.0) return 0;
    int e; const double m = std::frexp(x, &e); const int64_t n = (int64_t)std::ldexp(m, 53); const int s = e + 27;
    if (s >= 0) return (i128)n << s;
    if (s < -120) return 0;
    return ((i128)n + ((i128)1 << (-s - 1))) >> -s;
}
static double from80(i128 n) { return std::ldexp((double)n, -80); }

// ---------- extended precision (64 bits of mantissa, nearest, ties to even): the processor's own where it has it, else in whole numbers; both give the same digits
struct Soft80 {
    int e; u64 m; bool s;                                // (-1)^s m 2^e, m = 0 or with its highest bit set
    static Soft80 round(bool s, int e, u128 v, bool more) { if (!v) return {0, 0, false}; int n = 127; while (!(v >> n)) n--; const int d = n - 63; if (d <= 0) return {e + d, (u64)(v << -d), s}; const u128 r = v & (((u128)1 << d) - 1), h = (u128)1 << (d - 1); u64 m = (u64)(v >> d); if (r > h || (r == h && (more || (m & 1)))) { if (++m == 0) return {e + d + 1, (u64)1 << 63, s}; } return {e + d, m, s}; }
    Soft80() : e(0), m(0), s(false) {}
    Soft80(int e_, u64 m_, bool s_) : e(e_), m(m_), s(s_) {}
    Soft80(double x) : e(0), m(0), s(false) { if (x != 0) { int q; const double f = std::frexp(std::fabs(x), &q); m = (u64)std::ldexp(f, 53) << 11; e = q - 64; s = x < 0; } }
    explicit operator double() const { if (!m) return 0; u64 q = m >> 11; const u64 r = m & 2047; if (r > 1024 || (r == 1024 && (q & 1))) q++; const double v = std::ldexp((double)q, e + 11); return s ? -v : v; }
    Soft80 operator-() const { return {e, m, m ? !s : false}; }
    Soft80 operator*(const Soft80& o) const { if (!m || !o.m) return {}; return round(s != o.s, e + o.e, (u128)m * o.m, false); }
    Soft80 operator+(const Soft80& o) const {
        if (!m) return o; if (!o.m) return *this; const bool big = e > o.e || (e == o.e && m >= o.m); const Soft80 &a = big ? *this : o, &b = big ? o : *this; const int d = a.e - b.e; u128 x = (u128)a.m << 62, y = (u128)b.m << 62; bool rest = false;
        if (d > 125) { rest = true; y = 0; } else if (d) { rest = (y & (((u128)1 << d) - 1)) != 0; y >>= d; }
        if (a.s == b.s) return round(a.s, a.e - 62, x + y, rest); return round(a.s, a.e - 62, rest ? x - y - 1 : x - y, rest);
    }
    Soft80 operator-(const Soft80& o) const { return *this + -o; }
};
#if defined(__x86_64__) && !defined(NO_LONG_DOUBLE)
typedef long double Extended;
#else
typedef Soft80 Extended;
#endif

// ---------- the system F(z; x2, x3) = 0 in seven unknowns, and its Jacobian; T = double or Extended (the later pieces were polished with it)
template <class T> struct K { T a, b; };
template <class T> static inline K<T> operator+(K<T> p, K<T> q) { return {p.a + q.a, p.b + q.b}; }
template <class T> static inline K<T> operator-(K<T> p, K<T> q) { return {p.a - q.a, p.b - q.b}; }
template <class T> static inline K<T> operator-(K<T> p) { return {-p.a, -p.b}; }
template <class T> static inline K<T> operator*(K<T> p, K<T> q) { return {p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a}; }
template <class T> static inline K<T> by(double s, K<T> p) { return {(T)s * p.a, (T)s * p.b}; }
template <class T> static inline K<T> turn(K<T> p) { return {-p.b, p.a}; }
template <class T> static void system(const C z0[7], double x2, double x3, C F[7], C J[7][7]) {
    typedef K<T> E; E z[7]; for (int i = 0; i < 7; i++) z[i] = {(T)z0[i].a, (T)z0[i].b}; const E W2 = z[0], W3 = z[1], v02 = z[2], v12 = z[3], v03 = z[4], v13 = z[5], v23 = z[6]; const T O = T(0.0), I = T(1.0);
    const E Ix2 = {(T)-x2, I}, mIx2 = {(T)-x2, -I}, Ix3 = {(T)-x3, I}, mIx3 = {(T)-x3, -I}; const double x23 = x2 - x3;
    const E L02 = Ix2 * E{O - W2.a, I - W2.b}, L12 = mIx2 * E{O - W2.a, -I - W2.b}, L03 = Ix3 * E{O - W3.a, I - W3.b}, L13 = mIx3 * E{O - W3.a, -I - W3.b}, L23 = by(x23, W2 - W3);
    const E v02_2 = v02 * v02, v12_2 = v12 * v12, v03_2 = v03 * v03, v13_2 = v13 * v13, v23_2 = v23 * v23, a = v02_2 * v02, b = v12_2 * v12, c = v03_2 * v03, d = v13_2 * v13, e = v23_2 * v23;
    E A = W2 - W3; A.a = A.a - (T)x2; A.a = A.a + (T)x3; const E iB = turn(by(x3, W2) - by(x2, W3)), d0 = by(0.5, A - iB), d1 = by(0.5, A + iB), N = d1 * a - d0 * b; E S = a + d - e; S.a = S.a - I; const E adme = a * d - e;
    E f[7] = {v02_2 * L02, v12_2 * L12, v03_2 * L03, v13_2 * L13, v23_2 * L23, d1 * (a - c) - d0 * (b - d), iB * adme - N * S}; for (int i = 0; i < 5; i++) f[i].a = f[i].a + T(4.0); for (int i = 0; i < 7; i++) F[i] = {(double)f[i].a, (double)f[i].b};
    const E dd02 = {(T)0.5, (T)(-0.5 * x3)}, dd03 = {(T)-0.5, (T)(0.5 * x2)}, dd12 = {(T)0.5, (T)(0.5 * x3)}, dd13 = {(T)-0.5, (T)(-0.5 * x2)}, dd102 = {O, (T)x3}, dd103 = {O, (T)-x2};
    const E dN2 = dd12 * a - dd02 * b, dN3 = dd13 * a - dd03 * b, j40 = by(x23, v23_2);
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) J[i][j] = {0.0, 0.0};
    const auto put = [&](int i, int j, E v) { J[i][j] = {(double)v.a, (double)v.b}; };
    put(0, 0, -v02_2 * Ix2); put(0, 2, by(2.0, v02) * L02); put(1, 0, -v12_2 * mIx2); put(1, 3, by(2.0, v12) * L12); put(2, 1, -v03_2 * Ix3); put(2, 4, by(2.0, v03) * L03); put(3, 1, -v13_2 * mIx3); put(3, 5, by(2.0, v13) * L13);
    put(4, 0, j40); put(4, 1, -j40); put(4, 6, by(2.0, v23) * L23); put(5, 0, dd12 * (a - c) - dd02 * (b - d)); put(5, 1, dd13 * (a - c) - dd03 * (b - d));
    put(5, 2, by(3.0, d1) * v02_2); put(5, 3, by(3.0, -d0) * v12_2); put(5, 4, by(3.0, -d1) * v03_2); put(5, 5, by(3.0, d0) * v13_2); put(6, 0, dd102 * adme - dN2 * S); put(6, 1, dd103 * adme - dN3 * S);
    put(6, 2, by(3.0, iB * d - d1 * S - N) * v02_2); put(6, 3, by(3.0, d0 * S) * v12_2); put(6, 5, by(3.0, iB * a - N) * v13_2); put(6, 6, by(3.0, N - iB) * v23_2);
}

// ---------- the matrix library, form V (wide vectors) and form H (the older one); 7 x 7 only
// one step of a complex product as the compiled code took it: V fuses the first product, H does not
template <bool V> static inline C step(C p, C q) { return V ? C{fma_(p.a, q.a, -(p.b * q.b)), fma_(p.a, q.b, p.b * q.a)} : C{p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a}; }
struct Four { double p, q, u, v; void add(C l, C r) { p = fma_(l.a, r.a, p); q = fma_(l.b, r.b, q); u = fma_(l.a, r.b, u); v = fma_(l.b, r.a, v); } C end() const { return {p - q, u + v}; } };
// sum over l of left(l) * right(l), with rb = the size of the block of right-hand rows (4, 2, 1), six = six left-hand rows are taken together (form H then has another order)
template <bool V, class L, class R> static inline C block_sum(int l0, int l1, int rb, bool six, L left, R right) {
    if (V ? rb == 4 : !(rb == 4 && six)) { Four f{0, 0, 0, 0}; for (int l = l0; l < l1; l++) f.add(left(l), right(l)); return f.end(); }
    double r = 0, w = 0;
    for (int l = l0; l < l1; l++) {
        const C x = left(l), y = right(l);
        if (V) { r = fma_(x.a, y.a, fma_(-x.b, y.b, r)); w = fma_(x.a, y.b, fma_(x.b, y.a, w)); } else { r = fma_(-x.b, y.b, fma_(x.a, y.a, r)); w = fma_(x.b, y.a, fma_(x.a, y.b, w)); }
    }
    return {r, w};
}
static inline int block7(int j) { return j < 4 ? 4 : j < 6 ? 2 : 1; }
template <bool V> static void product(const C X[7][7], const C Y[7][7], C Z[7][7]) {
    for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) Z[i][j] = block_sum<V>(0, 7, block7(j), i < 6, [&](int l) { return X[i][l]; }, [&](int l) { return Y[l][j]; });
}
template <bool V> static void apply(const C Y[7][7], const C x[7], C out[7]) {
    for (int j = 0; j < 7; j++) {
        Four f[2] = {{0, 0, 0, 0}, {0, 0, 0, 0}}; for (int l = 0; l < 4; l++) f[l & 1].add(x[l], C{Y[j][l].a, Y[j][l].b});
        const C g0 = {f[0].p - f[0].q, f[0].u + f[0].v}, g1 = {f[1].p - f[1].q, f[1].u + f[1].v}, K = g1 + g0;
        const C t4 = step<V>(Y[j][4], x[4]), t5 = step<V>(Y[j][5], x[5]), t6 = step<V>(Y[j][6], x[6]);
        out[j] = K + (t6 + (t5 + t4));
    }
}
template <bool V> static C one_over(C p) {
    const auto den = [](double r, double x) { return 1.0 / (x * (V ? fma_(r, r, 1.0) : 1.0 + r * r)); };
    if (std::fabs(p.a) >= std::fabs(p.b)) { const double r = p.b / p.a, d = den(r, p.a); return {d, -r * d}; }
    const double r = p.a / p.b, d = den(r, p.b); return {r * d, -d};
}
// inverse by a left-looking LU with row exchanges, then two triangular solves in blocks 4, 2, 1
template <bool V> static void inverse(const C A[7][7], C X[7][7]) {
    const int n = 7; C M[7][7]; memcpy(M, A, sizeof M); int piv[7];
    for (int j = 0; j < n; j++) {
        for (int i = 0; i < j; i++) if (piv[i] != i) std::swap(M[i][j], M[piv[i]][j]);
        for (int i = 0; i + 1 < j; i++) { const C d = -M[i][j]; for (int k = i + 1; k < j; k++) M[k][j] = step<V>(d, M[k][i]) + M[k][j]; }
        const int m = n - j;
        if (j > 0) {
            const int m1 = m & ~3;
            for (int k = 0; k < m1; k++) {                                       // rows in blocks of four: two columns together, then one
                const C* r = M[j + k]; C y = {0, 0}; int c = 0;
                if (j & 2) {
                    const C x0 = M[0][j], x1 = M[1][j]; const double p = fma_(x1.a, r[1].a, x0.a * r[0].a), pi = fma_(x1.a, r[1].b, x0.a * r[0].b), q = fma_(x1.b, r[1].a, x0.b * r[0].a), qi = fma_(x1.b, r[1].b, x0.b * r[0].b);
                    y = y + C{p - qi, pi + q}; c = 2;
                }
                if (j & 1) { const C x0 = M[c][j]; y = y + C{x0.a * r[c].a - x0.b * r[c].b, x0.a * r[c].b + x0.b * r[c].a}; }
                M[j + k][j] = M[j + k][j] - y;
            }
            for (int k = m1; k < m; k++) { C y = {0, 0}; for (int c = 0; c < j; c++) y = y + step<V>(M[j + k][c], M[c][j]); M[j + k][j] = M[j + k][j] - y; }
        }
        int p = j; double best = -1; for (int i = j; i < n; i++) { const double q = std::fabs(M[i][j].a) + std::fabs(M[i][j].b); if (q > best) best = q, p = i; }
        piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) std::swap(M[j][c], M[p][c]);
        const C t = one_over<false>(M[j][j]);                                    // this step was compiled without fused operations in both forms
        for (int i = j + 1; i < n; i++) { const C x = M[i][j]; M[i][j] = {t.a * x.a - t.b * x.b, t.a * x.b + t.b * x.a}; }
    }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) X[i][j] = {i == j ? 1.0 : 0.0, 0.0};
    for (int i = 0; i < n; i++) if (piv[i] != i) for (int j = 0; j < n; j++) std::swap(X[i][j], X[piv[i]][j]);
    static const int B0[3] = {0, 4, 6}, BN[3] = {4, 2, 1}; C D[7]; for (int i = 0; i < n; i++) D[i] = one_over<V>(M[i][i]);
    for (int j = 0; j < n; j++) {
        for (int g = 0; g < 3; g++) {                                            // lower triangle, ones on the diagonal
            const int r0 = B0[g], m = BN[g];
            if (r0) for (int i = r0; i < r0 + m; i++) X[i][j] = X[i][j] - block_sum<V>(0, r0, m, false, [&](int l) { return X[l][j]; }, [&](int l) { return M[i][l]; });
            for (int i = r0; i < r0 + m; i++) for (int k = i + 1; k < r0 + m; k++) X[k][j] = X[k][j] - step<V>(X[i][j], M[k][i]);
        }
        for (int g = 2; g >= 0; g--) {                                           // upper triangle, from below
            const int r0 = B0[g], m = BN[g], e = r0 + m;
            if (e < n) for (int i = r0; i < e; i++) X[i][j] = X[i][j] - block_sum<V>(e, n, m, false, [&](int l) { return X[l][j]; }, [&](int l) { return M[i][l]; });
            for (int i = e - 1; i >= r0; i--) { X[i][j] = step<V>(D[i], X[i][j]); for (int k = r0; k < i; k++) X[k][j] = X[k][j] - step<V>(X[i][j], M[k][i]); }
        }
    }
}

// ---------- polynomials of degree 3 in the two scaled parameters: 1, u, v, u2, uv, v2, u3, u2v, uv2, v3
struct P3 { C c[10]; };
static inline P3 operator+(const P3& p, const P3& q) { P3 r; for (int i = 0; i < 10; i++) r.c[i] = p.c[i] + q.c[i]; return r; }
static inline P3 operator-(const P3& p, const P3& q) { P3 r; for (int i = 0; i < 10; i++) r.c[i] = p.c[i] - q.c[i]; return r; }
static P3 operator*(const P3& p, const P3& q) {
    const C *a = p.c, *b = q.c; P3 r;
    r.c[0] = a[0] * b[0]; r.c[1] = a[0] * b[1] + a[1] * b[0]; r.c[2] = a[0] * b[2] + a[2] * b[0]; r.c[3] = a[0] * b[3] + a[1] * b[1] + a[3] * b[0];
    r.c[4] = a[0] * b[4] + a[1] * b[2] + a[2] * b[1] + a[4] * b[0]; r.c[5] = a[0] * b[5] + a[2] * b[2] + a[5] * b[0]; r.c[6] = a[0] * b[6] + a[1] * b[3] + a[3] * b[1] + a[6] * b[0];
    r.c[7] = a[0] * b[7] + a[1] * b[4] + a[2] * b[3] + a[3] * b[2] + a[4] * b[1] + a[7] * b[0]; r.c[8] = a[0] * b[8] + a[1] * b[5] + a[2] * b[4] + a[4] * b[2] + a[5] * b[1] + a[8] * b[0];
    r.c[9] = a[0] * b[9] + a[2] * b[5] + a[5] * b[2] + a[9] * b[0]; return r;
}
static P3 half3(const P3& p) { P3 r; for (int i = 0; i < 10; i++) r.c[i] = times(0.5, p.c[i]); return r; }
static P3 turn3(const P3& p) { P3 r; for (int i = 0; i < 10; i++) r.c[i] = turn(p.c[i]); return r; }
static P3 only(double a, double b) { P3 r; for (C& x : r.c) x = {0, 0}; r.c[0] = {a, b}; return r; }
static void residual3(const P3 z[7], const P3& x2, const P3& x3, P3 F[7]) {
    const P3 &W2 = z[0], &W3 = z[1], I = only(0, 1), mI = only(0, -1), four = only(4, 0), one = only(1, 0);
    const P3 v02_2 = z[2] * z[2], v12_2 = z[3] * z[3], v03_2 = z[4] * z[4], v13_2 = z[5] * z[5], v23_2 = z[6] * z[6], a = v02_2 * z[2], b = v12_2 * z[3], c = v03_2 * z[4], d = v13_2 * z[5], e = v23_2 * z[6];
    F[0] = v02_2 * ((I - x2) * (I - W2)) + four; F[1] = v12_2 * ((mI - x2) * (mI - W2)) + four; F[2] = v03_2 * ((I - x3) * (I - W3)) + four; F[3] = v13_2 * ((mI - x3) * (mI - W3)) + four;
    F[4] = v23_2 * ((x2 - x3) * (W2 - W3)) + four;
    const P3 A = W2 - W3 - x2 + x3, iB = turn3(x3 * W2 - x2 * W3), d0 = half3(A - iB), d1 = half3(A + iB), N = d1 * a - d0 * b;
    F[5] = d1 * (a - c) - d0 * (b - d); F[6] = iB * (a * d - e) - N * (a + d - e - one);
}
struct P1 { C c[3]; };
static inline P1 operator+(const P1& p, const P1& q) { return {{p.c[0] + q.c[0], p.c[1] + q.c[1], p.c[2] + q.c[2]}}; }
static inline P1 operator-(const P1& p, const P1& q) { return {{p.c[0] - q.c[0], p.c[1] - q.c[1], p.c[2] - q.c[2]}}; }
static inline P1 operator-(const P1& p) { return {{-p.c[0], -p.c[1], -p.c[2]}}; }
static inline P1 operator*(const P1& p, const P1& q) { return {{p.c[0] * q.c[0], p.c[0] * q.c[1] + p.c[1] * q.c[0], p.c[0] * q.c[2] + p.c[2] * q.c[0]}}; }
static inline P1 times1(double s, const P1& p) { return {{times(s, p.c[0]), times(s, p.c[1]), times(s, p.c[2])}}; }
static inline P1 turn1(const P1& p) { return {{turn(p.c[0]), turn(p.c[1]), turn(p.c[2])}}; }
static void jacobian1(const P3 z[7], const P3& x2, const P3& x3, P1 J[7][7]) {
    P1 y[7], X2, X3; for (int i = 0; i < 7; i++) for (int k = 0; k < 3; k++) y[i].c[k] = z[i].c[k]; for (int k = 0; k < 3; k++) X2.c[k] = x2.c[k], X3.c[k] = x3.c[k];
    const P1 &W2 = y[0], &W3 = y[1], &v02 = y[2], &v12 = y[3], &v03 = y[4], &v13 = y[5], &v23 = y[6]; const P1 I = {{{0, 1}, {0, 0}, {0, 0}}}, mI = {{{0, -1}, {0, 0}, {0, 0}}}, O = {{{1, 0}, {0, 0}, {0, 0}}};
    const P1 Ix2 = I - X2, mIx2 = mI - X2, Ix3 = I - X3, mIx3 = mI - X3, x23 = X2 - X3, L02 = Ix2 * (I - W2), L12 = mIx2 * (mI - W2), L03 = Ix3 * (I - W3), L13 = mIx3 * (mI - W3), L23 = x23 * (W2 - W3);
    const P1 v02_2 = v02 * v02, v12_2 = v12 * v12, v03_2 = v03 * v03, v13_2 = v13 * v13, v23_2 = v23 * v23, a = v02_2 * v02, b = v12_2 * v12, c = v03_2 * v03, d = v13_2 * v13, e = v23_2 * v23;
    const P1 A = W2 - W3 - X2 + X3, iB = turn1(X3 * W2 - X2 * W3), d0 = times1(0.5, A - iB), d1 = times1(0.5, A + iB), N = d1 * a - d0 * b, S = a + d - e - O, adme = a * d - e;
    const P1 iX3 = turn1(X3), iX2 = turn1(X2), dd12 = times1(0.5, O + iX3), dd02 = times1(0.5, O - iX3), dd13 = times1(0.5, -O - iX2), dd03 = times1(0.5, -O + iX2), dd102 = iX3, dd103 = -iX2;
    const P1 dN2 = dd12 * a - dd02 * b, dN3 = dd13 * a - dd03 * b, t02 = times1(3, v02_2), t12 = times1(3, v12_2), t03 = times1(3, v03_2), t13 = times1(3, v13_2), t23 = times1(3, v23_2), j40 = v23_2 * x23;
    memset(J, 0, 49 * sizeof(P1));
    J[0][0] = -(v02_2 * Ix2); J[0][2] = times1(2, v02) * L02; J[1][0] = -(v12_2 * mIx2); J[1][3] = times1(2, v12) * L12; J[2][1] = -(v03_2 * Ix3); J[2][4] = times1(2, v03) * L03;
    J[3][1] = -(v13_2 * mIx3); J[3][5] = times1(2, v13) * L13; J[4][0] = j40; J[4][1] = -j40; J[4][6] = times1(2, v23) * L23;
    J[5][0] = dd12 * (a - c) - dd02 * (b - d); J[5][1] = dd13 * (a - c) - dd03 * (b - d); J[5][2] = d1 * t02; J[5][3] = -(d0 * t12); J[5][4] = -(d1 * t03); J[5][5] = d0 * t13;
    J[6][0] = dd102 * adme - dN2 * S; J[6][1] = dd103 * adme - dN3 * S; J[6][2] = (iB * d - d1 * S - N) * t02; J[6][3] = (d0 * S) * t12; J[6][5] = (iB * a - N) * t13; J[6][6] = (N - iB) * t23;
}

// ---------- the certificate: z = 7 polynomials of degree 3, Y = the nearly right inverse, constant and linear parts
struct Tile { C z[7][10], Y[7][7][3]; };
// fix(x, place) is called for every number as soon as it is computed (place = its place among the 455) and may put a last-place correction into it; what follows is computed from the corrected number
template <bool V, class T, class Fix> static void certificate(const C root[7], double x2c, double x3c, double h2, double h3, Tile& t, Fix fix) {
    C J[7][7], F0[7], Y0[7][7]; system<T>(root, x2c, x3c, F0, J); inverse<V>(J, Y0); for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) fix(Y0[i][j].a, 151 + 42 * i + 6 * j), fix(Y0[i][j].b, 152 + 42 * i + 6 * j);
    P3 x2 = only(x2c, 0), x3 = only(x3c, 0), z[7], F[7]; x2.c[1] = {h2, 0}; x3.c[2] = {h3, 0}; for (int i = 0; i < 7; i++) z[i] = only(root[i].a, root[i].b);
    static const int K0[4] = {0, 1, 3, 6}, K1[4] = {1, 3, 6, 10};
    for (int g = 1; g <= 3; g++) { residual3(z, x2, x3, F); for (int k = K0[g]; k < K1[g]; k++) { C f[7], w[7]; for (int i = 0; i < 7; i++) f[i] = F[i].c[k]; apply<V>(Y0, f, w); for (int i = 0; i < 7; i++) { z[i].c[k] = -w[i]; fix(z[i].c[k].a, 4 + 21 * i + 2 * k); fix(z[i].c[k].b, 5 + 21 * i + 2 * k); } } }
    P1 Jl[7][7]; jacobian1(z, x2, x3, Jl);
    for (int k = 1; k < 3; k++) { C D[7][7], M[7][7], U[7][7]; for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) D[i][j] = Jl[i][j].c[k]; product<V>(Y0, D, M); product<V>(M, Y0, U); for (int i = 0; i < 7; i++) for (int j = 0; j < 7; j++) { t.Y[i][j][k] = -U[i][j]; fix(t.Y[i][j][k].a, 151 + 42 * i + 6 * j + 2 * k); fix(t.Y[i][j][k].b, 152 + 42 * i + 6 * j + 2 * k); } }
    for (int i = 0; i < 7; i++) { for (int k = 0; k < 10; k++) t.z[i][k] = z[i].c[k]; for (int j = 0; j < 7; j++) t.Y[i][j][0] = Y0[i][j]; }
}

// form 0, 1: the Jacobian in double, library form V or H; 2, 3: the same with the Jacobian in extended precision
template <class Fix> static void certificate(int form, const C root[7], double x2c, double x3c, double h2, double h3, Tile& t, Fix fix) {
    switch (form) { case 0: certificate<true, double>(root, x2c, x3c, h2, h3, t, fix); break; case 1: certificate<false, double>(root, x2c, x3c, h2, h3, t, fix); break; case 2: certificate<true, Extended>(root, x2c, x3c, h2, h3, t, fix); break; default: certificate<false, Extended>(root, x2c, x3c, h2, h3, t, fix); }
}
static void certificate(int form, const C root[7], double x2c, double x3c, double h2, double h3, Tile& t) { certificate(form, root, x2c, x3c, h2, h3, t, [](double&, int) {}); }
