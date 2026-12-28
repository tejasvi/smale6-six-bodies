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
/* digits.c: every floating-point step that decides a last digit of a certificate, written out one by one (fma = product and sum with one rounding), so that all processors give the same digits.
   The files were first computed with numpy and OpenBLAS on two kinds of processors; the steps here are those that OpenBLAS takes: sky = 1 on processors with AVX-512 (forms a, b), sky = 0 without it (form c).
   gcc -O3 -ffp-contract=off -shared -fPIC, on x86-64 with -march=x86-64-v3 (without a fused step in the processor the C library's fma gives the same digits, slowly). */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* C = A B, A real (m x k), B complex (k x n), by rows; the sum over the inner index in the pieces cut[0] .. cut[nc - 1], inside of a piece one fused step after the other, then the pieces are added */
void product(int m, int k, int n, const double *restrict A, const double *restrict B, int nc, const int *cut, double *restrict C) {
  int w = 2 * n; double *restrict s = malloc(sizeof(double) * w);
  for (int i = 0; i < m; i++) { double *restrict c = C + (size_t)i * w;
    for (int p = 0; p + 1 < nc; p++) { for (int j = 0; j < w; j++) s[j] = 0;
      for (int t = cut[p]; t < cut[p + 1]; t++) { double a = A[(size_t)i * k + t]; const double *restrict b = B + (size_t)t * w; for (int j = 0; j < w; j++) s[j] = fma(a, b[j], s[j]); }
      if (p) for (int j = 0; j < w; j++) c[j] = c[j] + s[j]; else memcpy(c, s, sizeof(double) * w); } }
  free(s); }
/* y = A x, A real (m x k), k even, x complex: the even and the odd places in two chains of their own */
void apply(int m, int k, const double *restrict A, const double *restrict x, double *restrict y) {
  for (int i = 0; i < m; i++) { const double *a = A + (size_t)i * k; double r0 = 0, i0 = 0, r1 = 0, i1 = 0; for (int t = 0; t < k; t += 2) { r0 = fma(a[t], x[2 * t], r0); i0 = fma(a[t], x[2 * t + 1], i0); r1 = fma(a[t + 1], x[2 * t + 2], r1); i1 = fma(a[t + 1], x[2 * t + 3], i1); } y[2 * i] = r0 + r1; y[2 * i + 1] = i0 + i1; } }
/* z = a b and |a| for n complex numbers, 1 / a times a real number */
void times(int n, const double *restrict a, const double *restrict b, double *restrict z) { for (int i = 0; i < n; i++) { z[2 * i] = fma(a[2 * i], b[2 * i], -(a[2 * i + 1] * b[2 * i + 1])); z[2 * i + 1] = fma(a[2 * i], b[2 * i + 1], a[2 * i + 1] * b[2 * i]); } }
void size(int n, const double *restrict a, double *restrict z) { for (int i = 0; i < n; i++) { double x = fabs(a[2 * i]), y = fabs(a[2 * i + 1]), u = x > y ? x : y, v = x > y ? y : x, q = u > 0 ? v / u : 0; z[i] = u * sqrt(fma(q, q, 1.0)); } }
void over(int n, double s, const double *restrict a, double *restrict z) { for (int i = 0; i < n; i++) { double x = a[2 * i], y = a[2 * i + 1]; if (fabs(x) >= fabs(y)) { double q = y / x, d = 1.0 / (x + y * q); z[2 * i] = (s + 0.0 * q) * d; z[2 * i + 1] = (0.0 - s * q) * d; } else { double q = x / y, d = 1.0 / (y + x * q); z[2 * i] = (s * q + 0.0) * d; z[2 * i + 1] = (0.0 * q - s) * d; } } }

/* values and gradients of a straight-line program over complex numbers at B points */
enum { W = 8, VAR = 0, CST = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5, KMUL = 6 };
typedef struct { double r[W], i[W]; } __attribute__((aligned(32))) Z;
static inline void cmul(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { double x = fma(a->r[q], b->r[q], -(a->i[q] * b->i[q])), y = fma(a->r[q], b->i[q], a->i[q] * b->r[q]); o->r[q] = x; o->i[q] = y; } }
static inline void cadd(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { o->r[q] = a->r[q] + b->r[q]; o->i[q] = a->i[q] + b->i[q]; } }
static inline void csub(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { o->r[q] = a->r[q] - b->r[q]; o->i[q] = a->i[q] - b->i[q]; } }
static inline void cneg(Z *o, const Z *a) { for (int q = 0; q < W; q++) { o->r[q] = -a->r[q]; o->i[q] = -a->i[q]; } }

int fj(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int N, int B, const double *X, const double *P, const int *outB, double *F, double *J) {
  uint32_t *dep = malloc(sizeof(uint32_t) * np); size_t *at = malloc(sizeof(size_t) * np); size_t n = 0;
  for (int i = 0; i < np; i++) { uint32_t d = 0; switch (op[i]) { case VAR: d = a[i] < N ? 1u << a[i] : 0; break; case CST: break; case ADD: case SUB: case MUL: d = dep[a[i]] | dep[b[i]]; break; case NEG: case KMUL: d = dep[a[i]]; break; default: free(dep); free(at); return 1; } dep[i] = d; at[i] = n; n += __builtin_popcount(d); }
  Z *v = aligned_alloc(64, sizeof(Z) * np), *g = aligned_alloc(64, sizeof(Z) * (n + 1)); if (!v || !g) return 2;
  #define G(i, k) (g + at[i] + __builtin_popcount(dep[i] & ((1u << (k)) - 1)))
  for (int s = 0; s < B; s += W) { int m = B - s < W ? B - s : W;
    for (int i = 0; i < np; i++) { Z *o = v + i; const Z *x = v + a[i], *y = v + b[i]; uint32_t d = dep[i];
      switch (op[i]) {
        case VAR: { const double *S = a[i] < N ? X + 2 * (size_t)a[i] * B : P + 2 * (size_t)(a[i] - N) * B; for (int q = 0; q < W; q++) { int t = s + (q < m ? q : 0); o->r[q] = S[2 * t]; o->i[q] = S[2 * t + 1]; } if (d) { Z *z = g + at[i]; for (int q = 0; q < W; q++) { z->r[q] = 1; z->i[q] = 0; } } break; }
        case CST: for (int q = 0; q < W; q++) { o->r[q] = kr[i]; o->i[q] = ki[i]; } break;
        case ADD: cadd(o, x, y); break; case SUB: csub(o, x, y); break; case MUL: cmul(o, x, y); break; case NEG: cneg(o, x); break;
        case KMUL: { Z c; for (int q = 0; q < W; q++) { c.r[q] = kr[i]; c.i[q] = ki[i]; } cmul(o, &c, x); break; } }
      if (op[i] >= ADD) for (uint32_t e = d; e; e &= e - 1) { int k = __builtin_ctz(e); Z *z = G(i, k); int da = dep[a[i]] >> k & 1, db = op[i] <= MUL ? dep[b[i]] >> k & 1 : 0;
        switch (op[i]) {
          case ADD: if (da && db) cadd(z, G(a[i], k), G(b[i], k)); else *z = da ? *G(a[i], k) : *G(b[i], k); break;
          case SUB: if (da && db) csub(z, G(a[i], k), G(b[i], k)); else if (da) *z = *G(a[i], k); else cneg(z, G(b[i], k)); break;
          case MUL: { Z p, q; if (da) cmul(&p, G(a[i], k), y); if (db) cmul(&q, x, G(b[i], k)); if (da && db) cadd(z, &p, &q); else *z = da ? p : q; break; }
          case NEG: cneg(z, G(a[i], k)); break;
          case KMUL: { Z c; for (int q = 0; q < W; q++) { c.r[q] = kr[i]; c.i[q] = ki[i]; } cmul(z, &c, G(a[i], k)); break; } } } }
    for (int r = 0; r < N; r++) { int o = outB[r]; for (int q = 0; q < m; q++) { double *f = F + 2 * ((size_t)(s + q) * N + r); f[0] = v[o].r[q]; f[1] = v[o].i[q]; }
      for (int k = 0; k < N; k++) { int h = dep[o] >> k & 1; const Z *z = h ? G(o, k) : 0; for (int q = 0; q < m; q++) { double *f = J + 2 * (((size_t)(s + q) * N + r) * N + k); f[0] = h ? z->r[q] : 0; f[1] = h ? z->i[q] : 0; } } } }
  free(dep); free(at); free(v); free(g); return 0; }

/* small linear systems */
typedef struct { double r, i; } C;
#define MAXN 16
static inline C mul(C a, C b, int sky) { C z; if (sky) { z.r = fma(a.r, b.r, -(a.i * b.i)); z.i = fma(a.r, b.i, a.i * b.r); } else { z.r = a.r * b.r - a.i * b.i; z.i = a.r * b.i + a.i * b.r; } return z; }
static inline C rec(C a, int sky) { C z; double q, d; if (fabs(a.r) >= fabs(a.i)) { q = a.i / a.r; d = 1.0 / (a.r * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = d; z.i = -q * d; } else { q = a.r / a.i; d = 1.0 / (a.i * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = q * d; z.i = -d; } return z; }
static inline C dot(int k, const C *a, int sa, const C *b, int form) { C z; if (form == 0) { double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
    for (int t = 1; t < k; t++) { C x = a[t * sa], y = b[t]; p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); s = fma(x.r, y.i, s); } z.r = p - q; z.i = r + s; return z; }
  double c = 0, d = 0; if (form == 1) { for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.i, y.i, -fma(x.r, y.r, -c)); d = fma(x.r, y.i, fma(x.i, y.r, d)); } z.r = -c; z.i = d; return z; }
  for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.r, y.r, -fma(x.i, y.i, -c)); d = fma(x.i, y.r, fma(x.r, y.i, d)); } z.r = c; z.i = d; return z; }
/* LU with row exchanges, column by column; A by columns (A[c * n + r]) */
static int zlu(int n, C *A, int *piv, int sky) {
  for (int j = 0; j < n; j++) { C *b = A + j * n;
    for (int i = 0; i < j; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 0; i < j; i++) { C x = { -b[i].r, -b[i].i }; for (int t = i + 1; t < j; t++) { C u = mul(x, A[i * n + t], sky); b[t].r += u.r; b[t].i += u.i; } }
    if (j) { int m = n - j; for (int t = j; t < n; t++) { double yr = 0, yi = 0; if (t < n - m % 4) { for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; C u = dot(g, A + s * n + t, n, b + s, 0); yr += u.r; yi += u.i; s += g; } }
        else for (int c = 0; c < j; c++) { C u = mul(A[c * n + t], b[c], sky); yr += u.r; yi += u.i; }
        b[t].r -= yr; b[t].i -= yi; } }
    int p = j; double g = -1; for (int t = j; t < n; t++) { double v = fabs(b[t].r) + fabs(b[t].i); if (v > g) { g = v; p = t; } }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) { C t = A[c * n + j]; A[c * n + j] = A[c * n + p]; A[c * n + p] = t; }
    C q = rec(b[j], 0); for (int t = j + 1; t < n; t++) b[t] = mul(q, b[t], 0); }
  return 0; }
void zinv(int B, int n, const C *M, C *X, int sky) {
  for (int e = 0; e < B; e++, M += n * n, X += n * n) { C A[MAXN * MAXN], Y[MAXN * MAXN], diag[MAXN]; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zlu(n, A, piv, sky); for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) { Y[j * n + i].r = i == j; Y[j * n + i].i = 0; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { C t = Y[j * n + i]; Y[j * n + i] = Y[j * n + piv[i]]; Y[j * n + piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int j = 0; j < n; j++) { C *c = Y + j * n, one = { 1, 0 };
      for (int k = 0; k < nb; k++) { int f = (hi[k] - lo[k] == 4 || !sky) ? 0 : 2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
        for (int s = lo[k]; s < hi[k]; s++) { C v = mul(one, c[s], sky); c[s] = v; for (int t = s + 1; t < hi[k]; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
      for (int k = nb - 1; k >= 0; k--) { int f = (hi[k] - lo[k] == 4 || !sky) ? 0 : 2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
        for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = mul(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) X[i * n + j] = Y[j * n + i]; } }

/* one right side, in blocks of rows as the columns of the inverse */
void zsolve(int B, int n, const C *M, const C *b, C *x, int sky) { int f4 = 0, f2 = sky ? 2 : 0;
  for (int e = 0; e < B; e++, M += n * n, b += n, x += n) { C A[MAXN * MAXN], diag[MAXN], *c = x; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zlu(n, A, piv, sky); memcpy(x, b, sizeof(C) * n); for (int i = 0; i < n; i++) { C t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int k = 0; k < nb; k++) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = lo[k]; s < hi[k]; s++) { C v = c[s]; for (int t = s + 1; t < hi[k]; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
    for (int k = nb - 1; k >= 0; k--) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = mul(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } } }

/* ---- real systems ---- */
static double sdot(int n, const double *x, int sx, const double *y, int sky) { double t1 = 0, t2 = 0; int i = 0, n1 = n & -4;
  for (; i < n1; i += 4) { const double *a = x + i * sx, *b = y + i; if (sky) { t1 += fma(a[0], b[0], a[2 * sx] * b[2]); t2 += fma(a[sx], b[1], a[3 * sx] * b[3]); } else { t1 += a[0] * b[0] + a[2 * sx] * b[2]; t2 += a[sx] * b[1] + a[3 * sx] * b[3]; } }
  for (; i < n; i++) t1 = sky ? fma(x[i * sx], y[i], t1) : t1 + x[i * sx] * y[i];
  return t1 + t2; }
/* y = y - A x, A by columns with step ld */
static void gemv(int m, int n, const double *A, int ld, const double *x, double *y, int sky) { int mf = m - m % 4;
  for (int t = 0; t < m; t++) { const double *a = A + t; double v = y[t]; if (t < mf) { int i = 0;
      for (; n - i >= 4; i += 4) { double p = a[i * ld] * x[i], q = a[(i + 1) * ld] * x[i + 1]; if (sky) { q = fma(a[i * ld], x[i], q); q = fma(a[(i + 2) * ld], x[i + 2], q); q = fma(a[(i + 3) * ld], x[i + 3], q); v -= q; } else { p = fma(a[(i + 2) * ld], x[i + 2], p); q = fma(a[(i + 3) * ld], x[i + 3], q); v -= p + q; } }
      if (n - i >= 2) { double q = a[(i + 1) * ld] * x[i + 1]; v -= sky ? fma(a[i * ld], x[i], q) : a[i * ld] * x[i] + q; i += 2; }
      if (n - i) v -= a[i * ld] * x[i]; }
    else { double s = 0; for (int i = 0; i < n; i++) s = sky ? fma(a[i * ld], x[i], s) : s + a[i * ld] * x[i]; v -= s; }
    y[t] = v; } }
static void dlu(int m, int n, double *A, int ld, int *piv, int sky) {
  for (int j = 0; j < n; j++) { double *b = A + j * ld; for (int i = 0; i < j; i++) { double t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 1; i < j; i++) b[i] -= sdot(i, A + i, ld, b, sky);
    if (j) gemv(m - j, j, A + j, ld, b, b + j, sky);
    int p = j; double g = -1; for (int t = j; t < m; t++) if (fabs(b[t]) > g) { g = fabs(b[t]); p = t; }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) { double t = A[c * ld + j]; A[c * ld + j] = A[c * ld + p]; A[c * ld + p] = t; }
    double q = 1.0 / b[j]; for (int t = j + 1; t < m; t++) b[t] *= q; } }
static void lower(int m, const double *L, int ld, double *c, int fused) { for (int i = 0; i < m; i++) for (int k = i + 1; k < m; k++) c[k] = fused ? fma(-c[i], L[i * ld + k], c[k]) : c[k] - c[i] * L[i * ld + k]; }
/* the same with fused steps, in blocks of 16, 8, 4, 2, 1 rows: what is solved goes into the next block as one chain */
static void blocks(int m, const double *L, int ld, double *c) { for (int lo = 0, w = 16; lo < m; ) { if (m - lo < w) { w /= 2; continue; }
    if (lo) for (int t = lo; t < lo + w; t++) { double s = L[t] * c[0]; for (int k = 1; k < lo; k++) s = fma(L[k * ld + t], c[k], s); c[t] -= s; }
    lower(w, L + lo * ld + lo, ld, c + lo, 1); lo += w; } }
/* LU with row exchanges of the whole matrix: in two halves when sky and n > 8 */
static void dluall(int n, double *A, int *piv, int sky) {
  if (!sky || n <= 8) { dlu(n, n, A, n, piv, sky); return; }
  int h = n / 2; h += h & 1; dlu(n, h, A, n, piv, sky);
  for (int c = h; c < n; c++) { double *b = A + c * n; for (int i = 0; i < h; i++) { double t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; } blocks(h, A, n, b);
    for (int t = h; t < n; t++) { double s = A[t] * b[0]; for (int k = 1; k < h; k++) s = fma(A[k * n + t], b[k], s); b[t] -= s; } }
  dlu(n - h, n - h, A + h * n + h, n, piv + h, sky); for (int i = h; i < n; i++) { piv[i] += h; if (piv[i] != i) for (int c = 0; c < h; c++) { double t = A[c * n + i]; A[c * n + i] = A[c * n + piv[i]]; A[c * n + piv[i]] = t; } } }
/* one right side of a real system: exchanges, then both triangles column by column, with a division by the diagonal */
void dsolve(int B, int n, const double *M, const double *b, double *x, int sky) {
  for (int e = 0; e < B; e++, M += n * n, b += n, x += n) { double A[MAXN * MAXN]; int piv[MAXN]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    dluall(n, A, piv, sky); memcpy(x, b, sizeof(double) * n); for (int i = 0; i < n; i++) { double t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
    lower(n, A, n, x, sky); for (int i = n - 1; i >= 0; i--) { x[i] /= A[i * n + i]; for (int k = 0; k < i; k++) x[k] = sky ? fma(-x[i], A[i * n + k], x[k]) : x[k] - x[i] * A[i * n + k]; } } }
