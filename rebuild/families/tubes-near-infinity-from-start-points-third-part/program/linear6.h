/* NOTICES.  This file was written for these texts, but its operations stand in the order of a free library, so that the last digits are the same:
   OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for elimination and linear systems.
   Changed: plain C++ for six rows in place of assembler and of blocks for the cache.  Its notices:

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
   USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
// linear6.h: complex linear systems with 6 rows, one right side or the inverse, every step written out
#pragma once
#include <cstring>
/* small linear systems */
enum { MAXN = 6 };
static inline C cmulf(C a, C b, int sky) { C z; if (sky) { z.r = __builtin_fma(a.r, b.r, -(a.i * b.i)); z.i = __builtin_fma(a.r, b.i, a.i * b.r); } else { z.r = a.r * b.r - a.i * b.i; z.i = a.r * b.i + a.i * b.r; } return z; }
static inline C rec(C a, int sky) { C z; double q, d; if (std::fabs(a.r) >= std::fabs(a.i)) { q = a.i / a.r; d = 1.0 / (a.r * (sky ? __builtin_fma(q, q, 1.0) : 1.0 + q * q)); z.r = d; z.i = -q * d; } else { q = a.r / a.i; d = 1.0 / (a.i * (sky ? __builtin_fma(q, q, 1.0) : 1.0 + q * q)); z.r = q * d; z.i = -d; } return z; }
static inline C dot(int k, const C *a, int sa, const C *b, int form) { C z; if (form == 0) { double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
    for (int t = 1; t < k; t++) { C x = a[t * sa], y = b[t]; p = __builtin_fma(x.r, y.r, p); q = __builtin_fma(x.i, y.i, q); r = __builtin_fma(x.i, y.r, r); s = __builtin_fma(x.r, y.i, s); } z.r = p - q; z.i = r + s; return z; }
  double c = 0, d = 0; if (form == 1) { for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = __builtin_fma(x.i, y.i, -__builtin_fma(x.r, y.r, -c)); d = __builtin_fma(x.r, y.i, __builtin_fma(x.i, y.r, d)); } z.r = -c; z.i = d; return z; }
  for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = __builtin_fma(x.r, y.r, -__builtin_fma(x.i, y.i, -c)); d = __builtin_fma(x.i, y.r, __builtin_fma(x.r, y.i, d)); } z.r = c; z.i = d; return z; }
/* LU with row exchanges, column by column, of m rows and n <= m columns; A by columns with step ld (A[c * ld + r]) */
static void zpanel(int m, int n, C *A, int ld, int *piv, int sky) {
  for (int j = 0; j < n; j++) { C *b = A + j * ld;
    for (int i = 0; i < j; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 0; i < j; i++) { C x = { -b[i].r, -b[i].i }; for (int t = i + 1; t < j; t++) { C u = cmulf(x, A[i * ld + t], sky); b[t].r += u.r; b[t].i += u.i; } }
    if (j) { int q = m - j; for (int t = j; t < m; t++) { double yr = 0, yi = 0; if (t < m - q % 4) { for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; C u = dot(g, A + s * ld + t, ld, b + s, 0); yr += u.r; yi += u.i; s += g; } }
        else for (int c = 0; c < j; c++) { C u = cmulf(A[c * ld + t], b[c], sky); yr += u.r; yi += u.i; }
        b[t].r -= yr; b[t].i -= yi; } }
    int p = j; double g = -1; for (int t = j; t < m; t++) { double v = std::fabs(b[t].r) + std::fabs(b[t].i); if (v > g) { g = v; p = t; } }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) { C t = A[c * ld + j]; A[c * ld + j] = A[c * ld + p]; A[c * ld + p] = t; }
    C q = rec(b[j], 0); for (int t = j + 1; t < m; t++) b[t] = cmulf(q, b[t], 0); } }
/* L y = c with ones on the diagonal, in blocks of 4, 2, 1 rows */
static void zlow(int h, const C *L, int ld, C *c, int sky) { C one = { 1, 0 };
  for (int lo = 0; lo < h;) { int g = h - lo >= 4 ? 4 : h - lo >= 2 ? 2 : 1, f = (g == 4 || !sky) ? 0 : 2; if (lo) for (int t = lo; t < lo + g; t++) { C u = dot(lo, L + t, ld, c, f); c[t].r -= u.r; c[t].i -= u.i; }
    for (int s = lo; s < lo + g; s++) { C v = cmulf(one, c[s], sky); c[s] = v; for (int t = s + 1; t < lo + g; t++) { C u = cmulf(v, L[s * ld + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } lo += g; } }
/* LU with row exchanges of the whole matrix: from 10 rows on in two blocks */
static void zlu(int n, C *A, int *piv, int sky) {
  if (n <= 9) { zpanel(n, n, A, n, piv, sky); return; }
  int h = (n / 2 + 1) / 2 * 2; zpanel(n, h, A, n, piv, sky);
  for (int c = h; c < n; c++) { C *b = A + c * n; for (int i = 0; i < h; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; } zlow(h, A, n, b, sky);
    for (int t = h; t < n;) { int g = n - t >= 4 ? 4 : n - t >= 2 ? 2 : 1, single = c == n - 1 && (n - h) % 2, f = sky ? (g == 4 ? 0 : 2) : (g == 4 && !single ? 1 : 0);
      for (int s = t; s < t + g; s++) { C u = dot(h, A + s, n, b, f); b[s].r -= u.r; b[s].i -= u.i; } t += g; } }
  zpanel(n - h, n - h, A + h * n + h, n, piv + h, sky); for (int i = h; i < n; i++) { piv[i] += h; if (piv[i] != i) for (int c = 0; c < h; c++) { C t = A[c * n + i]; A[c * n + i] = A[c * n + piv[i]]; A[c * n + piv[i]] = t; } } }
static void zinv(int B, int n, const C *M, C *X, int sky) {
  for (int e = 0; e < B; e++, M += n * n, X += n * n) { C A[MAXN * MAXN], Y[MAXN * MAXN], diag[MAXN]; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zlu(n, A, piv, sky); for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) { Y[j * n + i].r = i == j; Y[j * n + i].i = 0; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { C t = Y[j * n + i]; Y[j * n + i] = Y[j * n + piv[i]]; Y[j * n + piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int j = 0; j < n; j++) { C *c = Y + j * n, one = { 1, 0 };
      for (int k = 0; k < nb; k++) { int f = (hi[k] - lo[k] == 4 || !sky) ? 0 : 2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
        for (int s = lo[k]; s < hi[k]; s++) { C v = cmulf(one, c[s], sky); c[s] = v; for (int t = s + 1; t < hi[k]; t++) { C u = cmulf(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
      for (int k = nb - 1; k >= 0; k--) { int f = (hi[k] - lo[k] == 4 || !sky) ? 0 : 2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
        for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = cmulf(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = cmulf(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) X[i * n + j] = Y[j * n + i]; } }

/* one right side, in blocks of rows as the columns of the inverse */
static void zsolve(int B, int n, const C *M, const C *b, C *x, int sky) { int f4 = 0, f2 = sky ? 2 : 0;
  for (int e = 0; e < B; e++, M += n * n, b += n, x += n) { C A[MAXN * MAXN], diag[MAXN], *c = x; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zlu(n, A, piv, sky); memcpy(x, b, sizeof(C) * n); for (int i = 0; i < n; i++) { C t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int k = 0; k < nb; k++) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = lo[k]; s < hi[k]; s++) { C v = c[s]; for (int t = s + 1; t < hi[k]; t++) { C u = cmulf(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
    for (int k = nb - 1; k >= 0; k--) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = cmulf(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = cmulf(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } } }


static int SKY = 1;        // 1 = the steps on processors with AVX-512, 0 = without
static inline void solve6(const C *J, const C *F, C *d) { if (SKY) zsolve(1, 6, J, F, d, 1); else zsolve(1, 6, J, F, d, 0); }
static inline void inverse6(const C *J, C *X) { if (SKY) zinv(1, 6, J, X, 1); else zinv(1, 6, J, X, 0); }
