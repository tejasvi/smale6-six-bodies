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
/* linear.c: small complex linear systems, inverses and products, written out in single operations with double precision (fma = product and sum with one rounding).
   They give the digits of numpy 2.5.3 with its own OpenBLAS on any processor: sky = 1 as on processors with AVX-512, sky = 0 as on processors with AVX2 but without AVX-512.
     zsolve(B, n, M, b, x, sky)   B systems M x = b with one right side      zinv(B, n, M, X, sky)   B inverses      small_product(n, k, m, A, B, out, form)   form 0 = sky, 1 = not sky
   follow(..)   a solution followed over the box by Newton steps
   Matrices by rows, a complex number as real part, imaginary part.   cc -O3 -march=x86-64-v3 -ffp-contract=off -fPIC -shared -lm */
#include <math.h>
#include <string.h>

/* small linear systems */
typedef struct { double r, i; } C;
#define MAXN 24
static inline C mul(C a, C b, int sky) { C z; if (sky) { z.r = fma(a.r, b.r, -(a.i * b.i)); z.i = fma(a.r, b.i, a.i * b.r); } else { z.r = a.r * b.r - a.i * b.i; z.i = a.r * b.i + a.i * b.r; } return z; }
static inline C rec(C a, int sky) { C z; double q, d; if (fabs(a.r) >= fabs(a.i)) { q = a.i / a.r; d = 1.0 / (a.r * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = d; z.i = -q * d; } else { q = a.r / a.i; d = 1.0 / (a.i * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = q * d; z.i = -d; } return z; }
static inline C dot(int k, const C *a, int sa, const C *b, int form) { C z; if (form == 0) { double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
    for (int t = 1; t < k; t++) { C x = a[t * sa], y = b[t]; p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); s = fma(x.r, y.i, s); } z.r = p - q; z.i = r + s; return z; }
  double c = 0, d = 0; if (form == 1) { for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.i, y.i, -fma(x.r, y.r, -c)); d = fma(x.r, y.i, fma(x.i, y.r, d)); } z.r = -c; z.i = d; return z; }
  for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.r, y.r, -fma(x.i, y.i, -c)); d = fma(x.i, y.r, fma(x.r, y.i, d)); } z.r = c; z.i = d; return z; }
/* LU with row exchanges of a panel of m rows and nc columns, column by column; A by columns with step ld */
static void panel(int m, int nc, C *A, int ld, int *piv, int sky) {
  for (int j = 0; j < nc; j++) { C *b = A + j * ld; int top = j < m ? j : m;
    for (int i = 0; i < top; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 0; i < top; i++) { C x = { -b[i].r, -b[i].i }; for (int t = i + 1; t < top; t++) { C u = mul(x, A[i * ld + t], sky); b[t].r += u.r; b[t].i += u.i; } }
    if (j) { int k = m - j; for (int t = j; t < m; t++) { double yr = 0, yi = 0;
        if (t < m - k % 4) for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; C u = dot(g, A + s * ld + t, ld, b + s, 0); yr += u.r; yi += u.i; s += g; }
        else for (int c = 0; c < j; c++) { C u = mul(A[c * ld + t], b[c], sky); yr += u.r; yi += u.i; }
        b[t].r -= yr; b[t].i -= yi; } }
    int q = j; double g = -1; for (int t = j; t < m; t++) { double v = fabs(b[t].r) + fabs(b[t].i); if (v > g) { g = v; q = t; } }
    piv[j] = q; if (q != j) for (int c = 0; c <= j; c++) { C t = A[c * ld + j]; A[c * ld + j] = A[c * ld + q]; A[c * ld + q] = t; }
    C r = rec(b[j], 0); for (int t = j + 1; t < m; t++) b[t] = mul(r, b[t], 0); } }
/* m rows and n columns: in blocks of b columns where half of the matrix has more than four; every block is factored in the same way */
static void blocks(int m, int n, C *A, int ld, int *piv, int sky) {
  int mn = m < n ? m : n, b = (mn / 2 + 1) / 2 * 2; C one = { 1, 0 };
  if (b <= 4) { panel(m, n, A, ld, piv, sky); return; }
  for (int j = 0; j < mn; j += b) { int h = mn - j < b ? mn - j : b, s0 = j + h, R = m - s0, W = n - s0; C *D = A + j * ld + j; blocks(m - j, h, D, ld, piv + j, sky);
    for (int c = 0; c < W; c++) { C *x = D + (h + c) * ld; for (int i = 0; i < h; i++) { C t = x[i]; x[i] = x[piv[j + i]]; x[piv[j + i]] = t; }
      for (int lo = 0; lo < h;) { int g = h - lo >= 4 ? 4 : h - lo >= 2 ? 2 : 1, hi = lo + g, f = g == 4 || !sky ? 0 : 2;
        if (lo) for (int t = lo; t < hi; t++) { C u = dot(lo, D + t, ld, x, f); x[t].r -= u.r; x[t].i -= u.i; }
        for (int s = lo; s < hi; s++) { C v = mul(one, x[s], sky); x[s] = v; for (int t = s + 1; t < hi; t++) { C u = mul(v, D[s * ld + t], sky); x[t].r -= u.r; x[t].i -= u.i; } }
        lo = hi; }
      for (int t = 0; t < R; t++) { int four = t < R - R % 4; C u = dot(h, D + h + t, ld, x, sky ? (four ? 0 : 2) : (four && !(W % 2 && c == W - 1) ? 1 : 0)); x[h + t].r -= u.r; x[h + t].i -= u.i; } } }
  for (int j = 0; j < mn; j += b) for (int i = j; i < j + b && i < mn; i++) { piv[i] += j; if (piv[i] != i) for (int c = 0; c < j; c++) { C t = A[c * ld + i]; A[c * ld + i] = A[c * ld + piv[i]]; A[c * ld + piv[i]] = t; } } }
static void zlu(int n, C *A, int *piv, int sky) { blocks(n, n, A, n, piv, sky); }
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

/* one complex product as the library's C code forms it (f: with fused steps) */
static inline C mulf(C a, C b, int f)
{
    C z;
    if (f) { z.r = fma(a.r, b.r, -(a.i * b.i)); z.i = fma(a.r, b.i, a.i * b.r); }
    else { const double p = a.r * b.r, q = a.i * b.i, s = a.r * b.i, t = a.i * b.r; z.r = p - q; z.i = s + t; }
    return z;
}

/* sum of a[t] b[t], t = 0 .. k - 1.  kind 0: four separate sums; 1: alternating fused steps, real part of b first; 2: imaginary part first */
static C chain(int k, const C *a, int sa, const C *b, int sb, int kind)
{
    C z;
    if (kind == 0) {
        double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
        for (int t = 1; t < k; t++) {
            const C x = a[t * sa], y = b[t * sb];
            p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); s = fma(x.r, y.i, s);
        }
        z.r = p - q; z.i = r + s;
        return z;
    }
    double c = 0.0, d = 0.0;
    for (int t = 0; t < k; t++) {
        const C x = a[t * sa], y = b[t * sb];
        if (kind == 1) { c = fma(x.i, y.i, -fma(x.r, y.r, -c)); d = fma(x.r, y.i, fma(x.i, y.r, d)); }
        else { c = fma(x.r, y.r, -fma(x.i, y.i, -c)); d = fma(x.i, y.r, fma(x.r, y.i, d)); }
    }
    z.r = kind == 1 ? -c : c; z.i = d;
    return z;
}

/* row of a matrix times a column */
static C row_column(int k, const C *a, const C *x, int f)
{
    const int m = k & -4;
    double p[2][2] = {{0, 0}, {0, 0}}, q[2][2] = {{0, 0}, {0, 0}};
    for (int t = 0; t < m; t++) {
        const int l = t & 1;
        p[l][0] = fma(a[t].r, x[t].r, p[l][0]); p[l][1] = fma(a[t].i, x[t].r, p[l][1]);
        q[l][0] = fma(a[t].i, x[t].i, q[l][0]); q[l][1] = fma(a[t].r, x[t].i, q[l][1]);
    }
    C z = {(p[0][0] - q[0][0]) + (p[1][0] - q[1][0]), (p[0][1] + q[0][1]) + (p[1][1] + q[1][1])};
    if (m < k) {
        C u = mulf(a[m], x[m], f);
        for (int t = m + 1; t < k; t++) { const C w = mulf(a[t], x[t], f); u.r += w.r; u.i += w.i; }
        if (m) { z.r += u.r; z.i += u.i; } else z = u;
    }
    return z;
}

/* a row x times column j of a matrix with m columns */
static C row_matrix(int k, int m, const C *x, const C *b, int j, int f)
{
    C z = {0, 0};
    if (j < (m & -4)) {
        for (int s = 0; s < k; ) {
            const int g = k - s >= 4 ? 4 : k - s >= 2 ? 2 : 1;
            const C u = chain(g, b + s * m + j, m, x + s, 1, 0);
            z.r += u.r; z.i += u.i; s += g;
        }
    } else
        for (int s = 0; s < k; s++) { const C u = mulf(b[s * m + j], x[s], f); z.r += u.r; z.i += u.i; }
    return z;
}

/* x @ y for two vectors: blocks of 8 entries in four registers of two entries, then the rest one after the other */
static C vectors(int k, const C *x, const C *y, int f)
{
    const int m = k & -8;
    double v[8][4] = {{0}}, s[4];
    for (int t = 0; t < m; t++) {
        double *r = v[t & 7];
        r[0] = fma(x[t].r, y[t].r, r[0]); r[1] = fma(x[t].i, y[t].i, r[1]); r[2] = fma(x[t].r, y[t].i, r[2]); r[3] = fma(x[t].i, y[t].r, r[3]);
    }
    for (int q = 0; q < 4; q++)
        s[q] = ((v[0][q] + v[2][q]) + (v[4][q] + v[6][q])) + ((v[1][q] + v[3][q]) + (v[5][q] + v[7][q]));
    for (int t = m; t < k; t++) {
        if (f) { s[0] = fma(x[t].r, y[t].r, s[0]); s[1] = fma(x[t].i, y[t].i, s[1]); s[2] = fma(x[t].r, y[t].i, s[2]); s[3] = fma(x[t].i, y[t].r, s[3]); }
        else { const double a = x[t].r * y[t].r, b = x[t].i * y[t].i, c = x[t].r * y[t].i, d = x[t].i * y[t].r; s[0] += a; s[1] += b; s[2] += c; s[3] += d; }
    }
    const C z = {s[0] - s[1], s[2] + s[3]};
    return z;
}

int small_product(int n, int k, int m, const double *A, const double *B, double *out, int form)
{
    const C *a = (const C *)A, *b = (const C *)B;
    C *o = (C *)out;
    const int f = form == 0;
    if (n < 1 || k < 1 || m < 1) return 1;
    if (n == 1 && m == 1) { o[0] = vectors(k, a, b, f); return 0; }
    if (k == 1) {                                     /* numpy's own loop */
        for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) { const C z = mulf(a[i], b[j], 0); o[i * m + j].r = 0.0 + z.r; o[i * m + j].i = 0.0 + z.i; }
        return 0;
    }
    if (n == 1) { for (int j = 0; j < m; j++) o[j] = row_matrix(k, m, a, b, j, f); return 0; }
    if (m == 1) { for (int i = 0; i < n; i++) o[i] = row_column(k, a + i * k, b, f); return 0; }
    for (int i = 0; i < n; ) {                        /* rows of A in groups of 6, then 2, then 1 */
        const int g = n - i >= 6 ? 6 : n - i >= 2 ? 2 : 1;
        for (int j = 0; j < m; j++) {
            const int four = j < (m & -4), kind = f ? (four ? 0 : 2) : (four && g >= 4 ? 1 : 0);
            for (int h = i; h < i + g; h++) o[h * m + j] = chain(k, b + j, m, a + h * k, 1, kind);
        }
        i += g;
    }
    return 0;
}

/* ---- a solution followed from the centre of the box to 1,728 points: Newton steps for a straight-line program, eight points side by side ---- */
#include <stdlib.h>
#define mad fma
enum { MOST = 20, K = 3, L = 12, POINTS = L * L * L, W = 8, Z = 0, P = 1, CST = 2, ADD = 3, SUB = 4, NEG = 5, MUL = 6, SMUL = 7 };
static inline void solve_one(int n, const C *A, C *b, int form) { C x[MAXN]; zsolve(1, n, A, b, x, 1 - form); memcpy(b, x, sizeof(C) * n); }
/* the absolute value as numpy forms it for arrays (not hypot, which differs in the last place for one number in three); it only decides when Newton's method stops */
static double size(C z)
{
    const double x = fabs(z.r), y = fabs(z.i), a = x > y ? x : y, q = a > 0 ? (x > y ? y : x) / a : 0;
    return sqrt(mad(q, q, 1.)) * a;
}

/* ------------------------------------------------------------------ programs
   values at W points side by side.  A product is rounded once in its last step (fused) as soon as a factor stands for a row of points, and in every step (plain) between two single
   numbers; `row` says which of the unknowns and parameters are rows: 2 both, 1 both for one step only (the results are single numbers), 0 only the parameters, for one step */
typedef struct { int n; const int *op, *a, *b; const double *kr, *ki; int m; const int *out; } Program;
typedef struct { double r[W], i[W]; } V;
static void rows(const Program *f, int row, char *w)
{
    for (int i = 0; i < f->n; i++) {
        const int o = f->op[i];
        w[i] = o == Z ? row > 0 : o == P ? 1 : o == CST ? 0 : row < 2 ? 0 : o == NEG || o == SMUL ? w[f->a[i]] : w[f->a[i]] | w[f->b[i]];
    }
}
/* the two products at W points; the loops run over copies that cannot overlap, so that a compiler can take four points at once */
static inline void product_fused(V *restrict o, const V *restrict x, const V *restrict y)
{
    double s[W], t[W];
    for (int q = 0; q < W; q++) s[q] = -(x->i[q] * y->i[q]);
    for (int q = 0; q < W; q++) t[q] = x->i[q] * y->r[q];
    for (int q = 0; q < W; q++) s[q] = mad(x->r[q], y->r[q], s[q]);
    for (int q = 0; q < W; q++) t[q] = mad(x->r[q], y->i[q], t[q]);
    for (int q = 0; q < W; q++) o->r[q] = s[q];
    for (int q = 0; q < W; q++) o->i[q] = t[q];
}
static inline void product_plain(V *restrict o, const V *restrict x, const V *restrict y)
{
    double s[W], t[W];
    for (int q = 0; q < W; q++) s[q] = x->r[q] * y->r[q] - x->i[q] * y->i[q];
    for (int q = 0; q < W; q++) t[q] = x->r[q] * y->i[q] + x->i[q] * y->r[q];
    for (int q = 0; q < W; q++) o->r[q] = s[q];
    for (int q = 0; q < W; q++) o->i[q] = t[q];
}
static void evaluate(const Program *f, const char *w, const V *z, const V *p, V *v)
{
    for (int i = 0; i < f->n; i++) {
        V *o = v + i;
        const V *x = v + f->a[i], *y = v + f->b[i];
        const double kr = f->kr[i], ki = f->ki[i];
        switch (f->op[i]) {
        case Z: *o = z[f->a[i]]; break;
        case P: *o = p[f->a[i]]; break;
        case CST: for (int q = 0; q < W; q++) { o->r[q] = kr; o->i[q] = ki; } break;
        case ADD: for (int q = 0; q < W; q++) { o->r[q] = x->r[q] + y->r[q]; o->i[q] = x->i[q] + y->i[q]; } break;
        case SUB: for (int q = 0; q < W; q++) { o->r[q] = x->r[q] - y->r[q]; o->i[q] = x->i[q] - y->i[q]; } break;
        case NEG: for (int q = 0; q < W; q++) { o->r[q] = -x->r[q]; o->i[q] = -x->i[q]; } break;
        case SMUL: for (int q = 0; q < W; q++) { o->r[q] = kr * x->r[q]; o->i[q] = kr * x->i[q]; } break;
        default:
            if (w[f->a[i]] | w[f->b[i]]) product_fused(o, x, y);
            else product_plain(o, x, y);
        }
    }
}
/* one Newton step at W points: z -= (dF/dz)^-1 F; largest change.  F: m results, J: m x m results by rows; v: room for the steps of the longer of the two programs */
static double step(const Program *F, const Program *J, const char *wF, const char *wJ, V *z, const V *p, V *v, int used, int form)
{
    const int m = F->m;
    C f[W][MOST], A[W][MOST * MOST];
    double d = 0;
    evaluate(F, wF, z, p, v);
    for (int k = 0; k < m; k++) for (int q = 0; q < used; q++) f[q][k] = (C){v[F->out[k]].r[q], v[F->out[k]].i[q]};
    evaluate(J, wJ, z, p, v);
    for (int k = 0; k < m * m; k++) for (int q = 0; q < used; q++) A[q][k] = (C){v[J->out[k]].r[q], v[J->out[k]].i[q]};
    for (int q = 0; q < used; q++) {
        solve_one(m, A[q], f[q], form);
        for (int k = 0; k < m; k++) { const double s = size(f[q][k]); z[k].r[q] -= f[q][k].r; z[k].i[q] -= f[q][k].i; if (!(s <= d)) d = s; }
    }
    return d;
}
/* c + sig h w at the points s .. s + W - 1; w: K x POINTS complex numbers on the unit circle */
static void parameters(int s, double sig, const double *c, const double *h, const C *w, V *p)
{
    for (int k = 0; k < K; k++) for (int q = 0; q < W; q++) { const double a = sig * h[k]; const C u = w[k * POINTS + s + q]; p[k].r[q] = c[k] + a * u.r; p[k].i[q] = a * u.i; }
}
static Program program(int n, const int *op, const int *a, const int *b, const double *kr, const double *ki, int m, const int *out) { return (Program){n, op, a, b, kr, ki, m, out}; }
#define PROGRAM(X) int n##X, const int *op##X, const int *a##X, const int *b##X, const double *kr##X, const double *ki##X, const int *out##X
#define BOTH const Program f = program(nF, opF, aF, bF, krF, kiF, m, outF), g = program(nJ, opJ, aJ, bJ, krJ, kiJ, m, outJ); \
    char *wF = malloc(nF), *wJ = malloc(nJ); V *v = malloc(sizeof(V) * (nF > nJ ? nF : nJ)); if (!wF || !wJ || !v || m > MOST) return -1
/* from the solution z0 at the centre to the solutions at all points, over 40 smaller boxes with 4 steps each and 3 steps at the end; z: m x POINTS.  Returns 1 if every step stayed small */
int follow(PROGRAM(F), PROGRAM(J), int m, const double *z0, const double *c, const double *h, const double *w, double *z, double *last, int form)
{
    BOTH;
    enum { SMALLER = 40 };
    double large[SMALLER + 1] = {0};
    rows(&f, 2, wF); rows(&g, 2, wJ);
    for (int s = 0; s < POINTS; s += W) {
        V x[MOST], p[K];
        for (int k = 0; k < m; k++) for (int q = 0; q < W; q++) { x[k].r[q] = z0[2 * k]; x[k].i[q] = z0[2 * k + 1]; }
        for (int i = 0; i <= SMALLER; i++) {
            double d = 0;
            parameters(s, i + 1 >= SMALLER ? 1. : (i + 1) * 0.025, c, h, (const C *)w, p);
            for (int it = 0; it < (i < SMALLER ? 4 : 3); it++) d = step(&f, &g, wF, wJ, x, p, v, W, form);
            if (!(d <= large[i])) large[i] = d;
        }
        for (int k = 0; k < m; k++) for (int q = 0; q < W; q++) { z[2 * (k * POINTS + s + q)] = x[k].r[q]; z[2 * (k * POINTS + s + q) + 1] = x[k].i[q]; }
    }
    *last = large[SMALLER];
    int ok = 1;
    for (int i = 0; i < SMALLER; i++) if (!(large[i] <= 1e-3)) ok = 0;
    if (!(large[SMALLER] < 1e-9)) ok = 0;
    free(wF); free(wJ); free(v);
    return ok;
}
