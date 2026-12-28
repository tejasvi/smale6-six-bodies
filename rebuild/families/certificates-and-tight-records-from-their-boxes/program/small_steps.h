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
/* small_steps.h: the inverse of a complex matrix of up to 8 rows and the product A @ B of small complex matrices, as numpy (with its library OpenBLAS 0.3.3x) computes them,
   written out in single steps. sky = 1: as on processors with AVX-512, sky = 0: as on those without. fma(a, b, c) = a b + c with one rounding.
   To be compiled with -ffp-contract=off, so that no other step is fused. Matrices are stored by rows, complex numbers as pairs. */
#include <math.h>
typedef struct { double r, i; } cx;
#define MOST 16
static cx mul(cx a, cx b, int f)
{
    cx c;
    if (f) { c.r = fma(a.r, b.r, -(a.i * b.i)); c.i = fma(a.r, b.i, a.i * b.r); }
    else { c.r = a.r * b.r - a.i * b.i; c.i = a.r * b.i + a.i * b.r; }
    return c;
}
/* 1 / a */
static cx rec(cx a, int f)
{
    double q, d; cx c;
    if (fabs(a.r) >= fabs(a.i)) { q = a.i / a.r; d = 1. / (a.r * (f ? fma(q, q, 1.) : 1. + q * q)); c.r = d; c.i = -q * d; }
    else { q = a.r / a.i; d = 1. / (a.i * (f ? fma(q, q, 1.) : 1. + q * q)); c.r = q * d; c.i = -d; }
    return c;
}
/* sum over s = lo .. hi - 1 of A[s][t] x[s]: two separate sums, or (alternate) fused steps in turn */
static cx dot(cx A[MOST][MOST], int t, const cx *x, int lo, int hi, int alternate)
{
    cx c = {0, 0}; int s;
    if (alternate) {
        for (s = lo; s < hi; s++) { cx a = A[s][t], b = x[s]; c.r = fma(a.r, b.r, -fma(a.i, b.i, -c.r)); c.i = fma(a.i, b.r, fma(a.r, b.i, c.i)); }
        return c;
    } else {
        double p = 0, q = 0, r = 0, u = 0;
        for (s = lo; s < hi; s++) { cx a = A[s][t], b = x[s]; p = fma(a.r, b.r, p); q = fma(a.i, b.i, q); r = fma(a.i, b.r, r); u = fma(a.r, b.i, u); }
        c.r = p - q; c.i = r + u; return c;
    }
}
/* the factors of a complex matrix, column by column; A[c][r] = column c, row r; returns 0 if a pivot is zero */
static int zlu(int n, cx A[MOST][MOST], int *piv, int sky)
{
    int i, j, t, c, s;
    for (j = 0; j < n; j++) {
        cx *b = A[j], q, h; int p = j; double best = -1;
        for (i = 0; i < j; i++) { h = b[i]; b[i] = b[piv[i]]; b[piv[i]] = h; }
        for (i = 0; i < j; i++) { cx x = {-b[i].r, -b[i].i}; for (t = i + 1; t < j; t++) { cx u = mul(x, A[i][t], sky); b[t].r += u.r; b[t].i += u.i; } }
        if (j) for (t = j; t < n; t++) {
            double yr = 0, yi = 0;
            if (t < n - (n - j) % 4) for (s = 0; s < j; ) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; cx u = dot(A, t, b, s, s + g, 0); yr += u.r; yi += u.i; s += g; }
            else for (c = 0; c < j; c++) { cx u = mul(A[c][t], b[c], sky); yr += u.r; yi += u.i; }
            b[t].r -= yr; b[t].i -= yi;
        }
        for (t = j; t < n; t++) { double w = fabs(b[t].r) + fabs(b[t].i); if (w > best) { best = w; p = t; } }
        piv[j] = p; if (b[p].r == 0 && b[p].i == 0) return 0;
        if (p != j) for (c = 0; c <= j; c++) { h = A[c][j]; A[c][j] = A[c][p]; A[c][p] = h; }
        q = rec(b[j], 0); for (t = j + 1; t < n; t++) b[t] = mul(q, b[t], 0);
    }
    return 1;
}
/* n rows in blocks of at most `most` (a power of two), then the halves */
static int blocks(int n, int most, int *lo, int *hi)
{
    int nb = 0, i = 0;
    while (i < n) { int g = most; while (g > n - i) g /= 2; lo[nb] = i; hi[nb++] = i + g; i += g; }
    return nb;
}
/* L c = c, then U c = c in blocks of 4, 2, 1 rows (nb of them, lo .. hi - 1); d = the reciprocals of the diagonal */
static void ztri(int n, cx A[MOST][MOST], const cx *d, int nb, const int *lo, const int *hi, cx *c, int sky)
{
    int k, s, t; const cx one = {1., 0.};
    for (k = 0; k < nb; k++) {
        int f = sky && hi[k] - lo[k] < 4;
        if (lo[k]) for (t = lo[k]; t < hi[k]; t++) { cx u = dot(A, t, c, 0, lo[k], f); c[t].r -= u.r; c[t].i -= u.i; }
        for (s = lo[k]; s < hi[k]; s++) { cx v = c[s] = mul(one, c[s], sky); for (t = s + 1; t < hi[k]; t++) { cx u = mul(v, A[s][t], sky); c[t].r -= u.r; c[t].i -= u.i; } }
    }
    for (k = nb - 1; k >= 0; k--) {
        int f = sky && hi[k] - lo[k] < 4;
        if (hi[k] < n) for (t = lo[k]; t < hi[k]; t++) { cx u = dot(A, t, c, hi[k], n, f); c[t].r -= u.r; c[t].i -= u.i; }
        for (s = hi[k] - 1; s >= lo[k]; s--) { cx v = c[s] = mul(d[s], c[s], sky); for (t = lo[k]; t < s; t++) { cx u = mul(v, A[s][t], sky); c[t].r -= u.r; c[t].i -= u.i; } }
    }
}
/* count inverses; J and X: count x n x n; returns the number of singular ones */
static int fixed_zinv(int sky, int n, int count, const cx *J, cx *X)
{
    int e, i, j, bad = 0, lo[MOST], hi[MOST], nb = blocks(n, 4, lo, hi);
    for (e = 0; e < count; e++) {
        cx A[MOST][MOST], d[MOST], c[MOST], h; const cx *a = J + (long)e * n * n; cx *x = X + (long)e * n * n; int piv[MOST];
        for (i = 0; i < n; i++) for (j = 0; j < n; j++) A[j][i] = a[i * n + j];
        if (!zlu(n, A, piv, sky)) { bad++; continue; }
        for (i = 0; i < n; i++) d[i] = rec(A[i][i], sky);
        for (j = 0; j < n; j++) {
            for (i = 0; i < n; i++) { c[i].r = i == j; c[i].i = 0; }
            for (i = 0; i < n; i++) { h = c[i]; c[i] = c[piv[i]]; c[piv[i]] = h; }
            ztri(n, A, d, nb, lo, hi, c, sky);
            for (i = 0; i < n; i++) x[i * n + j] = c[i];
        }
    }
    return bad;
}
/* ------------------------------------------------ products of complex matrices */
/* sum of a[s * step] b[s], s < n: form 0 two separate sums, 1 fused steps in turn with b.r first, 2 with b.i first */
static cx dotc(int n, const cx *a, int step, const cx *b, int form)
{
    cx c = {0, 0}; int s;
    if (form == 0) {
        double p = 0, q = 0, r = 0, u = 0;
        for (s = 0; s < n; s++) {
            cx x = a[(long)s * step], y = b[s];
            if (!s) { p = x.r * y.r; q = x.i * y.i; r = x.i * y.r; u = x.r * y.i; }
            else { p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); u = fma(x.r, y.i, u); }
        }
        c.r = p - q; c.i = r + u; return c;
    }
    if (form == 1) {
        for (s = 0; s < n; s++) { cx x = a[(long)s * step], y = b[s]; c.r = fma(x.i, y.i, -fma(x.r, y.r, -c.r)); c.i = fma(x.r, y.i, fma(x.i, y.r, c.i)); }
        c.r = -c.r; return c;
    }
    for (s = 0; s < n; s++) { cx x = a[(long)s * step], y = b[s]; c.r = fma(x.r, y.r, -fma(x.i, y.i, -c.r)); c.i = fma(x.i, y.r, fma(x.r, y.i, c.i)); }
    return c;
}
/* C = A B, A: n x k, B: k x m, n and m at least 2 (numpy's A @ B); the rows of A go in groups of 6, 2 and 1 */
static void fixed_zproduct(int sky, int n, int k, int m, const cx *A, const cx *B, cx *C)
{
    int j, i, h, g, m4 = m - m % 4;
    for (j = 0; j < n; j += g) {
        g = n - j >= 6 ? 6 : n - j >= 2 ? 2 : 1;
        for (i = 0; i < m; i++) {
            int f = sky ? (i < m4 ? 0 : 2) : (i < m4 && g >= 4 ? 1 : 0);
            for (h = j; h < j + g; h++) C[(long)h * m + i] = dotc(k, B + i, m, A + (long)h * k, f);
        }
    }
}
