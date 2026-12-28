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
/* small_steps.c: numpy.linalg.solve with one right side and numpy.linalg.inv for complex matrices of up to 8 rows, numpy.linalg.solve for real matrices of up to 14 rows with one right side,
   and the products A @ B and A @ x of small complex matrices, written out in single steps.
   The last digits of these calls hang on the routines that numpy's library (OpenBLAS 0.3.3x) takes for a processor. Two kinds are written out: sky = 1 as with AVX-512 (its kernels SkylakeX), sky = 0 as without (Haswell).
   fma(a, b, c) = a b + c with one rounding. To be compiled with -ffp-contract=off, so that no other step is fused. Matrices are stored by rows, complex numbers as pairs. */
#include <math.h>
typedef struct { double r, i; } cx;
#define M 16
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
static cx dot(cx A[M][M], int t, const cx *x, int lo, int hi, int alternate)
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
static int zlu(int n, cx A[M][M], int *piv, int sky)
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
static void ztri(int n, cx A[M][M], const cx *d, int nb, const int *lo, const int *hi, cx *c, int sky)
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
/* count systems J x = f; J: count x n x n, f and x: count x n; returns the number of singular ones */
int fixed_zsolve(int sky, int n, int count, const cx *J, const cx *f, cx *x)
{
    int e, i, j, bad = 0, lo[M], hi[M], nb = blocks(n, 4, lo, hi);
    for (e = 0; e < count; e++) {
        cx A[M][M], d[M], h, *b = x + (long)e * n; const cx *a = J + (long)e * n * n; int piv[M];
        for (i = 0; i < n; i++) { for (j = 0; j < n; j++) A[j][i] = a[i * n + j]; b[i] = f[(long)e * n + i]; }
        if (!zlu(n, A, piv, sky)) { bad++; continue; }
        for (i = 0; i < n; i++) d[i] = rec(A[i][i], sky);
        for (i = 0; i < n; i++) { h = b[i]; b[i] = b[piv[i]]; b[piv[i]] = h; }
        ztri(n, A, d, nb, lo, hi, b, sky);
    }
    return bad;
}
/* count inverses; J and X: count x n x n; returns the number of singular ones */
int fixed_zinv(int sky, int n, int count, const cx *J, cx *X)
{
    int e, i, j, bad = 0, lo[M], hi[M], nb = blocks(n, 4, lo, hi);
    for (e = 0; e < count; e++) {
        cx A[M][M], d[M], c[M], h; const cx *a = J + (long)e * n * n; cx *x = X + (long)e * n * n; int piv[M];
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

/* ------------------------------------------------ real matrices; A[c][r] = column c, row r */
/* y[0 .. m - 1] -= (columns c0 .. c0 + n - 1, rows from r0) x */
static void dgemv(int m, int n, double A[M][M], int c0, int r0, const double *x, double *y, int sky)
{
    int i, k, m1 = m - m % 4;
#define T(k) A[c0 + (k)][r0 + i], x[k]
#define P(k) (A[c0 + (k)][r0 + i] * x[k])
    for (i = 0; i < m; i++) {
        double s = 0;
        if (i >= m1) { for (k = 0; k < n; k++) s = sky ? fma(T(k), s) : s + P(k); y[i] -= s; continue; }
        for (k = 0; k + 4 <= n; k += 4) y[i] -= sky ? fma(T(k + 3), fma(T(k + 2), fma(T(k), P(k + 1)))) : fma(T(k + 2), P(k)) + fma(T(k + 3), P(k + 1));
        if (k + 2 <= n) { y[i] -= sky ? fma(T(k), P(k + 1)) : P(k) + P(k + 1); k += 2; }
        if (k < n) y[i] -= P(k);
    }
#undef T
#undef P
}
/* sum of A[c0 + s][r] x[s], s < n: the library's product with a stride */
static double ddot(int n, double A[M][M], int c0, int r, const double *x, int sky)
{
    double u = 0, v = 0; int s, n4 = n & -4;
#define T(s) A[c0 + (s)][r], x[s]
#define P(s) (A[c0 + (s)][r] * x[s])
    for (s = 0; s < n4; s += 4)
        if (sky) { u += fma(T(s), P(s + 2)); v += fma(T(s + 1), P(s + 3)); }
        else { u += P(s) + P(s + 2); v += P(s + 1) + P(s + 3); }
    for (; s < n; s++) u = sky ? fma(T(s), u) : u + P(s);
#undef T
#undef P
    return u + v;
}
/* factors of the columns c0 .. c0 + n - 1, rows r0 .. rows - 1, one column after the other; piv[c0 + j] = row of the pivot */
static int dgetf2(int rows, int r0, int c0, int n, double A[M][M], int *piv, int sky)
{
    int i, j, t, c, m = rows - r0;
    for (j = 0; j < n && j < m; j++) {
        double *b = A[c0 + j] + r0, w = -1, h; int p = j;
        for (i = 0; i < j; i++) { int q = piv[c0 + i] - r0; h = b[i]; b[i] = b[q]; b[q] = h; }
        for (i = 1; i < j; i++) b[i] -= ddot(i, A, c0, r0 + i, b, sky);
        if (j) dgemv(m - j, j, A, c0, r0 + j, b, b + j, sky);
        for (t = j; t < m; t++) if (fabs(b[t]) > w) { w = fabs(b[t]); p = t; }
        piv[c0 + j] = p + r0; if (b[p] == 0) return 0;
        if (p != j) for (c = 0; c <= j; c++) { double *a = A[c0 + c] + r0; h = a[j]; a[j] = a[p]; a[p] = h; }
        h = 1. / b[j]; for (t = j + 1; t < m; t++) b[t] *= h;
    }
    return 1;
}
/* the library's factors: with AVX-512 its long blocks have two columns, and from 9 columns on the matrix is cut in halves; without AVX-512 so small a matrix goes in one piece */
static int dgetrf(int rows, int r0, int c0, int n, double A[M][M], int *piv, int sky)
{
    int bl = sky ? (n / 2 + 1) / 2 * 2 : 0, j, c, i, s, k, t;
    if (bl <= 4) return dgetf2(rows, r0, c0, n, A, piv, sky);
    for (j = 0; j < n; j += bl) {
        int jb = n - j < bl ? n - j : bl, lo[M], hi[M], nb = blocks(jb, 16, lo, hi), R = r0 + j, C = c0 + j;
        if (!dgetrf(rows, R, C, jb, A, piv, sky)) return 0;
        for (c = c0; c < c0 + n; c++) if (c < C || c >= C + jb) for (i = 0; i < jb; i++) { double *a = A[c], h = a[R + i]; a[R + i] = a[piv[C + i]]; a[piv[C + i]] = h; }
        for (c = C + jb; c < c0 + n; c++) {
            double *b = A[c] + R, u;
            for (k = 0; k < nb; k++) {
                if (lo[k]) for (t = lo[k]; t < hi[k]; t++) { for (u = 0, s = 0; s < lo[k]; s++) u = fma(A[C + s][R + t], b[s], u); b[t] -= u; }
                for (s = lo[k]; s < hi[k]; s++) for (t = s + 1; t < hi[k]; t++) b[t] = fma(-b[s], A[C + s][R + t], b[t]);
            }
            for (t = jb; t < rows - R; t++) { for (u = 0, s = 0; s < jb; s++) u = fma(A[C + s][R + t], b[s], u); b[t] -= u; }
        }
    }
    return 1;
}
/* A x = f for one real matrix of n rows (stored by rows) and one right side; returns 1 if it is singular */
int fixed_dsolve(int sky, int n, const double *a, const double *f, double *x)
{
    double A[M][M], h; int piv[M], i, j, t;
    for (i = 0; i < n; i++) { for (j = 0; j < n; j++) A[j][i] = a[i * n + j]; x[i] = f[i]; }
    if (!dgetrf(n, 0, 0, n, A, piv, sky)) return 1;
    for (i = 0; i < n; i++) { h = x[i]; x[i] = x[piv[i]]; x[piv[i]] = h; }
    for (i = 0; i < n; i++) for (t = i + 1; t < n; t++) x[t] = sky ? fma(-x[i], A[i][t], x[t]) : x[t] + -x[i] * A[i][t];
    for (i = n - 1; i >= 0; i--) { x[i] /= A[i][i]; for (t = 0; t < i; t++) x[t] = sky ? fma(-x[i], A[i][t], x[t]) : x[t] + -x[i] * A[i][t]; }
    return 0;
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
void fixed_zproduct(int sky, int n, int k, int m, const cx *A, const cx *B, cx *C)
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
/* y = A x, A: n x k (numpy's A @ x) */
void fixed_ztimes(int sky, int n, int k, const cx *A, const cx *x, cx *y)
{
    int j, i, l, m = k - k % 4;
    for (j = 0; j < n; j++) {
        const cx *a = A + (long)j * k; double p[2][2] = {{0, 0}, {0, 0}}, q[2][2] = {{0, 0}, {0, 0}}, r, s;
        for (i = 0; i < m; i++) {
            l = i % 2;
            p[l][0] = fma(a[i].r, x[i].r, p[l][0]); p[l][1] = fma(a[i].i, x[i].r, p[l][1]);
            q[l][0] = fma(a[i].i, x[i].i, q[l][0]); q[l][1] = fma(a[i].r, x[i].i, q[l][1]);
        }
        r = (p[0][0] - q[0][0]) + (p[1][0] - q[1][0]); s = (p[0][1] + q[0][1]) + (p[1][1] + q[1][1]);
        if (m < k) {
            double u = 0, v = 0;
            for (i = m; i < k; i++) { cx w = mul(a[i], x[i], sky); if (i == m) { u = w.r; v = w.i; } else { u += w.r; v += w.i; } }
            if (m) { r += u; s += v; } else { r = u; s = v; }
        }
        y[j].r = r; y[j].i = s;
    }
}
