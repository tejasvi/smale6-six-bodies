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
/* NOTICE.  This file was written for these texts, but the order of its operations is that of routines of LAPACK (https://github.com/Reference-LAPACK/lapack), so that the last digits are theirs.
   Changed: written in another language, for small matrices, without the guards against overflow.  The notice of LAPACK:

   Copyright (c) 1992-2023 The University of Tennessee and The University
                           of Tennessee Research Foundation.  All rights
                           reserved.
   Copyright (c) 2000-2023 The University of California Berkeley. All
                           rights reserved.
   Copyright (c) 2006-2023 The University of Colorado Denver.  All rights
                           reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

   - Redistributions of source code must retain the above copyright
     notice, this list of conditions and the following disclaimer.

   - Redistributions in binary form must reproduce the above copyright
     notice, this list of conditions and the following disclaimer listed
     in this license in the documentation and/or other materials
     provided with the distribution.

   - Neither the name of the copyright holders nor the names of its
     contributors may be used to endorse or promote products derived from
     this software without specific prior written permission.

   The copyright holders provide no reassurances that the source code
   provided does not infringe any patent, copyright, or any other
   intellectual property rights of third parties.  The copyright holders
   disclaim any liability to any recipient for claims brought against
   recipient by any third party for infringement of that parties
   intellectual property rights.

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
/* dsolve.c: linear systems with real numbers, with the digits that numpy.linalg.solve gives (LAPACK's dgesv in OpenBLAS): elimination with row exchanges, column by column or in nested blocks,
   then both triangles.  sky = 1: as on processors with AVX-512, sky = 0: as without it; the two differ in where a product and a sum are rounded once (fma).  Notices: NOTICES.txt */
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
/* y -= a x: with AVX-512 fused everywhere, without it only in the full pieces of 16 */
static void axpy(int n, double a, const double *x, double *y, int sky) { int q = sky ? n : n & -16; for (int k = 0; k < n; k++) y[k] = k < q ? fma(-a, x[k], y[k]) : y[k] - a * x[k]; }
/* LU with row exchanges of m rows and n columns: in nested blocks */
static void drec(int m, int n, double *A, int ld, int *piv, int sky) {
  int U = sky ? 2 : 8, bl = (n / 2 + U - 1) / U * U; if (bl <= 2 * U) { dlu(m, n, A, ld, piv, sky); return; }
  for (int j = 0; j < n; j += bl) { int jb = n - j < bl ? n - j : bl, R = m - j - jb; drec(m - j, jb, A + j * ld + j, ld, piv + j, sky); for (int i = j; i < j + jb; i++) piv[i] += j;
    for (int c = j + jb; c < n; c++) { double *b = A + c * ld; for (int i = j; i < j + jb; i++) { double t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
      blocks(jb, A + j * ld + j, ld, b + j);
      for (int t = 0; t < R; t++) { const double *a = A + j * ld + j + jb + t; double s = a[0] * b[j];
        if (jb >= 12 && (R & 4) && t >= (R & ~7) && t < (R & ~7) + 4) { double u = a[ld] * b[j + 1]; for (int k = 2; k < jb; k += 2) { s = fma(a[k * ld], b[j + k], s); if (k + 1 < jb) u = fma(a[(k + 1) * ld], b[j + k + 1], u); } s += u; }  /* a block of 4 rows: even and odd places in two chains */
        else for (int k = 1; k < jb; k++) s = fma(a[k * ld], b[j + k], s);
        b[j + jb + t] -= s; } } }
  for (int j = 0; j < n; j += bl) { int jb = n - j < bl ? n - j : bl; for (int i = j + jb; i < n; i++) if (piv[i] != i) for (int c = j; c < j + jb; c++) { double t = A[c * ld + i]; A[c * ld + i] = A[c * ld + piv[i]]; A[c * ld + piv[i]] = t; } } }
/* one right side of a real system: exchanges, then both triangles column by column, with a division by the diagonal */
void dsolve(int B, int n, const double *M, const double *b, double *x, int sky) {
  for (int e = 0; e < B; e++, M += n * n, b += n, x += n) { double A[MAXN * MAXN]; int piv[MAXN]; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    drec(n, n, A, n, piv, sky); memcpy(x, b, sizeof(double) * n); for (int i = 0; i < n; i++) { double t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
    for (int i = 0; i < n; i++) axpy(n - 1 - i, x[i], A + i * n + i + 1, x + i + 1, sky);
    for (int i = n - 1; i >= 0; i--) { x[i] /= A[i * n + i]; axpy(i, x[i], A + i * n, x, sky); } } }
