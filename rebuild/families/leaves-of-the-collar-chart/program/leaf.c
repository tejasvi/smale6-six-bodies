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
/* leaf.c: the floating point numbers of a leaf out of its box and the solution at the centre of the box, with the same digits on
   every processor: the solution at 18 points around the centre by Newton's method, from these its change over the box to first and
   second order, the inverse of the derivative and the change of the inverse. All in double precision, one step after the other as
   Python and numpy took them.

   The equations stand in charts.inc, the small linear systems in linear.c, powers in power.c.
   Compile with -O2 -ffp-contract=off -shared -fPIC; no other setting is needed. */
#include <math.h>
#include <stdint.h>
#include <string.h>
#include "fused.h"

typedef struct { double r, i; } C;
void solve9(const C *A, const C *b, C *x, int sky);             /* linear.c: complex system with 9 rows */
void inverse(const double *A, double *X, int n, int sky);       /* linear.c: inverse of a real matrix */
double power(double x, double y);                               /* power.c: x ** y */

/* ---- complex numbers as numpy's single numbers: no fused step ---- */
static inline C mul(C a, C b) { C z = {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; return z; }
static inline C add(C a, C b) { C z = {a.r + b.r, a.i + b.i}; return z; }
static inline C sub(C a, C b) { C z = {a.r - b.r, a.i - b.i}; return z; }
static inline C neg(C a) { C z = {-a.r, -a.i}; return z; }
static inline C real(double a) { C z = {a, 0}; return z; }
static inline C rmul(double a, C b) { C z = {a * b.r, a * b.i}; return z; }
static inline C mulr(C a, double b) { C z = {a.r * b, a.i * b}; return z; }
static inline C addr(C a, double b) { C z = {a.r + b, a.i}; return z; }
static inline C subr(C a, double b) { C z = {a.r - b, a.i}; return z; }
#include "charts.inc"

enum { K = 3, N = 9, M = 18 };                                  /* parameters, unknowns, real unknowns */
/* every equation times a power of two, so that its largest coefficient lies between 1 and 2 */
static const double SCALE[N] = {0x1p-3, 0x1p-8, 0x1p-3, 0x1p-8, 0x1p-2, 0x1p-3, 0x1p-3, 0x1p-2, 1};
static void rows(const double *p, const C *y, C *f) { rows_X(p, y, f); for (int i = 0; i < N; i++) f[i] = rmul(SCALE[i], f[i]); }
static void slopes(const double *p, const C *y, C *J) { slopes_X(p, y, J); for (int i = 0; i < N * N; i++) J[i] = rmul(SCALE[i / N], J[i]); }

/* the largest absolute value */
static double largest(const C *z)
{
    double top = 0;
    for (int j = 0; j < N; j++) {
        const double a = fabs(z[j].r), b = fabs(z[j].i), g = a > b ? a : b, k = a > b ? b : a, q = g == 0 ? 0 : k / g, v = g * sqrt(fused(q, q, 1.0));
        if (v > top) top = v;
    }
    return top;
}

/* Newton's method from the centre y0 at the parameters p; 0: it runs away */
static int solution(const C *y0, const double *p, C *y, int sky)
{
    C f[N], J[N * N], d[N];
    memcpy(y, y0, sizeof(C) * N);
    for (int step = 0; step < 60; step++) {
        rows(p, y, f); slopes(p, y, J);
        for (int j = 0; j < N; j++) f[j] = neg(f[j]);
        solve9(J, f, d, sky);
        for (int j = 0; j < N; j++) y[j] = add(y[j], d[j]);
        const double a = largest(d), b = largest(y);
        if (a < 1e-14 * (b > 1 ? b : 1)) return 1;
        if (!(b < 1e300)) return 0;
    }
    return 1;
}

/* the derivative at (p, y) as a real 18 x 18 matrix */
static void derivative(const double *p, const C *y, double *R)
{
    C J[N * N];
    slopes(p, y, J);
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) {
        const C z = J[a * N + b];
        R[a * M + b] = z.r; R[a * M + N + b] = -z.i; R[(a + N) * M + b] = z.i; R[(a + N) * M + N + b] = z.r;
    }
}

/* product of real 18 x 18 matrices. Columns 0 to 15: every number is one chain of fused steps. Columns 16 and 17: eight chains, one
   for every place modulo 8, added in pairs of neighbours in the rows 0 to 15 and across the halves in the rows 16 and 17.
   (The order is that of OpenBLAS 0.3.34 with AVX-512; its notice stands in linear.c.) With AVX2 alone (sky = 0) all columns are as 0 to 15. */
static void product(const double *A, const double *B, double *P, int sky)
{
    for (int a = 0; a < M; a++) {
        for (int b = 0; b < (sky ? 16 : M); b++) {
            double s = 0;
            for (int t = 0; t < M; t++) s = fused(A[a * M + t], B[t * M + b], s);
            P[a * M + b] = s;
        }
        for (int b = sky ? 16 : M; b < M; b++) {
            double s[8] = {0};
            for (int t = 0; t < M; t++) s[t % 8] = fused(A[a * M + t], B[t * M + b], s[t % 8]);
            P[a * M + b] = a < 16 ? ((s[0] + s[1]) + (s[2] + s[3])) + ((s[4] + s[5]) + (s[6] + s[7]))
                                  : ((s[0] + s[4]) + (s[2] + s[6])) + ((s[1] + s[5]) + (s[3] + s[7]));
        }
    }
}

/* sky: the digits of a processor with AVX-512 (1) or with AVX2 alone (0); box: centre and half widths of the three parameters; centre: real parts, then imaginary parts of the 9 unknowns.
   out (810 numbers): first change V, 18 x 3; inverse Y, columns 0 to 8 of 18 rows; its change, three such matrices; second change,
   for each unknown the six pairs of parameters 00 01 02 11 12 22, real and imaginary part.   Returns 1 when Newton's method runs away. */
int leaf(int sky, const double *box, const double *centre, double *out)
{
    static const int FIRST[6] = {0, 0, 0, 1, 1, 2}, SECOND[6] = {0, 1, 2, 1, 2, 2};
    double *V = out, *Y0 = out + 54, *Y1 = out + 216, *W = out + 702, d[K], R[M * M], Y[M * M], Rp[M * M], Rm[M * M], D[M * M], minus[M * M], one[M * M], two[M * M];
    C y[N], plus[K][N], less[K][N];
    for (int j = 0; j < N; j++) { y[j].r = centre[j]; y[j].i = centre[N + j]; }
    derivative(box, y, R);
    inverse(R, Y, M, sky);
    for (int a = 0; a < M; a++) for (int b = 0; b < N; b++) Y0[a * N + b] = Y[a * M + b];
    for (int a = 0; a < K; a++) {
        double p[K];
        d[a] = 0.25 * box[K + a];
        memcpy(p, box, sizeof p); p[a] += d[a];
        if (!solution(y, p, plus[a], sky)) return 1;
        derivative(p, plus[a], Rp);
        memcpy(p, box, sizeof p); p[a] -= d[a];
        if (!solution(y, p, less[a], sky)) return 1;
        derivative(p, less[a], Rm);
        const double w = 1.0 / (2 * d[a]);
        for (int j = 0; j < N; j++) {
            const C z = sub(plus[a][j], less[a][j]);
            V[j * K + a] = z.r * w; V[(N + j) * K + a] = z.i * w;
        }
        for (int i = 0; i < M * M; i++) { D[i] = (Rp[i] - Rm[i]) / (2 * d[a]); minus[i] = -Y[i]; }
        product(minus, D, one, sky); product(one, Y, two, sky);
        for (int i = 0; i < M; i++) for (int b = 0; b < N; b++) Y1[(a * M + i) * N + b] = two[i * M + b];
    }
    for (int m = 0; m < 6; m++) {
        const int a = FIRST[m], b = SECOND[m];
        C z[N];
        if (a == b) {
            const double w = 1.0 / (d[a] * d[a]);
            for (int j = 0; j < N; j++) z[j] = rmul(0.5, rmul(w, add(sub(plus[a][j], rmul(2.0, y[j])), less[a][j])));
        } else {
            const double w = 1.0 / (4 * d[a] * d[b]);
            C at[4][N];
            for (int q = 0; q < 4; q++) {
                double p[K];
                memcpy(p, box, sizeof p); p[a] += q < 2 ? d[a] : -d[a]; p[b] += q % 2 ? -d[b] : d[b];
                if (!solution(y, p, at[q], sky)) return 1;
            }
            for (int j = 0; j < N; j++) z[j] = rmul(w, add(sub(sub(at[0][j], at[1][j]), at[2][j]), at[3][j]));
        }
        for (int j = 0; j < N; j++) { W[12 * j + 2 * m] = z[j].r; W[12 * j + 2 * m + 1] = z[j].i; }
    }
    return 0;
}
