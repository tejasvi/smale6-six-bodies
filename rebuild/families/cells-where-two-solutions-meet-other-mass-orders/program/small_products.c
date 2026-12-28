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
/* small_products.c: numpy's products of small complex matrices, A @ B, A @ x, x @ B and x @ y, written out in single operations
   with double precision.  The digits are those of numpy 2.5.3 with its own OpenBLAS, on any processor:
     form 0   as on processors with AVX-512
     form 1   as on processors with AVX2 but without AVX-512
   Matrices are stored by rows, a complex number as real part, imaginary part.
     small_product(n, k, m, A, B, out, form)     A has n rows and k columns, B has k rows and m columns; a vector: n = 1 or m = 1
   Tried for all n, k, m up to 16.
   gcc -O2 -ffp-contract=off -shared -fPIC -o small_products.so small_products.c -lm      */
#include <math.h>

typedef struct { double r, i; } C;

/* one complex product as the library's C code forms it (f: with fused steps) */
static inline C mul(C a, C b, int f)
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
        C u = mul(a[m], x[m], f);
        for (int t = m + 1; t < k; t++) { const C w = mul(a[t], x[t], f); u.r += w.r; u.i += w.i; }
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
        for (int s = 0; s < k; s++) { const C u = mul(b[s * m + j], x[s], f); z.r += u.r; z.i += u.i; }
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
        for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) { const C z = mul(a[i], b[j], 0); o[i * m + j].r = 0.0 + z.r; o[i * m + j].i = 0.0 + z.i; }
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
