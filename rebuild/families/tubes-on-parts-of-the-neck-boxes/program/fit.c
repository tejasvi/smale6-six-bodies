/* NOTICES.  This file was written for these texts, but its operations stand in the order of three free libraries, so that the last digits are theirs:
   OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell in kernel/x86_64)
   for the inverse of a small matrix.  Changed: plain C in place of assembler and of blocks for the cache.
   NumPy (https://github.com/numpy/numpy; numpy/_core/src/umath/loops_arithm_fp.dispatch.c.src) for products of arrays of complex numbers.  Changed: one number
   at a time.
   pocketfft, as NumPy brings it (https://github.com/mreineck/pocketfft), for the Fourier transform.  Changed: the lengths 16 and 32 only.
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
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.

   Copyright (C) 2010-2018 Max-Planck-Society
   All rights reserved.

   Redistribution and use in source and binary forms, with or without modification,
   are permitted provided that the following conditions are met:

   * Redistributions of source code must retain the above copyright notice, this
     list of conditions and the following disclaimer.
   * Redistributions in binary form must reproduce the above copyright notice, this
     list of conditions and the following disclaimer in the documentation and/or
     other materials provided with the distribution.
   * Neither the name of the copyright holder nor the names of its contributors may
     be used to endorse or promote products derived from this software without
     specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
   ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
   WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
   DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
   ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
   (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
   LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
   ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
   SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */

/* The polynomials of a tube out of its values at the N x N x N points with |z| = 1: centres, matrices of derivatives there, their inverses, a
   discrete Fourier transform. Every step is written down as single double operations; fma(a, b, c) = a b + c with one rounding stands where the
   first run of these computations had it. Compiled with -ffp-contract=off the result has the same bits on every processor. */
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "system.h"

typedef struct { double r, i; } C;
/* a b + c rounded once. A processor with the instruction does it; for others the exact steps are written out (product and sums with their errors, the last
   but one rounded to odd), because the C library's own version for such processors can round a tie to the wrong side */
#if defined(__FMA__) || defined(__aarch64__) || defined(__FP_FAST_FMA)
#define FMA __builtin_fma
#else
static inline double sum2(double a, double b, double *e) { const double s = a + b, t = s - a; *e = (a - (s - t)) + (b - t); return s; }
static inline double FMA(double a, double b, double c)
{
    const double p = a * b, ca = 134217729. * a, cb = 134217729. * b, ah = ca - (ca - a), bh = cb - (cb - b), al = a - ah, bl = b - bh;
    if (p == 0 || c == 0 || !(fabs(p) > 0x1p-900) || !(fabs(p) < 0x1p900) || !(fabs(c) > 0x1p-900) || !(fabs(c) < 0x1p900) || !(fabs(a) < 0x1p900) ||
        !(fabs(b) < 0x1p900)) return fma(a, b, c);
    double q = ((ah * bh - p) + ah * bl + al * bh) + al * bl, u, v, w, r;
    const double th = sum2(c, q, &u), vh = sum2(p, th, &v);
    w = sum2(u, v, &r);
    if (r != 0) { union { double d; int64_t i; } k = {w}; if (!(k.i & 1)) k.i += (r > 0) == (w > 0) ? 1 : -1; w = k.d; }
    return vh + w;
}
#endif

/* ---- points ---- */
/* a product of arrays: the second part of each sum is rounded first */
static inline C fused(C a, C b) { return (C){FMA(a.r, b.r, -(a.i * b.i)), FMA(a.r, b.i, a.i * b.r)}; }
static inline C plain(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C add(C a, C b) { return (C){a.r + b.r, a.i + b.i}; }
static inline C sub(C a, C b) { return (C){a.r - b.r, a.i - b.i}; }

/* ---- Fourier transform of length 16 or 32, factors 2 8 and 8 4 ---- */
static inline C turned(C a, C w) { return (C){a.r * w.r + a.i * w.i, a.i * w.r - a.r * w.i}; }      /* a times the conjugate of w */
static inline C quarter(C a) { return (C){a.i, -a.r}; }
#define H 0.707106781186547524400844362104849
static inline C eighth(C a) { return (C){H * (a.r + a.i), H * (a.i - a.r)}; }
static inline C three(C a) { return (C){H * (a.i - a.r), H * (-a.r - a.i)}; }

static void pass2(int ido, int l1, const C *c, C *h, const C *w)
{
    for (int k = 0; k < l1; k++) for (int i = 0; i < ido; i++) {
        C a = c[i + ido * 2 * k], b = c[i + ido * (1 + 2 * k)], d = sub(a, b);
        h[i + ido * k] = add(a, b);
        h[i + ido * (k + l1)] = i ? turned(d, w[i - 1]) : d;
    }
}

static void pass4(int ido, int l1, const C *c, C *h, const C *w)
{
    for (int k = 0; k < l1; k++) for (int i = 0; i < ido; i++) {
        const C *x = c + i + ido * 4 * k;
        C t2 = add(x[0], x[2 * ido]), t1 = sub(x[0], x[2 * ido]), t3 = add(x[ido], x[3 * ido]), t4 = quarter(sub(x[ido], x[3 * ido]));
        C y[4] = {add(t2, t3), add(t1, t4), sub(t2, t3), sub(t1, t4)};
        for (int q = 0; q < 4; q++) h[i + ido * (k + l1 * q)] = i && q ? turned(y[q], w[(q - 1) * (ido - 1) + i - 1]) : y[q];
    }
}

static void pass8(int ido, int l1, const C *c, C *h, const C *w)
{
    for (int k = 0; k < l1; k++) for (int i = 0; i < ido; i++) {
        const C *x = c + i + ido * 8 * k;
        C p1 = add(x[ido], x[5 * ido]), a5 = sub(x[ido], x[5 * ido]), p3 = add(x[3 * ido], x[7 * ido]), a7 = quarter(sub(x[3 * ido], x[7 * ido]));
        C a1 = add(p1, p3), a3 = quarter(sub(p1, p3)), q5 = eighth(add(a5, a7)), q7 = three(sub(a5, a7));
        C a0 = add(x[0], x[4 * ido]), a4 = sub(x[0], x[4 * ido]), a2 = add(x[2 * ido], x[6 * ido]), a6 = quarter(sub(x[2 * ido], x[6 * ido]));
        C s = add(a0, a2), d = sub(a0, a2), e = add(a4, a6), f = sub(a4, a6);
        C y[8] = {add(s, a1), add(e, q5), add(d, a3), add(f, q7), sub(s, a1), sub(e, q5), sub(d, a3), sub(f, q7)};
        for (int q = 0; q < 8; q++) h[i + ido * (k + l1 * q)] = i && q ? turned(y[q], w[(q - 1) * (ido - 1) + i - 1]) : y[q];
    }
}

static void line(int N, C *c, const C *w)          /* w: the N roots of unity, as the transform takes them */
{
    C h[32], t[32];
    if (N == 16) {
        for (int i = 1; i < 8; i++) t[i - 1] = w[i];
        pass2(8, 1, c, h, t);
        pass8(1, 2, h, c, t);
    } else {
        for (int j = 1; j < 8; j++) for (int i = 1; i < 4; i++) t[(j - 1) * 3 + i - 1] = w[j * i];
        pass8(4, 1, c, h, t);
        pass4(1, 8, h, c, t);
    }
}

/* in place, last coordinate first; only coefficients with all degrees <= deg are finished */
static void cube(int N, C *v, int deg, const C *w)
{
    C b[32];
    for (int l = 0; l < N * N; l++) line(N, v + (size_t)l * N, w);
    for (int i = 0; i < N; i++) for (int k = 0; k <= deg; k++) {
        C *p = v + (size_t)i * N * N + k;
        for (int j = 0; j < N; j++) b[j] = p[(size_t)j * N];
        line(N, b, w);
        for (int j = 0; j <= deg; j++) p[(size_t)j * N] = b[j];
    }
    for (int j = 0; j <= deg; j++) for (int k = 0; k <= deg; k++) {
        C *p = v + (size_t)j * N + k;
        for (int i = 0; i < N; i++) b[i] = p[(size_t)i * N * N];
        line(N, b, w);
        for (int i = 0; i <= deg; i++) p[(size_t)i * N * N] = b[i];
    }
}

/* ---- inverse of a small matrix: columns, row pivots, unknowns in blocks of 4, 2, 1 ---- */
#define NM 5
static inline C dot0(const C *a, int sa, const C *b, int n)                                            /* sum of a[k sa] b[k], real and imaginary parts apart */
{
    double p = a->r * b->r, q = a->i * b->i, r = a->i * b->r, s = a->r * b->i;
    for (int k = 1; k < n; k++) {
        C x = a[k * sa], y = b[k];
        p = FMA(x.r, y.r, p); q = FMA(x.i, y.i, q); r = FMA(x.i, y.r, r); s = FMA(x.r, y.i, s);
    }
    return (C){p - q, r + s};
}

static inline C over(C a)
{
    if (fabs(a.r) >= fabs(a.i)) { double q = a.i / a.r, d = 1.0 / (a.r * (1.0 + q * q)); return (C){d, -q * d}; }
    double q = a.r / a.i, d = 1.0 / (a.i * (1.0 + q * q));
    return (C){q * d, -d};
}

static int inverse(int n, const C *M, C *X)                                                            /* M by rows, X by rows */
{
    C A[NM][NM], x[NM], dg[NM];
    int piv[NM];
    for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) A[j][i] = M[i * n + j];                    /* A[j] = column j */
    for (int j = 0; j < n; j++) {
        C *b = A[j], t;
        for (int i = 0; i < j; i++) { t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
        for (int i = 0; i < j; i++) for (int s = i + 1; s < j; s++) { t = plain((C){-b[i].r, -b[i].i}, A[i][s]); b[s] = add(b[s], t); }
        if (j) for (int s = j; s < n; s++) {
            C y = {0.0, 0.0};
            if (s < n - (n - j) % 4)
                for (int k = 0, g; k < j; k += g) { g = j - k >= 4 ? 4 : j - k >= 2 ? 2 : 1; y = add(y, dot0(&A[k][s], NM, b + k, g)); }
            else
                for (int k = 0; k < j; k++) y = add(y, plain(A[k][s], b[k]));
            b[s] = sub(b[s], y);
        }
        int p = j;
        double best = fabs(b[j].r) + fabs(b[j].i);
        for (int s = j + 1; s < n; s++) { double v = fabs(b[s].r) + fabs(b[s].i); if (v > best) { best = v; p = s; } }
        if (best == 0.0) return 1;
        piv[j] = p;
        if (p != j) for (int k = 0; k <= j; k++) { t = A[k][j]; A[k][j] = A[k][p]; A[k][p] = t; }
        t = over(b[j]);
        for (int s = j + 1; s < n; s++) b[s] = plain(t, b[s]);
    }
    for (int j = 0; j < n; j++) dg[j] = over(A[j][j]);
    for (int col = 0; col < n; col++) {
        for (int i = 0; i < n; i++) x[i] = (C){i == col ? 1.0 : 0.0, 0.0};
        for (int i = 0; i < n; i++) { C t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
        int lo[4], hi[4], nb = 0;
        for (int i = 0, g; i < n; i += g) { g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; }
        for (int q = 0; q < nb; q++) {
            if (lo[q]) for (int s = lo[q]; s < hi[q]; s++) x[s] = sub(x[s], dot0(&A[0][s], NM, x, lo[q]));
            for (int s = lo[q]; s < hi[q]; s++) {
                x[s] = plain((C){1.0, 0.0}, x[s]);
                for (int t = s + 1; t < hi[q]; t++) x[t] = sub(x[t], plain(x[s], A[s][t]));
            }
        }
        for (int q = nb - 1; q >= 0; q--) {
            if (hi[q] < n) for (int s = lo[q]; s < hi[q]; s++) x[s] = sub(x[s], dot0(&A[hi[q]][s], NM, x + hi[q], n - hi[q]));
            for (int s = hi[q] - 1; s >= lo[q]; s--) {
                x[s] = plain(dg[s], x[s]);
                for (int t = lo[q]; t < s; t++) x[t] = sub(x[t], plain(x[s], A[s][t]));
            }
        }
        for (int i = 0; i < n; i++) X[i * n + col] = x[i];
    }
    return 0;
}

/* ---- the fit ----
   z: n x P values, pv: the parameters at the same P = N^3 points; powers: 11 x 32 powers of the 32 roots of unity; roots: the roots as the transform takes them
   mon: the nm monomials of degree <= deg, in the order in which they are added up; out: n x nm centres, then n n x nd entries of the inverse for the monomials md
   of degree <= dy. Returns 1 if a matrix has no inverse. */
int fit(const System *sys, int N, const C *pv, const C *z, const C *powers, const C *roots, int nm, const int *mon, int deg,
        int nd, const int *md, int dy, C *cen, C *inv)
{
    enum { B = 64 };
    const int nn = sys->nodes, n = sys->n, *op = sys->op, *a1 = sys->a1, *a2 = sys->a2, *jo = sys->derivatives;
    const double *cr = sys->cr, *ci = sys->ci;
    int P = N * N * N, st = 32 / N, bad = 0;
    double s = 1.0 / P;
    C *v = malloc(sizeof(C) * P), *Y = malloc(sizeof(C) * P * n * n), *w = malloc(sizeof(C) * B * (nn + n)), rt[32];
    for (int k = 0; k < N; k++) rt[k] = roots[k * st];
    for (int u = 0; u < n; u++) {
        memcpy(v, z + (size_t)u * P, sizeof(C) * P);
        cube(N, v, deg, rt);
        for (int m = 0; m < nm; m++) { C c = v[((size_t)mon[3 * m] * N + mon[3 * m + 1]) * N + mon[3 * m + 2]]; cen[u * nm + m] = (C){c.r * s, c.i * s}; }
    }
    for (int p0 = 0; p0 < P && !bad; p0 += B) {
        C *val = w + (size_t)nn * B;
        for (int u = 0; u < n; u++) {
            C *t = val + u * B;
            for (int q = 0; q < B; q++) t[q] = (C){0.0, 0.0};
            for (int m = 0; m < nm; m++) {
                const C *x = powers + 32 * mon[3 * m], *y = powers + 32 * mon[3 * m + 1], *g = powers + 32 * mon[3 * m + 2], c = cen[u * nm + m];
                C e = x[p0 / (N * N) * st], f = N == 16 ? fused(c, e) : fused(e, c);
                for (int r = 0; r < B; r += N) {
                    C a = fused(f, y[(p0 + r) / N % N * st]);
                    for (int q = 0; q < N; q++) t[r + q] = add(t[r + q], fused(a, g[q * st]));
                }
            }
        }
        for (int i = 0; i < nn; i++) {
            C *t = w + (size_t)i * B, k = {cr[i], ci[i]};
            const C *x = w + (size_t)a1[i] * B, *y = w + (size_t)a2[i] * B;
            switch (op[i]) {
            case 0: memcpy(t, val + a1[i] * B, sizeof(C) * B); break;
            case 1: memcpy(t, pv + (size_t)a1[i] * P + p0, sizeof(C) * B); break;
            case 2: for (int q = 0; q < B; q++) t[q] = k; break;
            case 3: for (int q = 0; q < B; q++) t[q] = add(x[q], y[q]); break;
            case 4: for (int q = 0; q < B; q++) t[q] = sub(x[q], y[q]); break;
            case 5: for (int q = 0; q < B; q++) t[q] = (C){-x[q].r, -x[q].i}; break;
            case 6: for (int q = 0; q < B; q++) t[q] = fused(x[q], y[q]); break;
            default: for (int q = 0; q < B; q++) t[q] = (C){k.r * x[q].r, k.r * x[q].i};
            }
        }
        for (int q = 0; q < B; q++) {
            C M[NM * NM], X[NM * NM];
            for (int e = 0; e < n * n; e++) M[e] = w[(size_t)jo[e] * B + q];
            bad |= inverse(n, M, X);
            for (int e = 0; e < n * n; e++) Y[(size_t)e * P + p0 + q] = X[e];
        }
    }
    for (int e = 0; e < n * n && !bad; e++) {
        cube(N, Y + (size_t)e * P, dy, rt);
        for (int m = 0; m < nd; m++) { C c = Y[(size_t)e * P + ((size_t)md[3 * m] * N + md[3 * m + 1]) * N + md[3 * m + 2]]; inv[e * nd + m] = (C){c.r * s, c.i * s}; }
    }
    free(v); free(Y); free(w);
    return bad;
}

void square(const C *a, C *o) { *o = fused(*a, *a); }
