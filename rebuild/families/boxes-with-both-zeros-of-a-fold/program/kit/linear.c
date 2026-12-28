/* linear.c: linear systems with one right side (complex and real) and inverses of complex matrices, step by step in the order in which numpy 2.5.3 with its OpenBLAS works them out, so that the last digits do not
   depend on the processor.  form 0 = the order for processors with AVX-512, form 1 = the order for processors with AVX2 only.  Tried against numpy: complex up to 32 rows, real up to 48 rows, no digit different.
   To be compiled with -ffp-contract=off. */
/* NOTICES.  This file was written for these texts, but its operations stand in the order of a free library, so that the last digits are its own: OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; interface/lapack/gesv.c,
   lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64).  Changed: plain C for small matrices in place of assembler and of blocks for the cache.  Its notices:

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
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include "fused_exact.h"
#define fma fused   /* the same on processors with and without the instruction */
typedef struct { double r, i; } C;

/* ------------------------------------------------------------------ complex linear systems, at most 64 rows; matrices by columns with step ld
   f = 1: the products of a sum of two are fused (form 0), f = 0: every product is rounded */
static inline double pm(double a, double b, double c, double d, int f) { return f ? fma(a, b, -(c * d)) : a * b - c * d; }
static inline double pp(double a, double b, double c, double d, int f) { return f ? fma(a, b, c * d) : a * b + c * d; }
static void axpy(int n, C d, const C *x, C *y, int f)
{
    for (int i = 0; i < n; i++) { const double u = pm(d.r, x[i].r, d.i, x[i].i, f), v = pp(d.r, x[i].i, d.i, x[i].r, f); y[i].r += u; y[i].i += v; }
}
static C reciprocal(C z, int f)
{
    double q, d;
    if (fabs(z.r) >= fabs(z.i)) { q = z.i / z.r; d = 1. / (z.r * (f ? fma(q, q, 1.) : 1. + q * q)); return (C){d, -q * d}; }
    q = z.r / z.i; d = 1. / (z.i * (f ? fma(q, q, 1.) : 1. + q * q));
    return (C){q * d, -d};
}
static void swap(C *a, C *b) { const C t = *a; *a = *b; *b = t; }

/* y -= A x; rows in fours: the columns by 4, 2, 1 with four sums side by side */
static void minus_vector(int m, int n, const C *a, int ld, const C *x, C *y, int f)
{
    const int m1 = m - m % 4;
    if (n < 1) return;
    for (int i = 0; i < m; i++) {
        C s = {0, 0};
        if (i < m1)
            for (int j = 0; j < n;) {
                const int g = n - j >= 4 ? 4 : n - j >= 2 ? 2 : 1;
                const C z = a[i + j * ld];
                double rr = z.r * x[j].r, ir = z.i * x[j].r, ri = z.r * x[j].i, ii = z.i * x[j].i;
                for (int k = j + 1; k < j + g; k++) { const C w = a[i + k * ld]; rr = fma(w.r, x[k].r, rr); ir = fma(w.i, x[k].r, ir); ri = fma(w.r, x[k].i, ri); ii = fma(w.i, x[k].i, ii); }
                s.r += rr - ii; s.i += ir + ri; j += g;
            }
        else for (int j = 0; j < n; j++) { const C z = a[i + j * ld]; s.r += pm(z.r, x[j].r, z.i, x[j].i, f); s.i += pp(z.r, x[j].i, z.i, x[j].r, f); }
        y[i].r -= s.r; y[i].i -= s.i;
    }
}
/* c -= sum over k of a(., k) b(k) for a block of M = 4, 2 or 1 rows; wide: one of four and more columns done together */
static void minus_block(int M, int K, const C *a, int ld, const C *b, C *c, int form, int wide)
{
    for (int i = 0; i < M; i++) {
        double pr = 0, pi = 0;
        if (form && M == 4 && wide)
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; pr = fma(-z.i, b[k].i, fma(z.r, b[k].r, pr)); pi = fma(z.r, b[k].i, fma(z.i, b[k].r, pi)); }
        else if (form || M == 4) {
            double rr = 0, ri = 0, ir = 0, ii = 0;
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; rr = fma(z.r, b[k].r, rr); ri = fma(z.r, b[k].i, ri); ir = fma(z.i, b[k].r, ir); ii = fma(z.i, b[k].i, ii); }
            pr = rr - ii; pi = ri + ir;
        } else
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; const double t = fma(z.i, b[k].i, -pr), s = fma(z.r, b[k].i, pi); pr = fma(z.r, b[k].r, -t); pi = fma(z.i, b[k].r, s); }
        c[i].r -= pr; c[i].i -= pi;
    }
}
static void minus_scaled(const C u, const C z, C *c, int f) { const double p = pm(u.r, z.r, u.i, z.i, f), q = pp(u.r, z.i, u.i, z.r, f); c->r -= p; c->i -= q; }

/* elimination with row exchanges, column by column */
static void eliminate(int m, int n, C *a, int ld, int *piv, int form)
{
    for (int j = 0; j < n; j++) {
        C *b = a + j * ld;
        const int len = j < m ? j : m;
        for (int i = 0; i < len; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
        for (int i = 0; i < len - 1; i++) axpy(len - i - 1, (C){-b[i].r, -b[i].i}, a + i + 1 + i * ld, b + i + 1, !form);
        if (j >= m) continue;
        minus_vector(m - j, j, a + j, ld, b, b + j, !form);
        int p = j;
        double best = -1;
        for (int i = j; i < m; i++) { const double q = fabs(b[i].r) + fabs(b[i].i); if (q > best) { best = q; p = i; } }
        piv[j] = p;
        if (b[p].r == 0 && b[p].i == 0) continue;
        const C t = reciprocal(b[p], 0);
        if (p != j) for (int k = 0; k <= j; k++) swap(a + j + k * ld, a + p + k * ld);
        for (int i = j + 1; i < m; i++) { const double u = t.r * b[i].r - t.i * b[i].i, v = t.r * b[i].i + t.i * b[i].r; b[i].r = u; b[i].i = v; }
    }
}
/* one right side under the lower triangle with ones on the diagonal */
static void lower(int m, const C *a, int ld, C *c, int form)
{
    for (int r = 0; r < m;) {
        const int M = m - r >= 4 ? 4 : m - r >= 2 ? 2 : 1;
        if (r) minus_block(M, r, a + r, ld, c, c + r, form, 0);
        for (int i = r; i < r + M; i++) for (int k = i + 1; k < r + M; k++) minus_scaled(c[i], a[k + i * ld], c + k, !form);
        r += M;
    }
}
/* one right side under the upper triangle; d: reciprocals of the diagonal */
static void upper(int m, const C *a, int ld, const C *d, C *c, int form)
{
    int done = m;
    for (int s = 0; done > 0; s++) {
        if ((s == 0 && !(m & 1)) || (s == 1 && !(m & 2))) continue;
        const int M = s == 0 ? 1 : s == 1 ? 2 : 4, r = done - M;
        if (done < m) minus_block(M, m - done, a + r + done * ld, ld, c + done, c + r, form, 0);
        for (int i = done - 1; i >= r; i--) {
            c[i] = (C){pm(d[i].r, c[i].r, d[i].i, c[i].i, !form), pp(d[i].r, c[i].i, d[i].i, c[i].r, !form)};
            for (int k = r; k < i; k++) minus_scaled(c[i], a[k + i * ld], c + k, !form);
        }
        done = r;
    }
}
/* elimination in blocks of columns for ten and more rows */
static void factors(int m, int n, C *a, int ld, int *piv, int form)
{
    const int mn = m < n ? m : n, bl = (mn / 2 + 1) / 2 * 2;
    if (bl <= 4) { eliminate(m, n, a, ld, piv, form); return; }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl, q = n - j - jb, wide = q > 0 ? q / 6 * 6 + (q % 6 >= 4 ? 4 : 0) : 0;
        factors(m - j, jb, a + j + j * ld, ld, piv + j, form);
        for (int i = j; i < j + jb; i++) piv[i] += j;
        for (int k = j + jb; k < n; k++) {
            C *c = a + k * ld;
            for (int i = j; i < j + jb; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
            lower(jb, a + j + j * ld, ld, c + j, form);
            for (int r = j + jb; r < m;) { const int M = m - r >= 4 ? 4 : m - r >= 2 ? 2 : 1; minus_block(M, jb, a + r + j * ld, ld, c + j, c + r, form, k - j - jb < wide); r += M; }
        }
    }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl;
        for (int k = j; k < j + jb; k++) for (int i = j + jb; i < mn; i++) if (piv[i] != i) swap(a + k * ld + i, a + k * ld + piv[i]);
    }
}
/* inverses of cnt matrices of N rows, stored by rows */
int inverse(int cnt, int N, const double *A, double *out, int form)
{
    C a[4096], c[64], d[64];
    int piv[64];
    if (N > 64) return 1;
    for (int q = 0; q < cnt; q++) {
        const C *s = (const C *)A + (size_t)q * N * N;
        C *o = (C *)out + (size_t)q * N * N;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = s[i * N + j];
        factors(N, N, a, N, piv, form);
        for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
        for (int j = 0; j < N; j++) {
            for (int i = 0; i < N; i++) c[i] = (C){i == j, 0};
            for (int i = 0; i < N; i++) if (piv[i] != i) swap(c + i, c + piv[i]);
            lower(N, a, N, c, form);
            upper(N, a, N, d, c, form);
            for (int i = 0; i < N; i++) o[i * N + j] = c[i];
        }
    }
    return 0;
}
/* A x = b with one right side: x in place of b */
void solve_one(int N, const C *A, C *b, int form)
{
    C a[4096], d[64];
    int piv[64];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    factors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
    for (int i = 0; i < N; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
    lower(N, a, N, b, form);
    upper(N, a, N, d, b, form);
}

/* ------------------------------------------------------------------ one real linear system, at most 64 rows */
static inline double ma(double a, double b, double c, int f) { return f ? fma(a, b, c) : c + a * b; }
static void rswap(double *a, double *b) { const double t = *a; *a = *b; *b = t; }
static void rminus_vector(int m, int n, const double *a, int ld, const double *x, double *y, int form)
{
    if (n < 1) return;
    for (int i = 0; i < m; i++) {
        const double *r = a + i;
        if (i < (m & -4)) {
            double v = y[i];
            int j = 0;
            for (; j + 4 <= n; j += 4)
                if (form) { const double t = fma(r[(j + 2) * ld], x[j + 2], r[j * ld] * x[j]), u = fma(r[(j + 3) * ld], x[j + 3], r[(j + 1) * ld] * x[j + 1]); v = v - (t + u); }
                else v = v - fma(r[(j + 3) * ld], x[j + 3], fma(r[(j + 2) * ld], x[j + 2], fma(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1])));
            if ((n - j) & 2) {
                v = v - (form ? r[j * ld] * x[j] + r[(j + 1) * ld] * x[j + 1] : fma(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1]));
                j += 2;
            }
            if ((n - j) & 1) v = v + r[j * ld] * -x[j];
            y[i] = v;
        } else {
            double t = 0;
            for (int j = 0; j < n; j++) t = ma(r[j * ld], x[j], t, !form);
            y[i] = y[i] - t;
        }
    }
}
static double rdot(int n, const double *x, int ld, const double *y, int f)
{
    double t = 0, u = 0;
    int i = 0;
    for (; i < (n & -4); i += 4) { t += pp(y[i], x[i * ld], y[i + 2], x[(i + 2) * ld], f); u += pp(y[i + 1], x[(i + 1) * ld], y[i + 3], x[(i + 3) * ld], f); }
    for (; i < n; i++) t = ma(y[i], x[i * ld], t, f);
    return t + u;
}
static void raxpy(int n, double a, const double *x, double *y, int f) { for (int i = 0; i < n; i++) y[i] = ma(a, x[i], y[i], f || i < (n & -16)); }
static void reliminate(int m, int n, double *a, int ld, int *piv, int form)
{
    for (int j = 0; j < n; j++) {
        double *b = a + j * ld;
        const int len = j < m ? j : m;
        for (int i = 0; i < len; i++) if (piv[i] != i) rswap(b + i, b + piv[i]);
        for (int i = 1; i < len; i++) b[i] -= rdot(i, a + i, ld, b, !form);
        if (j >= m) continue;
        rminus_vector(m - j, j, a + j, ld, b, b + j, form);
        int p = j;
        double best = -1;
        for (int i = j; i < m; i++) if (fabs(b[i]) > best) { best = fabs(b[i]); p = i; }
        piv[j] = p;
        if (b[p] == 0) continue;
        const double t = 1. / b[p];
        if (p != j) for (int k = 0; k <= j; k++) rswap(a + j + k * ld, a + p + k * ld);
        for (int i = j + 1; i < m; i++) b[i] *= t;
    }
}
static void rfactors(int m, int n, double *a, int ld, int *piv, int form)
{
    const int mn = m < n ? m : n, un = form ? 8 : 2, bl = (mn / 2 + un - 1) / un * un;
    if (bl <= un * 2) { reliminate(m, n, a, ld, piv, form); return; }
    for (int j = 0; j < mn; j += bl) {                                     
        const int jb = mn - j < bl ? mn - j : bl, left = m - j - jb;
        const double *l = a + j + j * ld;
        rfactors(m - j, jb, a + j + j * ld, ld, piv + j, form);
        for (int i = j; i < j + jb; i++) piv[i] += j;
        for (int k = j + jb; k < n; k++) {
            double *c = a + k * ld, *d = c + j;
            const int wide = !form && k - j - jb < (n - j - jb) / 12 * 12;
            for (int i = j; i < j + jb; i++) if (piv[i] != i) rswap(c + i, c + piv[i]);
            for (int r = 0, M; r < jb; r += M) {
                for (M = form ? 4 : 16; M > jb - r;) M >>= 1;
                for (int i = r; r && i < r + M; i++) { double s = 0; for (int q = 0; q < r; q++) s = fma(l[i + q * ld], d[q], s); d[i] = d[i] - s; }
                for (int i = r; i < r + M; i++) for (int q = i + 1; q < r + M; q++) d[q] = form ? d[q] - d[i] * l[q + i * ld] : fma(-d[i], l[q + i * ld], d[q]);
            }
            for (int i = j + jb; i < m; i++) {                             /* twelve columns together: a block of four rows has 2 sums side by side, a block of two rows 4 */
                int r = i - j - jb - (left & ~15), step = 1, q = 0;
                double s[4] = {0, 0, 0, 0}, v = 0;
                if (wide && r >= 0) { if (left & 8) r -= 8; if (r >= 0 && left & 4) { if (r < 4) step = 2; r -= 4; } if (step == 1 && r >= 0 && left & 2 && r < 2) step = 4; }
                if (step > 1) { for (; q + step <= jb; q += step) for (int z = 0; z < step; z++) s[z] = fma(a[i + (j + q + z) * ld], d[q + z], s[z]); v = step == 2 ? s[0] + s[1] : (s[0] + s[1]) + (s[2] + s[3]); }
                for (; q < jb; q++) v = fma(a[i + (j + q) * ld], d[q], v);
                c[i] = c[i] - v;
            }
        }
    }
    for (int j = 0; j < mn; j += bl) {
        const int jb = mn - j < bl ? mn - j : bl;
        for (int k = j; k < j + jb; k++) for (int i = j + jb; i < mn; i++) if (piv[i] != i) rswap(a + k * ld + i, a + k * ld + piv[i]);
    }
}
int solution(int N, const double *A, double *b, int form)
{
    double a[4096];
    int piv[64];
    if (N > 64) return 1;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    rfactors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) if (piv[i] != i) rswap(b + i, b + piv[i]);
    for (int i = 0; i < N - 1; i++) raxpy(N - i - 1, -b[i], a + i + 1 + i * N, b + i + 1, !form);
    for (int i = N - 1; i >= 0; i--) { b[i] /= a[i + i * N]; raxpy(i, -b[i], a + i * N, b, !form); }
    return 0;
}
/* cnt complex systems of N rows, matrices by rows; the solutions in place of the right sides */
int solve_many(int cnt, int N, const double *A, double *b, int form)
{
    if (N > 64) return 1;
    for (int q = 0; q < cnt; q++) solve_one(N, (const C *)A + (size_t)q * N * N, (C *)b + (size_t)q * N, form);
    return 0;
}
