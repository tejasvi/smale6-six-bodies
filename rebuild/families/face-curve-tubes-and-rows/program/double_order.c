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
/* double_order.c: the series of a solution and of the inverse of its Jacobian in double precision, every step in one fixed order: the order in which numpy and its matrix library
   did them when the tubes were searched.  So the last digits are the same on every machine, and they are those of the search as far as its numbers still stand in the text.
   The matrix library has one form for processors with AVX-512 (form 0) and one for AVX2 (form 1); both are here.  fma() is the fused multiply-add of the C library: one rounding.
   Compile WITHOUT contraction of a * b + c:   cc -O2 -ffp-contract=off -c double_order.c        (-march=native gives speed, not other digits)
   A system is a straight-line program; registers 0 .. np - 1, op 0 variable (0, 1, 2 parameters, then unknowns), 1 constant, 2 sum, 3 difference, 4 product, 5 negative, 6 times a constant, 7 power. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
typedef struct { double r, i; } C;

/* ------------------------------------------------------------------ complex linear systems, at most 16 rows; matrices by columns with step ld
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
    C a[256], c[16], d[16];
    int piv[16];
    if (N > 16) return 1;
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

enum { VAR = 0, CST = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5, KMUL = 6, POW = 7, GMAX = 8, NM = 165 };

/* monomials in three letters by degree, inside a degree falling; TG[g][i][j] = place of the product, CO[d] = number of monomials up to degree d */
static int MO[NM][3], DEG[NM], CO[GMAX + 1], TG[NM][NM], ready;
static void tables(void)
{
    int n = 0;
    if (ready) return;
    for (int d = 0; d <= GMAX; d++) {
        for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { MO[n][0] = a; MO[n][1] = b; MO[n][2] = d - a - b; DEG[n] = d; n++; }
        CO[d] = n;
    }
    for (int i = 0; i < NM; i++) for (int j = 0; j < NM; j++) {
        const int a = MO[i][0] + MO[j][0], b = MO[i][1] + MO[j][1], d = DEG[i] + DEG[j];
        const int r = d - a;
        TG[i][j] = d > GMAX ? -1 : (d ? CO[d - 1] : 0) + r * (r + 1) / 2 + (r - b);          /* in one step: several threads may be here at once */
    }
    ready = 1;
}
typedef struct { double r[NM], i[NM]; } S;
static inline void cprod(double ar, double ai, double br, double bi, double *r, double *i) { const double x = ai * bi, y = ai * br; *r = fma(ar, br, -x); *i = fma(ar, bi, y); }
static void sconst(S *o, double r, double i, int n) { memset(o->r, 0, sizeof(double) * n); memset(o->i, 0, sizeof(double) * n); o->r[0] = r; o->i[0] = i; }
static void sadd(S *o, const S *a, const S *b, int n) { for (int k = 0; k < n; k++) { o->r[k] = a->r[k] + b->r[k]; o->i[k] = a->i[k] + b->i[k]; } }
static void ssub(S *o, const S *a, const S *b, int n) { for (int k = 0; k < n; k++) { o->r[k] = a->r[k] - b->r[k]; o->i[k] = a->i[k] - b->i[k]; } }
static void sneg(S *o, const S *a, int n) { for (int k = 0; k < n; k++) { o->r[k] = -a->r[k]; o->i[k] = -a->i[k]; } }
/* a series times a number (the series is the first factor) and a number times a series (the number is the first factor) */
static void sscale(S *o, const S *a, double r, double i, int n) { for (int k = 0; k < n; k++) { double x, y; cprod(a->r[k], a->i[k], r, i, &x, &y); o->r[k] = x; o->i[k] = y; } }
/* the product up to degree g: the pairs in the order of the first factor, then of the second, added up one after the other */
static void smul(S *o, const S *a, const S *b, int g)
{
    const int n = CO[g];
    double r[NM], i[NM];
    memset(r, 0, sizeof(double) * n); memset(i, 0, sizeof(double) * n);
    for (int p = 0; p < n; p++) {
        const int m = CO[g - DEG[p]], *t = TG[p];
        const double ar = a->r[p], ai = a->i[p];
        double x[NM], y[NM];
        for (int q = 0; q < m; q++) { const double u = ai * b->i[q], v = ai * b->r[q]; x[q] = fma(ar, b->r[q], -u); y[q] = fma(ar, b->i[q], v); }
        for (int q = 0; q < m; q++) { r[t[q]] += x[q]; i[t[q]] += y[q]; }
    }
    memcpy(o->r, r, sizeof(double) * n); memcpy(o->i, i, sizeof(double) * n);
}
typedef struct { int np; const int *op, *a, *b; const double *kr, *ki; int nu; const int *out; } P;

static void par(S *q, const double *pc, const double *h, int n) { for (int t = 0; t < 3; t++) { sconst(q + t, pc[t], 0, n); if (n > 1) q[t].r[1 + t] = h[t]; } }
/* all registers as series; low[r] = the power before the last one of a register x^m */
static void run(const P *p, const S *par, const S *X, S *V, S *low, int g)
{
    const int n = CO[g];
    for (int r = 0; r < p->np; r++) {
        const int a = p->a[r], b = p->b[r];
        S *o = V + r;
        switch (p->op[r]) {
        case VAR: memcpy(o, a < 3 ? par + a : X + a - 3, sizeof(S)); break;
        case CST: sconst(o, p->kr[r], p->ki[r], n); break;
        case ADD: sadd(o, V + a, V + b, n); break;
        case SUB: ssub(o, V + a, V + b, n); break;
        case MUL: smul(o, V + a, V + b, g); break;
        case NEG: sneg(o, V + a, n); break;
        case KMUL: sscale(o, V + a, p->kr[r], p->ki[r], n); break;
        case POW: { S t = V[a]; for (int k = 0; k < b - 2; k++) smul(&t, &t, V + a, g); if (low) low[r] = t; smul(o, &t, V + a, g); } break;
        }
    }
}
/* value and derivatives at one point; complex products of single numbers are not fused, products of a number and a row of derivatives are */
static void plain(double *o, const double *a, const double *b) { const double r = a[0] * b[0] - a[1] * b[1], i = a[0] * b[1] + a[1] * b[0]; o[0] = r; o[1] = i; }
static void powu(double *o, const double *x, int n)
{
    double r[2] = {1, 0}, q[2] = {x[0], x[1]};
    for (int m = 1; m > 0 && n >= m; m <<= 1) { if (n & m) plain(r, r, q); plain(q, q, q); }
    o[0] = r[0]; o[1] = r[1];
}
static void point(const P *p, const double *arg, double *J)
{
    const int n = p->nu;
    double *v = calloc(p->np * (size_t)(2 + 2 * n), sizeof(double)), *gr = v + 2 * (size_t)p->np;
#define GR(r) (gr + 2 * (size_t)n * (r))
    for (int r = 0; r < p->np; r++) {
        const int a = p->a[r], b = p->b[r];
        double *o = v + 2 * r, *g = GR(r), t[2];
        const double k[2] = {p->kr[r], p->ki[r]}, *x = v + 2 * a, *y = v + 2 * b, *gx = GR(a), *gy = GR(b);
        switch (p->op[r]) {
        case VAR: o[0] = arg[2 * a]; o[1] = arg[2 * a + 1]; if (a >= 3) g[2 * (a - 3)] = 1; break;
        case CST: o[0] = k[0]; o[1] = k[1]; break;
        case ADD: o[0] = x[0] + y[0]; o[1] = x[1] + y[1]; for (int j = 0; j < 2 * n; j++) g[j] = gx[j] + gy[j]; break;
        case SUB: o[0] = x[0] - y[0]; o[1] = x[1] - y[1]; for (int j = 0; j < 2 * n; j++) g[j] = gx[j] - gy[j]; break;
        case MUL: plain(t, x, y);
            for (int j = 0; j < n; j++) { double c, d, e, f; cprod(x[0], x[1], gy[2 * j], gy[2 * j + 1], &c, &d); cprod(y[0], y[1], gx[2 * j], gx[2 * j + 1], &e, &f); g[2 * j] = c + e; g[2 * j + 1] = d + f; }
            o[0] = t[0]; o[1] = t[1]; break;
        case NEG: o[0] = -x[0]; o[1] = -x[1]; for (int j = 0; j < 2 * n; j++) g[j] = -gx[j]; break;
        case KMUL: plain(o, k, x); for (int j = 0; j < n; j++) cprod(k[0], k[1], gx[2 * j], gx[2 * j + 1], g + 2 * j, g + 2 * j + 1); break;
        case POW: { double c[2]; powu(o, x, b); powu(t, x, b - 1); c[0] = b * t[0]; c[1] = b * t[1]; for (int j = 0; j < n; j++) cprod(c[0], c[1], gx[2 * j], gx[2 * j + 1], g + 2 * j, g + 2 * j + 1); } break;
        }
    }
    for (int i = 0; i < n; i++) memcpy(J + 2 * (size_t)n * i, GR(p->out[i]), sizeof(double) * 2 * n);
    free(v);
}

/* X: nu series of degree cd from the start x0 (cd + 3 steps with the inverse at the start); numbers (re, im) by unknown and monomial */
int centre_series(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, const double *x0, int cd, int form, double *X)
{
    const P p = {np, op, a, b, kr, ki, nu, out};
    tables();
    const int n = CO[cd];
    double arg[2 * (3 + 16)], J[512], Y[512];
    S *V = malloc(sizeof(S) * (np + 3 + nu)), *Q = V + np, *Z = Q + 3;
    if (!V || nu > 16 || cd > GMAX) return 1;
    for (int t = 0; t < 3; t++) { arg[2 * t] = pc[t]; arg[2 * t + 1] = 0; }
    memcpy(arg + 6, x0, sizeof(double) * 2 * nu);
    point(&p, arg, J);
    if (inverse(1, nu, J, Y, form)) return 1;
    par(Q, pc, h, n);
    for (int i = 0; i < nu; i++) sconst(Z + i, x0[2 * i], x0[2 * i + 1], n);
    for (int it = 0; it < cd + 3; it++) {
        run(&p, Q, Z, V, 0, cd);
        for (int i = 0; i < nu; i++) {
            double r[NM] = {0}, m[NM] = {0};
            for (int j = 0; j < nu; j++) {
                const double yr = Y[2 * (i * nu + j)], yi = Y[2 * (i * nu + j) + 1];
                const S *f = V + out[j];
                for (int k = 0; k < n; k++) { double u, w; cprod(yr, yi, f->r[k], f->i[k], &u, &w); if (j) { r[k] += u; m[k] += w; } else { r[k] = 0. + u; m[k] = 0. + w; } }
            }
            for (int k = 0; k < n; k++) { Z[i].r[k] -= r[k]; Z[i].i[k] -= m[k]; }
        }
    }
    for (int i = 0; i < nu; i++) for (int k = 0; k < n; k++) { X[2 * (i * n + k)] = Z[i].r[k]; X[2 * (i * n + k) + 1] = Z[i].i[k]; }
    free(V);
    return 0;
}

/* Y: nu x nu series of degree yd, the inverse of the Jacobian along the series X (of degree cd, cut to degree yd), five steps */
int inverse_series(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, const double *X, int cd, int yd, int form, double *Yo, double *M)
{
    const P p = {np, op, a, b, kr, ki, nu, out};
    tables();
    const int n = CO[yd], m = CO[cd], N = nu * nu;
    S *V = malloc(sizeof(S) * (2 * (size_t)np + 3 + nu)), *low = V + np, *Q = low + np, *Z = Q + 3, *D = malloc(sizeof(S) * (size_t)np * nu), *J = malloc(sizeof(S) * N * 4), *Y = J + N, *JY = Y + N, *Yn = JY + N, t, u;
    char *has = calloc((size_t)np * nu, 1);
    double J0[512], Y0[512];
    if (!V || !D || !J || !has || nu > 16) return 1;
    par(Q, pc, h, n);
    for (int i = 0; i < nu; i++) for (int k = 0; k < n; k++) { const int q = k < m ? 2 * (i * m + k) : -1; Z[i].r[k] = q < 0 ? 0 : X[q]; Z[i].i[k] = q < 0 ? 0 : X[q + 1]; }
    run(&p, Q, Z, V, low, yd);
    for (int r = 0; r < np; r++) {
        const int c = a[r], d = b[r];
        if (op[r] == POW) sscale(&u, low + r, b[r], 0, n);
        for (int j = 0; j < nu; j++) {
            S *o = D + (size_t)r * nu + j;
            const S *x = D + (size_t)c * nu + j, *y = D + (size_t)d * nu + j;
            const int hx = op[r] >= ADD && has[(size_t)c * nu + j], hy = op[r] >= ADD && op[r] <= MUL && has[(size_t)d * nu + j];
            char *w = has + (size_t)r * nu + j;
            switch (op[r]) {
            case VAR: if (c - 3 == j) { sconst(o, 1, 0, n); *w = 1; } break;
            case CST: break;
            case ADD: if (hx && hy) sadd(o, x, y, n); else if (hx || hy) *o = hx ? *x : *y; *w = hx || hy; break;
            case SUB: if (hx && hy) ssub(o, x, y, n); else if (hx) *o = *x; else if (hy) sneg(o, y, n); *w = hx || hy; break;
            case MUL: if (hy) smul(o, V + c, y, yd); if (hx) { smul(&t, x, V + d, yd); if (hy) sadd(o, o, &t, n); else *o = t; } *w = hx || hy; break;
            case NEG: if (hx) { sneg(o, x, n); *w = 1; } break;
            case KMUL: if (hx) { sscale(o, x, kr[r], ki[r], n); *w = 1; } break;
            case POW: if (hx) { smul(o, &u, x, yd); *w = 1; } break;
            }
        }
    }
    for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) { S *o = J + i * nu + j; if (has[(size_t)out[i] * nu + j]) *o = D[(size_t)out[i] * nu + j]; else sconst(o, 0, 0, n); J0[2 * (i * nu + j)] = o->r[0]; J0[2 * (i * nu + j) + 1] = o->i[0]; }
    if (inverse(1, nu, J0, Y0, form)) return 1;
    for (int q = 0; q < N; q++) sconst(Y + q, Y0[2 * q], Y0[2 * q + 1], n);
    for (int it = 0; it < 5; it++) {
        for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) {
            S *o = JY + i * nu + j, c;
            sconst(o, 0, 0, n);
            for (int l = 0; l < nu; l++) { smul(&t, J + i * nu + l, Y + l * nu + j, yd); sadd(o, o, &t, n); }
            sconst(&c, i == j ? 2. : 0., 0, n); ssub(o, &c, o, n);
        }
        for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) {
            S *o = Yn + i * nu + j;
            sconst(o, 0, 0, n);
            for (int l = 0; l < nu; l++) { smul(&t, Y + i * nu + l, JY + l * nu + j, yd); sadd(o, o, &t, n); }
        }
        memcpy(Y, Yn, sizeof(S) * N);
    }
    for (int q = 0; q < N; q++) for (int k = 0; k < n; k++) { Yo[2 * (q * n + k)] = Y[q].r[k]; Yo[2 * (q * n + k) + 1] = Y[q].i[k]; }
    if (M) for (int i = 0; i < nu; i++) for (int j = 0; j < nu; j++) {          /* sizes that were added up in J Y: the rounding errors of Y go with them */
        double *o = M + (size_t)(i * nu + j) * n;
        for (int k = 0; k < n; k++) o[k] = 0;
        for (int l = 0; l < nu; l++) { const S *x = J + i * nu + l, *y = Y + l * nu + j; for (int e = 0; e < n; e++) { const double f = fabs(x->r[e]) + fabs(x->i[e]); if (f > 0) for (int q = 0; q < CO[yd - DEG[e]]; q++) o[TG[e][q]] += f * (fabs(y->r[q]) + fabs(y->i[q])); } }
    }
    free(V); free(D); free(J); free(has);
    return 0;
}

/* the sums of the absolute values that are added up in the equations along the series X (nu x monomials up to degree cd): the rounding errors of X go with them */
int output_sizes(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, const double *X, int cd, double *M)
{
    tables();
    const int n = CO[cd];
    double *V = calloc((size_t)np * NM, sizeof(double));
    if (!V) return 1;
    for (int r = 0; r < np; r++) {
        double *o = V + (size_t)r * NM, t[NM], w[NM];
        const double *x = V + (size_t)a[r] * NM, *y = V + (size_t)b[r] * NM, c = fabs(kr[r]) + fabs(ki[r]);
        switch (op[r]) {
        case VAR: if (a[r] < 3) { o[0] = fabs(pc[a[r]]); if (n > 1) o[1 + a[r]] = fabs(h[a[r]]); } else for (int k = 0; k < n; k++) o[k] = fabs(X[2 * ((a[r] - 3) * n + k)]) + fabs(X[2 * ((a[r] - 3) * n + k) + 1]); break;
        case CST: o[0] = c; break;
        case ADD: case SUB: for (int k = 0; k < n; k++) o[k] = x[k] + y[k]; break;
        case NEG: memcpy(o, x, sizeof(double) * n); break;
        case KMUL: for (int k = 0; k < n; k++) o[k] = c * x[k]; break;
        case MUL: for (int e = 0; e < n; e++) if (x[e] > 0) for (int q = 0; q < CO[cd - DEG[e]]; q++) o[TG[e][q]] += x[e] * y[q]; break;
        case POW: memcpy(t, x, sizeof(double) * n); for (int z = 1; z < b[r]; z++) { memset(w, 0, sizeof(double) * n); for (int e = 0; e < n; e++) if (t[e] > 0) for (int q = 0; q < CO[cd - DEG[e]]; q++) w[TG[e][q]] += t[e] * x[q]; memcpy(t, w, sizeof(double) * n); } memcpy(o, t, sizeof(double) * n); break;
        }
    }
    for (int i = 0; i < nu; i++) memcpy(M + (size_t)i * n, V + (size_t)out[i] * NM, sizeof(double) * n);
    free(V);
    return 0;
}
