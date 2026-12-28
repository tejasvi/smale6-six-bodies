/* numbers.c: the numbers of the certificates, every step written out in a fixed order, so that the last digits are the same on every machine.
   For one box of the parameters the program computes, out of the equations of a chart (a list of single operations, made by charts.py):
     - the solution at the centre of the box, by Newton's method in arithmetic of 113 bits, rounded to 80 binary places;
     - the matrix of derivatives there and its inverse Y in double precision, the slopes V of the solution;
     - the slopes of the inverse, from the difference of the matrix at two points beside the centre.
   The radii are not computed; they come from the table.  mad() is the fused multiply-add: a * b + c with one rounding.  Compile WITHOUT contraction of a * b + c:
   cc -O2 -ffp-contract=off -shared -fPIC -o numbers.so numbers.c -lm */
/* NOTICES.  This file was written for these texts, but its operations stand in the order of two free libraries, so that the last digits are theirs:
   OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; lapack/getf2, lapack/getrf, kernel/generic/trsm_kernel, and the kernels Haswell and SkylakeX in kernel/x86_64) for products, elimination and linear systems.
   Changed: plain C for small matrices in place of assembler and of blocks for the cache.
   NumPy (https://github.com/numpy/numpy; numpy/_core/src/npymath/npy_math_complex.h.src, numpy/_core/src/umath/loops.c.src) for the order of the products in a small power and in a division of complex numbers.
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
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
/* a * b + c with one rounding: the processor's instruction, or, on a processor without it, the exact steps (product and sums with their errors, the last but one rounded to odd),
   because the C library's own version for such processors can round a tie to the wrong side */
#if defined(__FMA__) || defined(__aarch64__) || defined(__FP_FAST_FMA)
static inline double mad(double a, double b, double c) { return __builtin_fma(a, b, c); }
#else
static inline double sum2(double a, double b, double *e) { const double s = a + b, t = s - a; *e = (a - (s - t)) + (b - t); return s; }
static inline double mad(double a, double b, double c)
{
    const double p = a * b, ca = 134217729. * a, cb = 134217729. * b, ah = ca - (ca - a), bh = cb - (cb - b), al = a - ah, bl = b - bh;
    if (p == 0 || c == 0 || !(fabs(p) > 0x1p-900) || !(fabs(p) < 0x1p900) || !(fabs(c) > 0x1p-900) || !(fabs(c) < 0x1p900) || !(fabs(a) < 0x1p900) || !(fabs(b) < 0x1p900)) return fma(a, b, c);
    double q = ((ah * bh - p) + ah * bl + al * bh) + al * bl, u, v, w, r;
    const double th = sum2(c, q, &u), vh = sum2(p, th, &v);
    w = sum2(u, v, &r);
    if (r != 0) { union { double d; int64_t i; } k = {w}; if (!(k.i & 1)) k.i += (r > 0) == (w > 0) ? 1 : -1; w = k.d; }
    return vh + w;
}
#endif
typedef struct { double r, i; } C;
/* ------------------------------------------------------------------ complex linear systems, at most 16 rows; matrices by columns with step ld
   f = 1: the products of a sum of two are fused (form 0), f = 0: every product is rounded */
static inline double pm(double a, double b, double c, double d, int f) { return f ? mad(a, b, -(c * d)) : a * b - c * d; }
static inline double pp(double a, double b, double c, double d, int f) { return f ? mad(a, b, c * d) : a * b + c * d; }
static void axpy(int n, C d, const C *x, C *y, int f)
{
    for (int i = 0; i < n; i++) { const double u = pm(d.r, x[i].r, d.i, x[i].i, f), v = pp(d.r, x[i].i, d.i, x[i].r, f); y[i].r += u; y[i].i += v; }
}
static C reciprocal(C z, int f)
{
    double q, d;
    if (fabs(z.r) >= fabs(z.i)) { q = z.i / z.r; d = 1. / (z.r * (f ? mad(q, q, 1.) : 1. + q * q)); return (C){d, -q * d}; }
    q = z.r / z.i; d = 1. / (z.i * (f ? mad(q, q, 1.) : 1. + q * q));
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
                for (int k = j + 1; k < j + g; k++) { const C w = a[i + k * ld]; rr = mad(w.r, x[k].r, rr); ir = mad(w.i, x[k].r, ir); ri = mad(w.r, x[k].i, ri); ii = mad(w.i, x[k].i, ii); }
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
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; pr = mad(-z.i, b[k].i, mad(z.r, b[k].r, pr)); pi = mad(z.r, b[k].i, mad(z.i, b[k].r, pi)); }
        else if (form || M == 4) {
            double rr = 0, ri = 0, ir = 0, ii = 0;
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; rr = mad(z.r, b[k].r, rr); ri = mad(z.r, b[k].i, ri); ir = mad(z.i, b[k].r, ir); ii = mad(z.i, b[k].i, ii); }
            pr = rr - ii; pi = ri + ir;
        } else
            for (int k = 0; k < K; k++) { const C z = a[i + k * ld]; const double t = mad(z.i, b[k].i, -pr), s = mad(z.r, b[k].i, pi); pr = mad(z.r, b[k].r, -t); pi = mad(z.i, b[k].r, s); }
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
/* inverse of a matrix of N rows, stored by rows */
static void inverse(int N, const C *s, C *o, int form)
{
    C a[256], c[16], d[16];
    int piv[16];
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
/* o = A B; A: N x N, B: N x n, stored by rows */
static void product(int N, int n, const C *A, const C *B, C *o, int form)
{
    const int wide = N / 6 * 6 + (N % 6 >= 4 ? 4 : 0);
    C a[256], b[16], c[16];
    for (int k = 0; k < N; k++) for (int j = 0; j < n; j++) a[j + k * n] = B[k * n + j];
    for (int i = 0; i < N; i++) {
        for (int k = 0; k < N; k++) b[k] = A[i * N + k];
        for (int j = 0; j < n; j++) c[j] = (C){0, 0};
        for (int r = 0; r < n;) { const int M = n - r >= 4 ? 4 : n - r >= 2 ? 2 : 1; minus_block(M, N, a + r, n, b, c + r, form, i < wide); r += M; }
        for (int j = 0; j < n; j++) o[i * n + j] = (C){-c[j].r, -c[j].i};
    }
}

/* ------------------------------------------------------------------ the equations of a chart
   One list of operations on a stack gives one after the other: the N equations, the N x N derivatives by the unknowns, the N x 3 derivatives by the parameters.
   0 constant   1 power of a parameter (table)   2 power of an unknown (table)   3 real * real   4 real * complex   5 complex * real   6 complex * complex
   7 sum   8 difference   9 change of sign   10 + kind: power of a sum; kind 0 real, 1 complex, 2 complex in the order of numpy   20 the value is finished */
#if defined(__aarch64__)
typedef long double Q;      /* 113 bits there */
#else
typedef __float128 Q;
#endif
typedef struct { Q r, i; } CQ;
typedef __int128 I;
typedef struct { int n, nk, np, npj, nu, nops, endF, endJ, *pv, *pe, *uv, *ue, *op, *arg; double *k; int top[3]; } Chart;
static int *copy(const int *a, int n) { int *b = malloc((n + 1) * sizeof(int)); memcpy(b, a, n * sizeof(int)); return b; }
void *chart(int n, int nk, const double *k, int np, int npj, const int *pv, const int *pe, int nu, const int *uv, const int *ue, int nops, const int *op, const int *arg, int endF, int endJ)
{
    Chart *h = calloc(1, sizeof *h);
    *h = (Chart){n, nk, np, npj, nu, nops, endF, endJ, copy(pv, np), copy(pe, np), copy(uv, nu), copy(ue, nu), copy(op, nops), copy(arg, nops), malloc((2 * nk + 2) * sizeof(double)), {0, 0, 0}};
    memcpy(h->k, k, 2 * nk * sizeof(double));
    for (int i = 0; i < np; i++) if (pe[i] > h->top[pv[i]]) h->top[pv[i]] = pe[i];
    return h;
}
void end_chart(void *p) { Chart *h = p; free(h->pv); free(h->pe); free(h->uv); free(h->ue); free(h->op); free(h->arg); free(h->k); free(h); }

static inline C times(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline CQ timesq(CQ a, CQ b) { return (CQ){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
/* x to the power e, rounded once.  The library that made the texts gives the neighbour of this number in rare cases; *fix is the list of these cases: at which call, and which side */
typedef struct { const int *at; int n, next, call; } Fix;
static Q powerq(Q x, int e) { Q r = 1, p = x; for (int m = e; m; m >>= 1) { if (m & 1) r *= p; p *= p; } return r; }
static double rounded(Q x, Fix *f)
{
    const double v = (double)x;
    const int c = f->call++;
    if (f->next < f->n && f->at[2 * f->next] == c) return nextafter(v, f->at[2 * f->next++ + 1] > 0 ? INFINITY : -INFINITY);
    return v;
}
static C small_power(C a, int e, int kind)      /* 1: Python's order, 2: numpy's */
{
    if (kind == 2 && e == 1) return a;
    if (kind == 2 && e == 2) return times(a, a);
    if (kind == 2 && e == 3) return times(a, times(a, a));
    C r = {1, 0}, p = a;
    for (int m = 1; e >= m; m <<= 1) { if (e & m) r = times(r, p); p = times(p, p); }
    return r;
}
/* the operations from s to t in double precision; p: three parameters, x: the unknowns */
static void run(const Chart *h, int s, int t, const double *p, const C *x, C *out, Fix *f)
{
    double pw[512];      /* the derivatives by the unknowns, the only part that is run here, need the first npj powers */
    C uw[128], st[64];
    int q = 0;
    for (int i = 0; i < h->npj; i++) pw[i] = h->pe[i] == 1 ? p[h->pv[i]] : rounded(powerq(p[h->pv[i]], h->pe[i]), f);
    for (int i = 0; i < h->nu; i++) uw[i] = small_power(x[h->uv[i]], h->ue[i], 2);
    for (int z = s; z < t; z++) {
        const int a = h->arg[z];
        switch (h->op[z]) {
        case 0: st[q++] = (C){h->k[2 * a], h->k[2 * a + 1]}; break;
        case 1: st[q++] = (C){pw[a], 0}; break;
        case 2: st[q++] = uw[a]; break;
        case 3: q--; st[q - 1].r *= st[q].r; break;
        case 4: q--; st[q - 1] = (C){st[q - 1].r * st[q].r, st[q - 1].r * st[q].i}; break;
        case 5: q--; st[q - 1] = (C){st[q - 1].r * st[q].r, st[q - 1].i * st[q].r}; break;
        case 6: q--; st[q - 1] = times(st[q - 1], st[q]); break;
        case 7: q--; st[q - 1].r += st[q].r; st[q - 1].i += st[q].i; break;
        case 8: q--; st[q - 1].r -= st[q].r; st[q - 1].i -= st[q].i; break;
        case 9: st[q - 1] = (C){-st[q - 1].r, -st[q - 1].i}; break;
        case 10: st[q - 1].r = rounded(powerq(st[q - 1].r, a), f); break;
        case 11: case 12: st[q - 1] = small_power(st[q - 1], a, h->op[z] - 10); break;
        default: *out++ = st[--q];
        }
    }
}
/* the same in arithmetic of 113 bits */
static void runq(const Chart *h, int s, int t, const Q pt[3][512], const CQ *x, CQ *out)
{
    CQ uw[128], st[64];
    int q = 0;
    for (int i = 0; i < h->nu; i++) { CQ r = x[h->uv[i]]; for (int e = 1; e < h->ue[i]; e++) r = timesq(r, x[h->uv[i]]); uw[i] = r; }
    for (int z = s; z < t; z++) {
        const int a = h->arg[z];
        switch (h->op[z]) {
        case 0: st[q++] = (CQ){h->k[2 * a], h->k[2 * a + 1]}; break;
        case 1: st[q++] = (CQ){pt[h->pv[a]][h->pe[a]], 0}; break;
        case 2: st[q++] = uw[a]; break;
        case 3: q--; st[q - 1].r *= st[q].r; break;
        case 4: q--; { const Q v = st[q - 1].r; st[q - 1] = (CQ){v * st[q].r, v * st[q].i}; } break;
        case 5: q--; { const Q v = st[q].r; st[q - 1].r *= v; st[q - 1].i *= v; } break;
        case 6: q--; st[q - 1] = timesq(st[q - 1], st[q]); break;
        case 7: q--; st[q - 1].r += st[q].r; st[q - 1].i += st[q].i; break;
        case 8: q--; st[q - 1].r -= st[q].r; st[q - 1].i -= st[q].i; break;
        case 9: st[q - 1] = (CQ){-st[q - 1].r, -st[q - 1].i}; break;
        case 10: st[q - 1].r = powerq(st[q - 1].r, a); break;
        case 11: case 12: { CQ r = st[q - 1]; const CQ b = r; for (int e = 1; e < a; e++) r = timesq(r, b); st[q - 1] = r; } break;
        default: *out++ = st[--q];
        }
    }
}

/* ------------------------------------------------------------------ whole numbers with 80 binary places */
static I nearest(Q v)      /* v * 2^80 rounded to the nearest whole number, a tie to the even one */
{
    v *= (Q)0x1p80;
    I a = (I)v;      /* towards 0 */
    const Q d = v - (Q)a;
    if (d > (Q)0.5 || (d == (Q)0.5 && (a & 1))) a++;
    else if (d < -(Q)0.5 || (d == -(Q)0.5 && (a & 1))) a--;
    return a;
}
static Q quad(I v) { return (Q)v * (Q)0x1p-80; }

/* One certificate.  form: order of the matrix library (0 with, 1 without AVX-512).  pc: centre of the box; start: solution there, roughly; the result is left in c (2 N numbers), V (2 N x 3),
   Y (2 N x 2 N), Y1 (3 x 2 N x 2 N), all with 80 binary places.  Returns the number of steps of Newton's method, or -1 when it does not converge */
static int certificate(const Chart *h, int form, const I *pc, const CQ *start, I *c, I *V, I *Y, I *Y1, CQ *x, C *dx, Fix *f)
{
    const int N = h->n, D = 2 * N;
    static _Thread_local Q pt[3][512];
    CQ F[16], Jq[256];
    C J[256], Y0[256], P0[48], Jp[256], Jn[256], A[256], B[256], m[256];
    for (int t = 0; t < 3; t++) { const Q v = quad(pc[t]); pt[t][0] = 1; for (int e = 1; e <= h->top[t]; e++) pt[t][e] = pt[t][e - 1] * v; }
    for (int i = 0; i < N; i++) x[i] = start[i];
    int it, last = 0;
    Fix none = {0, 0, 0, 0};
    double p0[3];
    for (int t = 0; t < 3; t++) p0[t] = (double)pc[t] * 0x1p-80;
    for (it = 0; it < 40; it++) {
        if (it < 8) {      /* the matrix in double precision is enough to lead the steps */
            C xd[16];
            for (int i = 0; i < N; i++) xd[i] = (C){(double)x[i].r, (double)x[i].i};
            run(h, h->endF, h->endJ, p0, xd, J, &none);
            inverse(N, J, Y0, 1);
        }
        runq(h, 0, h->endF, (const Q (*)[512])pt, x, F);
        Q big = 0, size = 0;
        for (int i = 0; i < N; i++) {
            CQ s = {0, 0};
            for (int k = 0; k < N; k++) { const CQ y = {Y0[i * N + k].r, Y0[i * N + k].i}, u = timesq(y, F[k]); s.r += u.r; s.i += u.i; }
            x[i].r -= s.r; x[i].i -= s.i;
            const Q a = (s.r < 0 ? -s.r : s.r) + (s.i < 0 ? -s.i : s.i), b = (x[i].r < 0 ? -x[i].r : x[i].r) + (x[i].i < 0 ? -x[i].i : x[i].i);
            if (!(a < (Q)1e6)) return -1;
            if (a > big) big = a;
            if (b > size) size = b;
        }
        if (big < (Q)1e-31 * (1 + size)) { if (last) break; last = 1; }
    }
    if (it == 40) return -1;
    runq(h, h->endF, h->endJ, (const Q (*)[512])pt, x, Jq);
    for (int i = 0; i < N * N; i++) J[i] = (C){(double)Jq[i].r, (double)Jq[i].i};
    runq(h, h->endJ, h->nops, (const Q (*)[512])pt, x, Jq);
    for (int i = 0; i < N * 3; i++) P0[i] = (C){(double)Jq[i].r, (double)Jq[i].i};
    inverse(N, J, Y0, form);
    for (int i = 0; i < N * N; i++) m[i] = (C){-Y0[i].r, -Y0[i].i};
    product(N, 3, m, P0, dx, form);
    for (int i = 0; i < N; i++) { c[i] = nearest(x[i].r); c[N + i] = nearest(x[i].i); for (int t = 0; t < 3; t++) { V[i * 3 + t] = nearest(dx[i * 3 + t].r); V[(N + i) * 3 + t] = nearest(dx[i * 3 + t].i); } }
#define REAL(M, O) for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { const I a = nearest(M[i * N + j].r), b = nearest(M[i * N + j].i); \
        (O)[i * D + j] = a; (O)[(N + i) * D + N + j] = a; (O)[(N + i) * D + j] = b; (O)[i * D + N + j] = -b; }
    REAL(Y0, Y)
    for (int t = 0; t < 3; t++) {
        const double w = fabs(p0[t]), hh = 1e-6 * (w > 1e-3 ? w : 1e-3), scale = 1. / (2 * hh);
        double q[3];
        C y[16];
        for (int s = 0; s < 3; s++) q[s] = s == t ? p0[s] + hh : p0[s];
        for (int i = 0; i < N; i++) y[i] = (C){(double)x[i].r + dx[i * 3 + t].r * hh, (double)x[i].i + dx[i * 3 + t].i * hh};
        run(h, h->endF, h->endJ, q, y, Jp, f);
        q[t] = p0[t] - hh;
        for (int i = 0; i < N; i++) y[i] = (C){(double)x[i].r - dx[i * 3 + t].r * hh, (double)x[i].i - dx[i * 3 + t].i * hh};
        run(h, h->endF, h->endJ, q, y, Jn, f);
        for (int i = 0; i < N * N; i++) A[i] = (C){(Jp[i].r - Jn[i].r) * scale, (Jp[i].i - Jn[i].i) * scale};
        product(N, N, m, A, B, form);
        product(N, N, B, Y0, A, form);
        REAL(A, Y1 + t * D * D)
    }
    return it;
}

/* cnt certificates one after the other, each packed into one whole number and written in hexadecimal digits, one line each.
   state: keeps the last solution from call to call (state_size() bytes).  W: width of a field.  box, radii: whole numbers of 128 bits: 6 a certificate (centre and half widths), 2 N a certificate.
   how, 4 numbers a certificate: 0 = go on from the certificate before along its slopes, else 1 + place in starts (2 N numbers each); order of the matrix library; first and number of its entries in fix.
   Returns the length of the text, or -(g + 1) when certificate g does not come out. */
typedef struct { CQ x[16]; C dx[48]; I pb[3]; } State;
int state_size(void) { return sizeof(State); }
static I whole(const void *p, size_t i) { I v; memcpy(&v, (const char *)p + 16 * i, 16); return v; }
long certificates(void *ch, void *state, int cnt, int W, const void *box, const void *radii, const int *how, const double *starts, const int *fix, char *out)
{
    const Chart *h = ch;
    const int N = h->n, D = 2 * N, nf = 6 + 4 * N + 6 * N + 4 * D * D;
    I *v = malloc(nf * sizeof(I)), b[6];
    unsigned char *bits = malloc((size_t)nf * W / 8 + 64);
    State k;
    CQ s[16];
    char *o = out;
    long bad = 0;
    memcpy(&k, state, sizeof k);
    for (int g = 0; g < cnt; g++) {
        for (int i = 0; i < 6; i++) b[i] = v[i] = whole(box, 6 * (size_t)g + i);
        for (int i = 0; i < D; i++) v[6 + D + i] = whole(radii, (size_t)g * D + i);
        if (how[4 * g]) for (int i = 0; i < N; i++) s[i] = (CQ){starts[(how[4 * g] - 1) * D + i], starts[(how[4 * g] - 1) * D + N + i]};
        else for (int i = 0; i < N; i++) { s[i] = k.x[i]; for (int t = 0; t < 3; t++) { const Q d = quad(b[t] - k.pb[t]); s[i].r += d * k.dx[i * 3 + t].r; s[i].i += d * k.dx[i * 3 + t].i; } }
        Fix f = {fix + 2 * how[4 * g + 2], how[4 * g + 3], 0, 0};
        if (certificate(h, how[4 * g + 1], b, s, v + 6, v + 6 + 2 * D, v + 6 + 5 * D, v + 6 + 5 * D + D * D, k.x, k.dx, &f) < 0) { bad = -(g + 1); break; }
        for (int t = 0; t < 3; t++) k.pb[t] = b[t];
        const size_t bytes = ((size_t)nf * W + 7) / 8;
        memset(bits, 0, bytes + 32);
        for (int i = 0; i < nf; i++) {      /* field i begins at bit i W; the offset 2^(W-1) makes it positive */
            const unsigned __int128 u = (unsigned __int128)(v[i] + ((I)1 << (W - 1)));
            const size_t at = (size_t)i * W;
            unsigned __int128 lo = u << (at & 7), hi = (at & 7) ? u >> (128 - (at & 7)) : 0;
            for (int q = 0; q < 16; q++) bits[at / 8 + q] |= (unsigned char)(lo >> (8 * q));
            bits[at / 8 + 16] |= (unsigned char)hi;
        }
        long top = (long)bytes * 2 - 1;
        while (top > 0 && !((bits[top / 2] >> (4 * (top & 1))) & 15)) top--;
        for (; top >= 0; top--) *o++ = "0123456789abcdef"[(bits[top / 2] >> (4 * (top & 1))) & 15];
        *o++ = '\n';
    }
    if (!bad) memcpy(state, &k, sizeof k);
    free(v); free(bits);
    return bad ? bad : (long)(o - out);
}
