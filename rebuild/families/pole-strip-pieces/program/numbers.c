/* numbers.c: every step in double precision whose last digits would otherwise depend on the processor or on the version of a library, written out in a fixed order.
   The texts were made with a matrix library that has one form for processors with AVX-512 (form 0) and one for processors with AVX2 (form 1); both orders of the operations
   stand here.  mad() is the fused multiply-add: a * b + c with one rounding, the same on every machine.  Compile WITHOUT contraction of a * b + c:
   cc -O3 -ffp-contract=off -march=native -shared -fPIC -o numbers.so numbers.c -lm      (-march=native: speed, not digits)

   product   A B for a real and a complex matrix           newton    Newton's method at many points
   values    equations and their derivatives at many points      inverse   inverses of complex matrices       solution  one real linear system
   times     products number by number

   SOURCES AND NOTICES.  This file was written for these texts; the order of its operations is that of two free libraries (both BSD-3-Clause), so that the last digits are theirs, found by comparing results
   number by number: OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; products, elimination and linear systems, the kernels Haswell and SkylakeX) and NumPy
   (https://github.com/numpy/numpy; products of complex numbers and the absolute value of a complex number).  Changed: plain C for small matrices, no assembler, no blocks for the cache,
   no cases of infinite numbers.  Their notices:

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
#define mad __builtin_fma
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

/* ------------------------------------------------------------------ products
   C = A B, A real (m x k), B complex (k x n), stored by rows.  The sum over the inner index is taken in the pieces cut[0] .. cut[1] .. cut[nc - 1]: inside a piece one
   fused multiply-add after the other, then the pieces are added; so does a matrix library whose block has the length of the pieces */
int product(int m, int k, int n, const double *A, const double *B, int nc, const int *cut, double *out)
{
    double *S = malloc(sizeof(double) * 2 * n);
    if (!S) return 1;
    for (int i = 0; i < m; i++) {
        double *c = out + 2 * (size_t)i * n;
        for (int p = 0; p + 1 < nc; p++) {
            memset(S, 0, sizeof(double) * 2 * n);
            for (int t = cut[p]; t < cut[p + 1]; t++) {
                const double a = A[(size_t)i * k + t], *b = B + 2 * (size_t)t * n;
                for (int j = 0; j < 2 * n; j++) S[j] = mad(a, b[j], S[j]);
            }
            if (p) for (int j = 0; j < 2 * n; j++) c[j] = c[j] + S[j];
            else memcpy(c, S, sizeof(double) * 2 * n);
        }
    }
    free(S);
    return 0;
}

/* ------------------------------------------------------------------ the equations
   a straight-line program over complex numbers at W points side by side; complex product: re = mad(ar, br, -(ai bi)), im = mad(ar, bi, ai br) */
enum { W = 8, VAR = 0, CST = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5, KMUL = 6 };
typedef struct { double r[W], i[W]; } Z;
static inline void cmul(Z *restrict o, const Z *restrict a, const Z *restrict b)
{
    for (int q = 0; q < W; q++) {
        const double x = a->i[q] * b->i[q], y = a->i[q] * b->r[q];
        o->r[q] = mad(a->r[q], b->r[q], -x);
        o->i[q] = mad(a->r[q], b->i[q], y);
    }
}
static inline void cadd(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { o->r[q] = a->r[q] + b->r[q]; o->i[q] = a->i[q] + b->i[q]; } }
static inline void csub(Z *o, const Z *a, const Z *b) { for (int q = 0; q < W; q++) { o->r[q] = a->r[q] - b->r[q]; o->i[q] = a->i[q] - b->i[q]; } }
static inline void cneg(Z *o, const Z *a) { for (int q = 0; q < W; q++) { o->r[q] = -a->r[q]; o->i[q] = -a->i[q]; } }

/* np registers; op, a, b; constants kr + i ki; X: B x N unknowns, P: B x 3 real parameters; out: the registers of the rows; F: B x N values, J: B x N x N derivatives.
   A derivative that is zero for every point is not computed: dep[i] = set of the unknowns on which register i depends */
int values(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int N, int B, const double *X, const double *P, const int *out, double *F, double *J)
{
    uint32_t *dep = malloc(sizeof(uint32_t) * np);
    size_t *at = malloc(sizeof(size_t) * np), n = 0;
    if (!dep || !at) return 2;
    for (int i = 0; i < np; i++) {
        uint32_t d = 0;
        if (op[i] == VAR) d = a[i] < N ? 1u << a[i] : 0;
        else if (op[i] == ADD || op[i] == SUB || op[i] == MUL) d = dep[a[i]] | dep[b[i]];
        else if (op[i] == NEG || op[i] == KMUL) d = dep[a[i]];
        else if (op[i] != CST) return 1;
        dep[i] = d; at[i] = n; n += __builtin_popcount(d);
    }
    Z *v = malloc(sizeof(Z) * np), *g = malloc(sizeof(Z) * (n + 1));
    if (!v || !g) return 2;
#define G(i, k) (g + at[i] + __builtin_popcount(dep[i] & ((1u << (k)) - 1)))
    for (int s = 0; s < B; s += W) {
        const int m = B - s < W ? B - s : W;
        for (int i = 0; i < np; i++) {
            Z *o = v + i, c;
            const Z *x = v + a[i], *y = v + b[i];
            for (int q = 0; q < W; q++) { c.r[q] = kr[i]; c.i[q] = ki[i]; }
            switch (op[i]) {
            case VAR:
                for (int q = 0; q < W; q++) {
                    const size_t t = s + (q < m ? q : 0);
                    if (a[i] < N) { o->r[q] = X[2 * (t * N + a[i])]; o->i[q] = X[2 * (t * N + a[i]) + 1]; } else { o->r[q] = P[3 * t + a[i] - N]; o->i[q] = 0; }
                }
                if (dep[i]) for (int q = 0; q < W; q++) { g[at[i]].r[q] = 1; g[at[i]].i[q] = 0; }
                break;
            case CST: *o = c; break;
            case ADD: cadd(o, x, y); break;
            case SUB: csub(o, x, y); break;
            case MUL: cmul(o, x, y); break;
            case NEG: cneg(o, x); break;
            case KMUL: cmul(o, &c, x); break;
            }
            if (op[i] < ADD) continue;
            for (uint32_t e = dep[i]; e; e &= e - 1) {
                const int k = __builtin_ctz(e), da = dep[a[i]] >> k & 1, db = op[i] <= MUL ? dep[b[i]] >> k & 1 : 0;
                Z *z = G(i, k), p, q;
                switch (op[i]) {
                case ADD: if (da && db) cadd(z, G(a[i], k), G(b[i], k)); else *z = da ? *G(a[i], k) : *G(b[i], k); break;
                case SUB: if (da && db) csub(z, G(a[i], k), G(b[i], k)); else if (da) *z = *G(a[i], k); else cneg(z, G(b[i], k)); break;
                case MUL: if (da) cmul(&p, G(a[i], k), y);
                    if (db) cmul(&q, x, G(b[i], k));
                    if (da && db) cadd(z, &p, &q); else *z = da ? p : q;
                    break;
                case NEG: cneg(z, G(a[i], k)); break;
                case KMUL: cmul(z, &c, G(a[i], k)); break;
                }
            }
        }
        for (int r = 0; r < N; r++) {
            const int o = out[r];
            for (int q = 0; q < m; q++) { double *f = F + 2 * ((size_t)(s + q) * N + r); f[0] = v[o].r[q]; f[1] = v[o].i[q]; }
            for (int k = 0; k < N; k++) {
                const Z *z = dep[o] >> k & 1 ? G(o, k) : 0;
                for (int q = 0; q < m; q++) { double *f = J + 2 * (((size_t)(s + q) * N + r) * N + k); f[0] = z ? z->r[q] : 0; f[1] = z ? z->i[q] : 0; }
            }
        }
    }
    free(dep); free(at); free(v); free(g);
    return 0;
}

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
/* A x = b with one right side: x in place of b */
static void solve_one(int N, const C *A, C *b, int form)
{
    C a[256], d[16];
    int piv[16];
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    factors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) d[i] = reciprocal(a[i + i * N], !form);
    for (int i = 0; i < N; i++) if (piv[i] != i) swap(b + i, b + piv[i]);
    lower(N, a, N, b, form);
    upper(N, a, N, d, b, form);
}
/* numpy's np.abs of a complex array: largest part * sqrt(1 + q * q) with one fused step, q = smaller part / larger part; NOT hypot (that is Python's abs), which differs in the last place for one number in three */
static double size(C z)
{
    const double x = fabs(z.r), y = fabs(z.i), a = x > y ? x : y, q = a > 0 ? (x > y ? y : x) / a : 0;
    return sqrt(mad(q, q, 1.)) * a;
}
/* Newton's method at B points; X: B x N, changed in place; P: B x 3; res: largest value of an equation at each point; J: derivatives at the end.  Returns 0, or 1 when a number is not finite */
int newton(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int N, int B, double *X, const double *P, const int *out, int its, double tol, double *res, double *J, int form)
{
    double *F = malloc(sizeof(double) * 2 * N * B);
    int bad = 0;
    if (!F || N > 16) return 2;
    for (int it = 0; it < its; it++) {
        int small = 1;
        if (values(np, op, a, b, kr, ki, N, B, X, P, out, F, J)) return 2;
        for (int q = 0; q < B; q++) {
            C *f = (C *)F + (size_t)q * N, *x = (C *)X + (size_t)q * N;
            double d = 0, z = 0;
            solve_one(N, (const C *)J + (size_t)q * N * N, f, form);
            for (int i = 0; i < N; i++) {
                x[i].r -= f[i].r; x[i].i -= f[i].i;
                d = fmax(d, size(f[i])); z = fmax(z, size(x[i]));
                if (!isfinite(x[i].r) || !isfinite(x[i].i)) bad = 1;
            }
            if (!(d <= tol * fmax(1., z))) small = 0;
        }
        if (small || bad) break;
    }
    if (values(np, op, a, b, kr, ki, N, B, X, P, out, F, J)) return 2;
    for (int q = 0; q < B; q++) { double r = 0; for (int i = 0; i < N; i++) r = fmax(r, size(((C *)F)[(size_t)q * N + i])); res[q] = r; }
    free(F);
    return bad;
}

/* ------------------------------------------------------------------ one real linear system, at most 32 rows */
static inline double ma(double a, double b, double c, int f) { return f ? mad(a, b, c) : c + a * b; }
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
                if (form) { const double t = mad(r[(j + 2) * ld], x[j + 2], r[j * ld] * x[j]), u = mad(r[(j + 3) * ld], x[j + 3], r[(j + 1) * ld] * x[j + 1]); v = v - (t + u); }
                else v = v - mad(r[(j + 3) * ld], x[j + 3], mad(r[(j + 2) * ld], x[j + 2], mad(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1])));
            if ((n - j) & 2) {
                v = v - (form ? r[j * ld] * x[j] + r[(j + 1) * ld] * x[j + 1] : mad(r[j * ld], x[j], r[(j + 1) * ld] * x[j + 1]));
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
    for (int j = 0; j < mn; j += bl) {                                     /* only form 0 comes here for at most 32 rows */
        const int jb = mn - j < bl ? mn - j : bl, left = m - j - jb;
        const double *l = a + j + j * ld;
        rfactors(m - j, jb, a + j + j * ld, ld, piv + j, form);
        for (int i = j; i < j + jb; i++) piv[i] += j;
        for (int k = j + jb; k < n; k++) {
            double *c = a + k * ld, *d = c + j;
            const int wide = k - j - jb < (n - j - jb) / 12 * 12;
            for (int i = j; i < j + jb; i++) if (piv[i] != i) rswap(c + i, c + piv[i]);
            for (int r = 0, M; r < jb; r += M) {
                for (M = 16; M > jb - r;) M >>= 1;
                for (int i = r; r && i < r + M; i++) { double s = 0; for (int q = 0; q < r; q++) s = mad(l[i + q * ld], d[q], s); d[i] = d[i] - s; }
                for (int i = r; i < r + M; i++) for (int q = i + 1; q < r + M; q++) d[q] = mad(-d[i], l[q + i * ld], d[q]);
            }
            for (int i = j + jb; i < m; i++) {                             /* twelve columns together: a block of four rows has 2 sums side by side, a block of two rows 4 */
                int r = i - j - jb - (left & ~15), step = 1, q = 0;
                double s[4] = {0, 0, 0, 0}, v = 0;
                if (wide && r >= 0) { if (left & 8) r -= 8; if (r >= 0 && left & 4) { if (r < 4) step = 2; r -= 4; } if (step == 1 && r >= 0 && left & 2 && r < 2) step = 4; }
                if (step > 1) { for (; q + step <= jb; q += step) for (int z = 0; z < step; z++) s[z] = mad(a[i + (j + q + z) * ld], d[q + z], s[z]); v = step == 2 ? s[0] + s[1] : (s[0] + s[1]) + (s[2] + s[3]); }
                for (; q < jb; q++) v = mad(a[i + (j + q) * ld], d[q], v);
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
    double a[1024];
    int piv[32];
    if (N > 32) return 1;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) a[i + j * N] = A[i * N + j];
    rfactors(N, N, a, N, piv, form);
    for (int i = 0; i < N; i++) if (piv[i] != i) rswap(b + i, b + piv[i]);
    for (int i = 0; i < N - 1; i++) raxpy(N - i - 1, -b[i], a + i + 1 + i * N, b + i + 1, !form);
    for (int i = N - 1; i >= 0; i--) { b[i] /= a[i + i * N]; raxpy(i, -b[i], a + i * N, b, !form); }
    return 0;
}

/* ------------------------------------------------------------------ products number by number, as numpy forms them for arrays */
void times(int n, const double *a, const double *b, double *o)
{
    for (int i = 0; i < 2 * n; i += 2) {
        const double x = a[i + 1] * b[i + 1], y = a[i + 1] * b[i], r = mad(a[i], b[i], -x), s = mad(a[i], b[i + 1], y);
        o[i] = r; o[i + 1] = s;
    }
}
