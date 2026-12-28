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
/* series.c: the numbers of a record in single steps of double arithmetic, the same digits on every processor.

A record encloses one solution branch z(p) (seven complex unknowns z, three real parameters p) of a polynomial system F(p, z) = 0 over a box with centre pc and half-widths h.
Out of the equations, the box and the root z0 at the centre (14 doubles) follow: the slopes V, the second and third order terms, the approximate inverse Y of dF/dz and its three derivatives (centred differences).
The records were made with matrix routines whose last digits depend on the kind of processor. The two kinds that were used are written out here step by step: sky = 1 as on processors with AVX-512, sky = 0 as on processors with AVX2 only.
fused(a, b, c) = a b + c with one rounding; no other step is fused (compile with -ffp-contract=off). Of the C library only sqrt and rint are used, which are exact by the standard. */
#include <math.h>
#include <stdint.h>
#include <string.h>
#include "fused_exact.h"
#define N 7
#ifndef K
#define K 3        /* number of real parameters */
#endif
#define G (K + N)
#define C 20
typedef struct { double r, i; } cx;

static cx mul(cx a, cx b, int one) {
    if (one) return (cx){fused(a.r, b.r, -(a.i * b.i)), fused(a.r, b.i, a.i * b.r)};
    return (cx){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r};
}
static cx add(cx a, cx b) { return (cx){a.r + b.r, a.i + b.i}; }
static cx sub(cx a, cx b) { return (cx){a.r - b.r, a.i - b.i}; }
static double size(cx a) { return sqrt(a.r * a.r + a.i * a.i); }

/* sum of a[k] b[k], strides sa and sb: form 0 two separate sums, 1 alternating fused steps with b.r first, 2 with b.i first */
static cx dot(const cx *a, int sa, const cx *b, int sb, int n, int form) {
    if (!form) {
        double p = a->r * b->r, q = a->i * b->i, r = a->i * b->r, s = a->r * b->i;
        for (int k = 1; k < n; k++) { a += sa; b += sb; p = fused(a->r, b->r, p); q = fused(a->i, b->i, q); r = fused(a->i, b->r, r); s = fused(a->r, b->i, s); }
        return (cx){p - q, r + s};
    }
    double c = 0, d = 0;
    if (form == 1) {
        for (int k = 0; k < n; k++, a += sa, b += sb) { c = fused(a->i, b->i, -fused(a->r, b->r, -c)); d = fused(a->r, b->i, fused(a->i, b->r, d)); }
        return (cx){-c, d};
    }
    for (int k = 0; k < n; k++, a += sa, b += sb) { c = fused(a->r, b->r, -fused(a->i, b->i, -c)); d = fused(a->i, b->r, fused(a->r, b->i, d)); }
    return (cx){c, d};
}

/* A B for A (N rows, N columns) and B (N rows, m columns), both by rows; sb = length of a row of B in memory */
static void product(const cx A[N][N], const cx *B, int sb, int m, cx *out, int so, int sky) {
    for (int j = 0; j < N;) {
        int g = N - j >= 6 ? 6 : N - j >= 2 ? 2 : 1;
        for (int i = 0; i < m; i++) {
            int four = i < m - m % 4, f = sky ? (four ? 0 : 2) : (four && g >= 4 ? 1 : 0);
            for (int h = j; h < j + g; h++) out[h * so + i] = dot(B + i, sb, A[h], 1, N, f);
        }
        j += g;
    }
}

static cx reciprocal(cx a, int one) {
    double q, d;
    if (fabs(a.r) >= fabs(a.i)) { q = a.i / a.r; d = 1.0 / (a.r * (one ? fused(q, q, 1.0) : 1.0 + q * q)); return (cx){d, -q * d}; }
    q = a.r / a.i; d = 1.0 / (a.i * (one ? fused(q, q, 1.0) : 1.0 + q * q)); return (cx){q * d, -d};
}

/* the factors L and U by columns (A[j] = column j), with the row exchanges */
static void factor(cx A[N][N], int piv[N], int sky) {
    for (int j = 0; j < N; j++) {
        cx *b = A[j], t;
        for (int i = 0; i < j; i++) { t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
        for (int i = 0; i < j; i++) { cx x = {-b[i].r, -b[i].i}; for (int k = i + 1; k < j; k++) b[k] = add(b[k], mul(x, A[i][k], sky)); }
        if (j) for (int k = j; k < N; k++) {
            cx y = {0, 0};
            if (k < N - (N - j) % 4) for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; y = add(y, dot(&A[s][k], N, b + s, 1, g, 0)); s += g; }
            else for (int c = 0; c < j; c++) y = add(y, mul(A[c][k], b[c], sky));
            b[k] = sub(b[k], y);
        }
        int p = j; double m = -1;
        for (int k = j; k < N; k++) { double v = fabs(b[k].r) + fabs(b[k].i); if (v > m) { m = v; p = k; } }
        piv[j] = p;
        if (p != j) for (int c = 0; c <= j; c++) { t = A[c][j]; A[c][j] = A[c][p]; A[c][p] = t; }
        cx q = reciprocal(b[j], 0);
        for (int k = j + 1; k < N; k++) b[k] = mul(q, b[k], 0);
    }
}

/* L y = c, then U x = y, in blocks of 4, 2 and 1 rows; c = the right side with its rows exchanged */
static void back(cx A[N][N], const cx diag[N], cx c[N], int sky) {
    static const int lo[3] = {0, 4, 6}, hi[3] = {4, 6, 7};
    const cx one = {1, 0};
    for (int b = 0; b < 3; b++) {
        if (lo[b]) for (int t = lo[b]; t < hi[b]; t++) c[t] = sub(c[t], dot(&A[0][t], N, c, 1, lo[b], hi[b] - lo[b] == 4 || !sky ? 0 : 2));
        for (int s = lo[b]; s < hi[b]; s++) { cx v = c[s] = mul(one, c[s], sky); for (int t = s + 1; t < hi[b]; t++) c[t] = sub(c[t], mul(v, A[s][t], sky)); }
    }
    for (int b = 2; b >= 0; b--) {
        if (hi[b] < N) for (int t = lo[b]; t < hi[b]; t++) c[t] = sub(c[t], dot(&A[hi[b]][t], N, c + hi[b], 1, N - hi[b], hi[b] - lo[b] == 4 || !sky ? 0 : 2));
        for (int s = hi[b] - 1; s >= lo[b]; s--) { cx v = c[s] = mul(diag[s], c[s], sky); for (int t = lo[b]; t < s; t++) c[t] = sub(c[t], mul(v, A[s][t], sky)); }
    }
}

/* J: N rows of G numbers, the matrix = its last N columns */
static void columns(cx J[N][G], cx A[N][N], cx diag[N], int piv[N], int sky) {
    for (int j = 0; j < N; j++) for (int i = 0; i < N; i++) A[j][i] = J[i][K + j];
    factor(A, piv, sky); for (int j = 0; j < N; j++) diag[j] = reciprocal(A[j][j], sky);
}
static void inverse(cx J[N][G], cx Y[N][N], int sky) {
    cx A[N][N], d[N], c[N], t; int piv[N]; columns(J, A, d, piv, sky);
    for (int j = 0; j < N; j++) {
        for (int i = 0; i < N; i++) c[i] = (cx){i == j, 0};
        for (int i = 0; i < N; i++) { t = c[i]; c[i] = c[piv[i]]; c[piv[i]] = t; }
        back(A, d, c, sky); for (int i = 0; i < N; i++) Y[i][j] = c[i];
    }
}

/* the equations of a chart as a straight list of steps: op 0 constant, 1 variable (0 .. 2 parameters, 3 .. 9 unknowns), 2 sum, 3 difference, 4 product, 5 minus; x, y = steps or the variable; val = the constants */
typedef struct { int n; const int *op, *x, *y; const cx *val; const int *row; const unsigned char *dep; int pairs; const int *I, *J, *S; const int *order; } chart;
#define STEPS 4096

/* F and the slopes (parameters first, then unknowns) at (p, z) */
static void jac(const chart *c, const double p[K], const cx z[N], cx F[N], cx J[N][G]) {
    static _Thread_local cx v[STEPS], g[STEPS][G]; static _Thread_local char has[STEPS];
    for (int n = 0; n < c->n; n++) {
        int a = c->x[n], b = c->y[n]; cx *r = g[n];
        switch (c->op[n]) {
        case 0: v[n] = c->val[n]; has[n] = 0; break;
        case 1: v[n] = a < K ? (cx){p[a], 0} : z[a - K]; memset(r, 0, sizeof g[n]); r[a].r = 1; has[n] = 1; break;
        case 2: v[n] = add(v[a], v[b]); has[n] = has[a] || has[b]; if (has[a] && has[b]) for (int k = 0; k < G; k++) r[k] = add(g[a][k], g[b][k]); else if (has[n]) memcpy(r, g[has[a] ? a : b], sizeof g[n]); break;
        case 3: v[n] = sub(v[a], v[b]); has[n] = has[a] || has[b]; if (has[a] && has[b]) for (int k = 0; k < G; k++) r[k] = sub(g[a][k], g[b][k]); else if (has[a]) memcpy(r, g[a], sizeof g[n]); else if (has[b]) for (int k = 0; k < G; k++) r[k] = (cx){-g[b][k].r, -g[b][k].i}; break;
        case 4: v[n] = mul(v[a], v[b], 0); has[n] = has[a] || has[b];
            if (has[b]) for (int k = 0; k < G; k++) r[k] = mul(v[a], g[b][k], 1);
            if (has[a]) for (int k = 0; k < G; k++) { cx y = mul(v[b], g[a][k], 1); r[k] = has[b] ? add(r[k], y) : y; }
            break;
        default: v[n] = (cx){-v[a].r, -v[a].i}; has[n] = has[a]; if (has[a]) for (int k = 0; k < G; k++) r[k] = (cx){-g[a][k].r, -g[a][k].i};
        }
    }
    for (int i = 0; i < N; i++) { F[i] = v[c->row[i]]; if (has[c->row[i]]) memcpy(J[i], g[c->row[i]], sizeof J[i]); else memset(J[i], 0, sizeof J[i]); }
}

static void newton(const chart *c, const double p[K], cx z[N], int sky) {
    double last = NAN; cx F[N], J[N][G], A[N][N], d[N], b[N], t; int piv[N];
    for (int it = 0; it < 40; it++) {
        jac(c, p, z, F, J); columns(J, A, d, piv, sky);
        for (int i = 0; i < N; i++) b[i] = (cx){-F[i].r, -F[i].i};
        for (int i = 0; i < N; i++) { t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
        back(A, d, b, sky); double s = 0, m = 1; int fin = 1;
        for (int i = 0; i < N; i++) { z[i] = add(z[i], b[i]); fin &= isfinite(z[i].r) && isfinite(z[i].i); double u = size(b[i]), v = size(z[i]); if (u > s) s = u; if (v > m) m = v; }
        if (!fin || s <= 1e-16 * m || (!isnan(last) && s > 0.5 * last && s < 1e-11 * m)) break;
        last = s;
    }
}

/* the solution branch to order three in p - pc, by Newton's method on truncated polynomials of C coefficients */
static void taylor(const chart *c, const double pc[K], const cx z0[N], cx Ji[N][N], cx z[N][C], int sky) {
    static _Thread_local cx R[STEPS][C]; cx M[N][C], D[N][C]; memset(z, 0, N * sizeof z[0]); for (int j = 0; j < N; j++) z[j][0] = z0[j];
    for (int it = 0; it < 5; it++) {
        for (int n = 0; n < c->n; n++) {
            int a = c->x[n], b = c->y[n]; cx *r = R[n]; if (it && !c->dep[n]) continue;
            switch (c->op[n]) {
            case 0: memset(r, 0, sizeof R[n]); r[0] = c->val[n]; break;
            case 1: if (a < K) { memset(r, 0, sizeof R[n]); r[0].r = pc[a]; r[1 + a].r = 1; } else memcpy(r, z[a - K], sizeof R[n]); break;
            case 2: for (int k = 0; k < C; k++) r[k] = add(R[a][k], R[b][k]); break;
            case 3: for (int k = 0; k < C; k++) r[k] = sub(R[a][k], R[b][k]); break;
            case 4: memset(r, 0, sizeof R[n]); for (int q = 0; q < c->pairs; q++) r[c->S[q]] = add(r[c->S[q]], mul(R[a][c->I[q]], R[b][c->J[q]], 1)); break;
            default: for (int k = 0; k < C; k++) r[k] = (cx){-R[a][k].r, -R[a][k].i};
            }
        }
        for (int i = 0; i < N; i++) memcpy(M[i], R[c->row[i]], sizeof M[i]);
        product(Ji, M[0], C, C, D[0], C, sky); for (int j = 0; j < N; j++) for (int k = 0; k < C; k++) z[j][k] = sub(z[j][k], D[j][k]);
    }
}

/* n records of one chart: pc, h (3 doubles each), z0 (7 pairs each); out: T 7 x 20 pairs (value, slopes, second and third order; without third zeros behind the slopes), Y 7 x 7, Y1 3 x 7 x 7 pairs a record, in units of 2^-80, rounded to whole numbers. 0 = done, 1 = too many steps */
int numbers(int steps, const int *op, const int *x, const int *y, const cx *val, const int *row, const unsigned char *dep, int pairs, const int *I, const int *J_, const int *S, const int *order, int n, const double *pc, const double *h, const cx *z0, int third, int sky, cx *T, cx *Y, cx *Y1) {
    chart c = {steps, op, x, y, val, row, dep, pairs, I, J_, S, order}; if (steps > STEPS) return 1;
    for (int q = 0; q < n; q++, pc += K, h += K, z0 += N, T += N * C, Y += N * N, Y1 += K * N * N) {
        cx F[N], J[N][G], Yc[N][N], M[N][N], V[N][K], z[N][C]; jac(&c, pc, z0, F, J); inverse(J, Yc, sky);
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) M[i][j] = (cx){-Yc[i][j].r, -Yc[i][j].i};
        product(M, J[0], G, K, V[0], K, sky);
        for (int t = 0; t < K; t++) {
            double d = h[t] > 0 ? 1e-6 * h[t] : 1e-6, w = 1.0 / (2 * d); cx I2[2][N][N];
            for (int s = 0; s < 2; s++) {
                double p[K]; cx u[N]; for (int k = 0; k < K; k++) p[k] = k == t ? (s ? pc[k] - d : pc[k] + d) : pc[k];
                for (int j = 0; j < N; j++) { cx m = {V[j][t].r * d, V[j][t].i * d}; u[j] = s ? sub(z0[j], m) : add(z0[j], m); }
                newton(&c, p, u, sky); jac(&c, p, u, F, J); inverse(J, I2[s], sky);
            }
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { cx m = sub(I2[0][i][j], I2[1][i][j]); Y1[(t * N + i) * N + j] = (cx){rint(m.r * w * 0x1p80), rint(m.i * w * 0x1p80)}; }
        }
        if (third) { jac(&c, pc, z0, F, J); taylor(&c, pc, z0, Yc, z, sky); }
        for (int j = 0; j < N; j++) {
            for (int k = 0; k < C; k++) { cx m = k == 0 ? z0[j] : k <= K ? V[j][k - 1] : third ? z[j][order[k]] : (cx){0, 0}; T[j * C + k] = (cx){rint(m.r * 0x1p80), rint(m.i * 0x1p80)}; }
            for (int i = 0; i < N; i++) Y[j * N + i] = (cx){rint(Yc[j][i].r * 0x1p80), rint(Yc[j][i].i * 0x1p80)};
        }
    }
    return 0;
}
