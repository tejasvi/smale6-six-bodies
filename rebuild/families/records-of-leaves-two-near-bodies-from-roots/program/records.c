/* records.c: the numbers of a record out of its box and the solution at the centre, in single steps of double arithmetic: the same digits on every processor.

   A record encloses one solution z(p) (n = 7 or 8 complex unknowns, k = 2 or 3 real parameters) of a polynomial system F(p, z) = 0 over a box with centre pc.
   Out of the equations, pc and the solution z0 at pc follow
      Y    the inverse of the matrix dF/dz at (pc, z0),
      V    the slopes dz/dp = -Y dF/dp,
      Y1   the derivative of the inverse in every parameter, by centred differences: Newton's method leads the solution to the two points pc +- d.
   Each number is multiplied by 2^80 and rounded to a whole number; complex matrices are written as real ones of twice the size.

   The records were made with a matrix library whose last digits depend on the kind of processor. Both kinds that occur are written out: sky = 1 as with AVX-512,
   sky = 0 with AVX2 only. fma(a, b, c) = a b + c with one rounding; no other step is fused:   cc -O2 -ffp-contract=off -shared -fPIC -o records.so records.c -lm

   The equations come as a list of steps: op 0 a constant, 1 a variable (unknowns first, then parameters), 2 sum, 3 difference, 4 product, 5 minus, 6 power of a complex
   number, 7 power of a real one; for the charts of the corner leaves (names with K) the derivatives stand in the list too.

   SOURCES AND NOTICES.  The order of the operations in small matrices is that of two free libraries (both BSD-3-Clause), so that the last digits are theirs, found by
   comparing results number by number: OpenBLAS 0.3 (https://github.com/OpenMathLib/OpenBLAS; products, elimination and linear systems, the kernels Haswell and SkylakeX) and NumPy
   (https://github.com/numpy/numpy; quotients and powers of complex numbers).  Changed: plain C for small matrices, no assembler, no blocks for the cache, no cases of infinite numbers.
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
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { double r, i; } C;
#define MAXN 8
#define MAXK 3
#define MAXG (MAXN + MAXK)

/* ---- small matrices ----------------------------------------------------------------------------------------------------------------------------------------- */
static inline C mul(C a, C b, int sky) { C z; if (sky) { z.r = fma(a.r, b.r, -(a.i * b.i)); z.i = fma(a.r, b.i, a.i * b.r); } else { z.r = a.r * b.r - a.i * b.i; z.i = a.r * b.i + a.i * b.r; } return z; }
static inline C rec(C a, int sky) { C z; double q, d; if (fabs(a.r) >= fabs(a.i)) { q = a.i / a.r; d = 1.0 / (a.r * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = d; z.i = -q * d; } else { q = a.r / a.i; d = 1.0 / (a.i * (sky ? fma(q, q, 1.0) : 1.0 + q * q)); z.r = q * d; z.i = -d; } return z; }
static inline C dot(int k, const C *a, int sa, const C *b, int form) { C z; if (form == 0) { double p = a[0].r * b[0].r, q = a[0].i * b[0].i, r = a[0].i * b[0].r, s = a[0].r * b[0].i;
    for (int t = 1; t < k; t++) { C x = a[t * sa], y = b[t]; p = fma(x.r, y.r, p); q = fma(x.i, y.i, q); r = fma(x.i, y.r, r); s = fma(x.r, y.i, s); } z.r = p - q; z.i = r + s; return z; }
  double c = 0, d = 0; if (form == 1) { for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.i, y.i, -fma(x.r, y.r, -c)); d = fma(x.r, y.i, fma(x.i, y.r, d)); } z.r = -c; z.i = d; return z; }
  for (int t = 0; t < k; t++) { C x = a[t * sa], y = b[t]; c = fma(x.r, y.r, -fma(x.i, y.i, -c)); d = fma(x.i, y.r, fma(x.r, y.i, d)); } z.r = c; z.i = d; return z; }
/* LU with row exchanges, column by column, of m rows and n <= m columns; A by columns with step ld (A[c * ld + r]) */
static void zpanel(int m, int n, C *A, int ld, int *piv, int sky) {
  for (int j = 0; j < n; j++) { C *b = A + j * ld;
    for (int i = 0; i < j; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; }
    for (int i = 0; i < j; i++) { C x = { -b[i].r, -b[i].i }; for (int t = i + 1; t < j; t++) { C u = mul(x, A[i * ld + t], sky); b[t].r += u.r; b[t].i += u.i; } }
    if (j) { int q = m - j; for (int t = j; t < m; t++) { double yr = 0, yi = 0; if (t < m - q % 4) { for (int s = 0; s < j;) { int g = j - s >= 4 ? 4 : j - s >= 2 ? 2 : 1; C u = dot(g, A + s * ld + t, ld, b + s, 0); yr += u.r; yi += u.i; s += g; } }
        else for (int c = 0; c < j; c++) { C u = mul(A[c * ld + t], b[c], sky); yr += u.r; yi += u.i; }
        b[t].r -= yr; b[t].i -= yi; } }
    int p = j; double g = -1; for (int t = j; t < m; t++) { double v = fabs(b[t].r) + fabs(b[t].i); if (v > g) { g = v; p = t; } }
    piv[j] = p; if (p != j) for (int c = 0; c <= j; c++) { C t = A[c * ld + j]; A[c * ld + j] = A[c * ld + p]; A[c * ld + p] = t; }
    C q = rec(b[j], 0); for (int t = j + 1; t < m; t++) b[t] = mul(q, b[t], 0); } }
/* L y = c with ones on the diagonal, in blocks of 4, 2, 1 rows */
static void zlow(int h, const C *L, int ld, C *c, int sky) { C one = { 1, 0 };
  for (int lo = 0; lo < h;) { int g = h - lo >= 4 ? 4 : h - lo >= 2 ? 2 : 1, f = (g == 4 || !sky) ? 0 : 2; if (lo) for (int t = lo; t < lo + g; t++) { C u = dot(lo, L + t, ld, c, f); c[t].r -= u.r; c[t].i -= u.i; }
    for (int s = lo; s < lo + g; s++) { C v = mul(one, c[s], sky); c[s] = v; for (int t = s + 1; t < lo + g; t++) { C u = mul(v, L[s * ld + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } lo += g; } }
/* LU with row exchanges of the whole matrix: from 10 rows on in two blocks */
static void zlu(int n, C *A, int *piv, int sky) {
  if (n <= 9) { zpanel(n, n, A, n, piv, sky); return; }
  int h = (n / 2 + 1) / 2 * 2; zpanel(n, h, A, n, piv, sky);
  for (int c = h; c < n; c++) { C *b = A + c * n; for (int i = 0; i < h; i++) { C t = b[i]; b[i] = b[piv[i]]; b[piv[i]] = t; } zlow(h, A, n, b, sky);
    for (int t = h; t < n;) { int g = n - t >= 4 ? 4 : n - t >= 2 ? 2 : 1, single = c == n - 1 && (n - h) % 2, f = sky ? (g == 4 ? 0 : 2) : (g == 4 && !single ? 1 : 0);
      for (int s = t; s < t + g; s++) { C u = dot(h, A + s, n, b, f); b[s].r -= u.r; b[s].i -= u.i; } t += g; } }
  zpanel(n - h, n - h, A + h * n + h, n, piv + h, sky); for (int i = h; i < n; i++) { piv[i] += h; if (piv[i] != i) for (int c = 0; c < h; c++) { C t = A[c * n + i]; A[c * n + i] = A[c * n + piv[i]]; A[c * n + piv[i]] = t; } } }
/* the inverse of the n x n matrix M, by rows */
static void zinv(int B, int n, const C *M, C *X, int sky) {
  for (int e = 0; e < B; e++, M += n * n, X += n * n) { C A[MAXN * MAXN], Y[MAXN * MAXN], diag[MAXN]; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zlu(n, A, piv, sky); for (int j = 0; j < n; j++) for (int i = 0; i < n; i++) { Y[j * n + i].r = i == j; Y[j * n + i].i = 0; }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { C t = Y[j * n + i]; Y[j * n + i] = Y[j * n + piv[i]]; Y[j * n + piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int j = 0; j < n; j++) { C *c = Y + j * n, one = { 1, 0 };
      for (int k = 0; k < nb; k++) { int f = (hi[k] - lo[k] == 4 || !sky) ? 0 : 2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
        for (int s = lo[k]; s < hi[k]; s++) { C v = mul(one, c[s], sky); c[s] = v; for (int t = s + 1; t < hi[k]; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
      for (int k = nb - 1; k >= 0; k--) { int f = (hi[k] - lo[k] == 4 || !sky) ? 0 : 2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
        for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = mul(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } }
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) X[i * n + j] = Y[j * n + i]; } }

/* one right side, in blocks of rows as the columns of the inverse */
static void zsolve(int B, int n, const C *M, const C *b, C *x, int sky) { int f4 = 0, f2 = sky ? 2 : 0;
  for (int e = 0; e < B; e++, M += n * n, b += n, x += n) { C A[MAXN * MAXN], diag[MAXN], *c = x; int piv[MAXN], lo[MAXN], hi[MAXN], nb = 0; for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) A[j * n + i] = M[i * n + j];
    zlu(n, A, piv, sky); memcpy(x, b, sizeof(C) * n); for (int i = 0; i < n; i++) { C t = x[i]; x[i] = x[piv[i]]; x[piv[i]] = t; }
    for (int j = 0; j < n; j++) diag[j] = rec(A[j * n + j], sky); for (int i = 0; i < n;) { int g = n - i >= 4 ? 4 : n - i >= 2 ? 2 : 1; lo[nb] = i; hi[nb++] = i + g; i += g; }
    for (int k = 0; k < nb; k++) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (lo[k]) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(lo[k], A + t, n, c, f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = lo[k]; s < hi[k]; s++) { C v = c[s]; for (int t = s + 1; t < hi[k]; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } }
    for (int k = nb - 1; k >= 0; k--) { int f = hi[k] - lo[k] == 4 ? f4 : f2; if (hi[k] < n) for (int t = lo[k]; t < hi[k]; t++) { C u = dot(n - hi[k], A + hi[k] * n + t, n, c + hi[k], f); c[t].r -= u.r; c[t].i -= u.i; }
      for (int s = hi[k] - 1; s >= lo[k]; s--) { C v = mul(diag[s], c[s], sky); c[s] = v; for (int t = lo[k]; t < s; t++) { C u = mul(v, A[s * n + t], sky); c[t].r -= u.r; c[t].i -= u.i; } } } } }
/* A B for A (n x n) and B (n x m), both by rows */
static void product(int n, const C *A, const C *B, int m, C *out, int sky) {
  for (int j = 0; j < n;) { int g = n - j >= 6 ? 6 : n - j >= 2 ? 2 : 1;
    for (int i = 0; i < m; i++) { int four = i < m - m % 4, f = sky ? (four ? 0 : 2) : (four && g >= 4 ? 1 : 0); for (int h = j; h < j + g; h++) out[h * m + i] = dot(n, B + i, m, A + h * n, f); }
    j += g; } }

/* ---- the equations ------------------------------------------------------------------------------------------------------------------------------------------ */
typedef struct { int steps, n, k, all; const int *op, *row; } Chart;          /* op: steps times three numbers; row: the steps that are the equations (all = 1: behind them the derivatives) */
static inline C times(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C plus(C a, C b) { return (C){a.r + b.r, a.i + b.i}; }
static inline C minus(C a, C b) { return (C){a.r - b.r, a.i - b.i}; }

/* a^m as numpy takes it: complex numbers by repeated squares, real ones by the C library */
static C power(C a, int m) {
  if (m == 1) return a;
  if (m == 2) return times(a, a);
  if (m == 3) return times(a, times(a, a));
  C r = {1, 0}, p = a; for (int bit = 1;;) { if (m & bit) r = times(r, p); bit <<= 1; if (m < bit) return r; p = times(p, p); } }

/* F(p, z), J = dF/dz (n x n), P = dF/dp (n x k), all by rows; along with every step its derivatives in all variables are led */
static void equations(const Chart *c, const C *z, const double *p, C *F, C *J, C *P) {
  int n = c->n, G = n + c->k; static _Thread_local C *v, *g; static _Thread_local char *has; static _Thread_local int room;
  if (room < c->steps) { room = c->steps; free(v); free(g); free(has); v = malloc(room * sizeof(C)); g = malloc((size_t)room * MAXG * sizeof(C)); has = malloc(room); if (!v || !g || !has) exit(9); }
  if (c->all) {                                                               /* a chart whose derivatives are written out: single numbers */
    for (int t = 0; t < c->steps; t++) { int o = c->op[3 * t], a = c->op[3 * t + 1], b = c->op[3 * t + 2];
      v[t] = o == 0 ? (C){a, 0} : o == 1 ? (a < n ? z[a] : (C){p[a - n], 0}) : o == 2 ? plus(v[a], v[b]) : o == 3 ? minus(v[a], v[b]) : o == 4 ? times(v[a], v[b]) : o == 5 ? (C){-v[a].r, -v[a].i}
           : o == 6 ? power(v[a], b) : (C){pow(v[a].r, b), 0}; }
    for (int i = 0; i < n; i++) F[i] = v[c->row[i]];
    for (int i = 0; i < n * n; i++) J[i] = v[c->row[n + i]];
    for (int i = 0; i < n * c->k; i++) P[i] = v[c->row[n + n * n + i]];
    return; }
  for (int t = 0; t < c->steps; t++) { int o = c->op[3 * t], a = c->op[3 * t + 1], b = c->op[3 * t + 2]; C *w = g + (size_t)t * MAXG, *x = g + (size_t)a * MAXG, *y = g + (size_t)b * MAXG;
    switch (o) {
    case 0: v[t] = (C){a, 0}; has[t] = 0; break;
    case 1: v[t] = a < n ? z[a] : (C){p[a - n], 0}; has[t] = 1; memset(w, 0, G * sizeof(C)); w[a].r = 1; break;
    case 2: v[t] = plus(v[a], v[b]); has[t] = has[a] | has[b]; if (has[a] && has[b]) for (int s = 0; s < G; s++) w[s] = plus(x[s], y[s]); else if (has[t]) memcpy(w, has[a] ? x : y, G * sizeof(C)); break;
    case 3: v[t] = minus(v[a], v[b]); has[t] = has[a] | has[b];
      if (has[a] && has[b]) for (int s = 0; s < G; s++) w[s] = minus(x[s], y[s]); else if (has[a]) memcpy(w, x, G * sizeof(C)); else if (has[b]) for (int s = 0; s < G; s++) w[s] = (C){-y[s].r, -y[s].i}; break;
    case 4: v[t] = times(v[a], v[b]); has[t] = has[a] | has[b];
      if (has[a]) for (int s = 0; s < G; s++) w[s] = times(x[s], v[b]);
      if (has[b]) for (int s = 0; s < G; s++) { C q = times(v[a], y[s]); w[s] = has[a] ? plus(w[s], q) : q; } break;
    default: v[t] = (C){-v[a].r, -v[a].i}; has[t] = has[a]; if (has[a]) for (int s = 0; s < G; s++) w[s] = (C){-x[s].r, -x[s].i}; } }
  for (int i = 0; i < n; i++) { int t = c->row[i]; const C *w = g + (size_t)t * MAXG, zero = {0, 0}; F[i] = v[t]; for (int j = 0; j < n; j++) J[i * n + j] = has[t] ? w[j] : zero; for (int s = 0; s < c->k; s++) P[i * c->k + s] = has[t] ? w[n + s] : zero; } }

static void newton(const Chart *c, C *z, const double *p, int sky) {
  int n = c->n; C F[MAXN], J[MAXN * MAXN], P[MAXN * MAXK], d[MAXN];
  for (int it = 0; it < 40; it++) { double most = 0, size = 0; equations(c, z, p, F, J, P); for (int i = 0; i < n; i++) F[i] = (C){-F[i].r, -F[i].i};
    zsolve(1, n, J, F, d, sky); for (int i = 0; i < n; i++) { z[i] = plus(z[i], d[i]); most = fmax(most, sqrt(d[i].r * d[i].r + d[i].i * d[i].i)); size = fmax(size, sqrt(z[i].r * z[i].r + z[i].i * z[i].i)); }
    if (most < 1e-15 * fmax(1.0, size)) return; } }

/* ---- the record --------------------------------------------------------------------------------------------------------------------------------------------- */
typedef __int128 whole;
static char *say(char *at, const char *s) { size_t z = strlen(s); memcpy(at, s, z + 1); return at + z; }
static char *number(char *at, whole a) {
  char t[48]; int q = 47, neg = a < 0; t[47] = 0; if (neg) a = -a - 1;
  unsigned __int128 u = (unsigned __int128)a; do t[--q] = (char)('0' + (int)(u % 10)); while (u /= 10);
  return say(say(at, neg ? ".negSucc " : ".ofNat "), t + q); }
static char *wide(char *at, int n, const whole *M) {                          /* a complex matrix as a real one */
  at = say(at, "[");
  for (int a = 0; a < 2 * n; a++) { at = say(at, a ? ", [" : "[");
    for (int b = 0; b < 2 * n; b++) { const whole *m = M + 2 * ((a % n) * n + b % n); if (b) at = say(at, ", "); at = number(at, a < n ? (b < n ? m[0] : -m[1]) : (b < n ? m[1] : m[0])); }
    at = say(at, "]"); }
  return say(at, "]"); }
static int bad;
static whole round80(double x) { double y = rint(x * 0x1p80); if (!(fabs(y) < 0x1p120)) { bad = 1; y = 0; } return (whole)y; }

/* step: the length d of the difference is 1e-7 max(1, |pc|) for step = 0, 1e-6 for step = 1, 1e-7 max(1e-4, |pc|) for step = 2.
   fix: how many numbers are corrected, their places, and by how many units of the last place: a solution with very small parts has lost low bits in the text, and then some last digits do
   not follow. V, Y, Y1: the three lists as they are printed */
int record(int steps, int n, int k, int all, const int *op, const int *row, int step, int sky, const double *root, const double *pc, const long long *fix, char *V, char *Y, char *Y1) {
  Chart c = {steps, n, k, all, op, row}; const C *z0 = (const C *)root; C F[MAXN], J[MAXN * MAXN], P[MAXN * MAXK], I[MAXN * MAXN], M[MAXN * MAXN], S[MAXN * MAXK];
  whole N[2 * MAXN * MAXK + 2 * MAXN * MAXN * (1 + MAXK)], *v = N, *y = N + 2 * n * k, *w = y + 2 * n * n; bad = 0;
  equations(&c, z0, pc, F, J, P); zinv(1, n, J, I, sky); for (int i = 0; i < n * n; i++) { M[i] = (C){-I[i].r, -I[i].i}; y[2 * i] = round80(I[i].r); y[2 * i + 1] = round80(I[i].i); }
  product(n, M, P, k, S, sky); for (int i = 0; i < n * k; i++) { v[i] = round80(S[i].r); v[n * k + i] = round80(S[i].i); }
  for (int s = 0; s < k; s++) {
    double d = step == 1 ? 1e-6 : 1e-7 * fmax(step ? 1e-4 : 1.0, fabs(pc[s])), p[MAXK], q = 1.0 / (2 * d); C z[MAXN], A[2][MAXN * MAXN];
    for (int e = 0; e < 2; e++) {
      for (int t = 0; t < k; t++) p[t] = t == s ? (e ? pc[t] - d : pc[t] + d) : pc[t];
      for (int i = 0; i < n; i++) { C m = S[i * k + s]; m = (C){m.r * d, m.i * d}; z[i] = e ? minus(z0[i], m) : plus(z0[i], m); }
      newton(&c, z, p, sky); equations(&c, z, p, F, J, P); zinv(1, n, J, A[e], sky); }
    for (int i = 0; i < n * n; i++) { C m = minus(A[0][i], A[1][i]); w[2 * (s * n * n + i)] = round80(m.r * q); w[2 * (s * n * n + i) + 1] = round80(m.i * q); } }
  for (int i = 0; i < fix[0]; i++) { whole *a = N + fix[1 + i], b = *a < 0 ? -*a : *a, u = 1; if (b) b--; while (b >> 53) { b >>= 1; u <<= 1; } *a += fix[1 + fix[0] + i] * u; }
  char *at = say(V, "["); for (int a = 0; a < 2 * n; a++) { at = say(at, a ? ", [" : "["); for (int s = 0; s < k; s++) { if (s) at = say(at, ", "); at = number(at, v[a * k + s]); } at = say(at, "]"); } say(at, "]");
  wide(Y, n, y); at = say(Y1, "["); for (int s = 0; s < k; s++) { if (s) at = say(at, ", "); at = wide(at, n, w + 2 * s * n * n); } say(at, "]"); return bad; }

/* Newton's method from a rounded solution z at the parameters pc */
void lead(int steps, int n, int k, int all, const int *op, const int *row, int sky, double *z, const double *pc) { Chart c = {steps, n, k, all, op, row}; newton(&c, (C *)z, pc, sky); }
