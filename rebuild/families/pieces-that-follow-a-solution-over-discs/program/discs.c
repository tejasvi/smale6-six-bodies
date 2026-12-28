/* NOTICES.  This file was written for these texts. The transform of length 16 takes the steps of pocketfft, the library inside NumPy (https://gitlab.mpcdf.mpg.de/mtr/pocketfft; authors Martin Reinecke and Peter Bell), changed: written out for this one length;
   powers and quotients of complex numbers are taken in the order of NumPy (its notice stands in systems.c); the modulus is the formula with fused steps of C. F. Borges, "An improved algorithm for hypot(a, b)", arXiv 1904.09481.
   The notice of pocketfft:

   Copyright (C) 2010-2022 Max-Planck-Society
   Copyright (C) 2019-2020 Peter Bell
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
/* discs.c: the solution of six polynomial equations and the inverse of their matrix of derivatives over a disc in one parameter and an interval in the other, as Taylor coefficients: the equations are solved in 16 x 16 points around the box
   (Newton's method, from point to point in small steps) and the values are transformed with two Fourier transforms of length 16. Every step is written out in the order of the first computation (Python and numpy), so that all processors give the same digits.
   rows: the equations as terms: n[l] terms in row l, each with eight exponents and a coefficient. x0 .. x5 = unknowns, x6 = s, x7 = t. */
#include "systems.c"
#define N 6
static inline C cm(C a, C b) { C z = { a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r }; return z; }
static inline C ca(C a, C b) { C z = { a.r + b.r, a.i + b.i }; return z; }
static inline C cs(C a, C b) { C z = { a.r - b.r, a.i - b.i }; return z; }
static C cpw(C a, int n) { if (n == 1) return a; if (n == 2) return cm(a, a); if (n == 3) return cm(a, cm(a, a)); C r = { 1, 0 }, p = a; for (int m = 1;;) { if (n & m) r = cm(r, p); m <<= 1; if (n < m) return r; p = cm(p, p); } }
/* the modulus as the C library computed it then (with fused steps) */
static double md(C a) { double x = fabs(a.r), y = fabs(a.i); if (x < y) { double t = x; x = y; y = t; } if (y == 0) return x; double u = y + y, v = x - y; return sqrt(u >= x ? fma(u, x, v * v) : fma(x, x, y * y)); }
double modulus(double x, double y) { C z = { x, y }; return md(z); }
typedef struct { int n[N]; const int *ex; const double *co; int top[8]; C pw[8][128]; } Rows;
static void powers(Rows *R, const C *x) { for (int i = 0; i < 8; i++) for (int e = 1; e <= R->top[i]; e++) R->pw[i][e] = cpw(x[i], e); }
static void values(Rows *R, C *F) { const int *ex = R->ex; const double *co = R->co; for (int l = 0; l < N; l++) { C v = { 0, 0 }; for (int t = 0; t < R->n[l]; t++, ex += 8, co++) { C m = { *co, 0 }; for (int i = 0; i < 8; i++) if (ex[i]) m = cm(m, R->pw[i][ex[i]]); v = ca(v, m); } F[l] = v; } }
static void slopes(Rows *R, C *J) { const int *ex = R->ex; const double *co = R->co; memset(J, 0, sizeof(C) * N * N);
  for (int l = 0; l < N; l++) for (int t = 0; t < R->n[l]; t++, ex += 8, co++) for (int j = 0; j < N; j++) { int e = ex[j]; if (!e) continue; C m = { *co * e, 0 };
    for (int i = 0; i < 8; i++) { if (i == j) { if (ex[i] > 1) m = cm(m, R->pw[i][ex[i] - 1]); } else if (ex[i]) m = cm(m, R->pw[i][ex[i]]); } J[l * N + j] = ca(J[l * N + j], m); } }
static int newton(Rows *R, C *u, C s, C t, int sky) { C x[8], F[N], J[N * N], d[N]; x[6] = s; x[7] = t;
  for (int it = 0; it < 60; it++) { memcpy(x, u, sizeof(C) * N); powers(R, x); slopes(R, J); values(R, F); zsolve(1, N, J, F, d, sky); double a = 0, b = 0;
    for (int i = 0; i < N; i++) { u[i] = cs(u[i], d[i]); double p = md(d[i]), q = md(u[i]); if (!(p < 1e300) || !(q < 1e300)) return 0; if (p > a) a = p; if (q > b) b = q; } if (a < 1e-14 * (1 + b)) return 1; } return 0; }
/* from (s0, t0) with solution u to (s, t) in equal steps */
static int go(Rows *R, C *u, C s0, C t0, C s, C t, double step, int sky) { C ds = cs(s, s0), dt = cs(t, t0); double a = md(dt), b = md(ds), g = (b > a ? b : a) / step; int m = (int)g + 1; if (m < 1) m = 1; double q = 1.0 / m;
  for (int k = 1; k <= m; k++) { C p = { ds.r * k * q, ds.i * k * q }, r = { dt.r * k * q, dt.i * k * q }; if (!newton(R, u, ca(s0, p), ca(t0, r), sky)) return 0; } return 1; }
/* the points e^(2 pi i j / 16) as they were computed then */
static const double EC[16][2] = { { 0x1p+0, 0x0p+0 }, { 0x1.d906bcf328d46p-1, 0x1.87de2a6aea963p-2 }, { 0x1.6a09e667f3bcdp-1, 0x1.6a09e667f3bccp-1 }, { 0x1.87de2a6aea964p-2, 0x1.d906bcf328d46p-1 }, { 0x1.1a62633145c07p-54, 0x1p+0 }, { -0x1.87de2a6aea962p-2, 0x1.d906bcf328d46p-1 }, { -0x1.6a09e667f3bccp-1, 0x1.6a09e667f3bcdp-1 }, { -0x1.d906bcf328d46p-1, 0x1.87de2a6aea965p-2 }, { -0x1p+0, 0x1.1a62633145c07p-53 }, { -0x1.d906bcf328d47p-1, -0x1.87de2a6aea961p-2 }, { -0x1.6a09e667f3bcep-1, -0x1.6a09e667f3bccp-1 }, { -0x1.87de2a6aea96dp-2, -0x1.d906bcf328d44p-1 }, { -0x1.a79394c9e8a0ap-53, -0x1p+0 }, { 0x1.87de2a6aea967p-2, -0x1.d906bcf328d45p-1 }, { 0x1.6a09e667f3bcbp-1, -0x1.6a09e667f3bcep-1 }, { 0x1.d906bcf328d44p-1, -0x1.87de2a6aea96ep-2 } };
/* forward transform of length 16 (steps of pocketfft: one of length 2, then two of length 8) */
static const double h2 = 0x1.6a09e667f3bcdp-1;
static inline void rot90(C *a) { double t = -a->r; a->r = a->i; a->i = t; }
static inline void rot45(C *a) { double t = a->r; a->r = h2 * (a->r + a->i); a->i = h2 * (a->i - t); }
static inline void rot135(C *a) { double t = a->r; a->r = h2 * (a->i - a->r); a->i = h2 * (-t - a->i); }
static inline C mulc(C a, double r, double i) { C z = { a.r * r + a.i * i, a.i * r - a.r * i }; return z; }
void fft16(C *c) { static const double w[8][2] = { { 1, 0 }, { 0x1.d906bcf328d46p-1, 0x1.87de2a6aea963p-2 }, { 0x1.6a09e667f3bccp-1, 0x1.6a09e667f3bcdp-1 }, { 0x1.87de2a6aea963p-2, 0x1.d906bcf328d46p-1 }, { 0, 1 }, { -0x1.87de2a6aea963p-2, 0x1.d906bcf328d46p-1 }, { -0x1.6a09e667f3bcdp-1, 0x1.6a09e667f3bccp-1 }, { -0x1.d906bcf328d46p-1, 0x1.87de2a6aea963p-2 } };
  C d[16]; for (int i = 0; i < 8; i++) { C a = c[i], b = c[i + 8]; d[2 * 0 + i] = ca(a, b); C e = cs(a, b); d[8 + i] = i ? mulc(e, w[i][0], w[i][1]) : e; }
  for (int k = 0; k < 2; k++) { const C *x = d + 8 * k; C a0, a1, a2, a3, a4, a5, a6, a7, t; a1 = ca(x[1], x[5]); a5 = cs(x[1], x[5]); a3 = ca(x[3], x[7]); a7 = cs(x[3], x[7]); t = a1; a1 = ca(a1, a3); a3 = cs(t, a3); rot90(&a3); rot90(&a7); t = a5; a5 = ca(a5, a7); a7 = cs(t, a7); rot45(&a5); rot135(&a7);
    a0 = ca(x[0], x[4]); a4 = cs(x[0], x[4]); a2 = ca(x[2], x[6]); a6 = cs(x[2], x[6]); t = ca(a0, a2); c[k] = ca(t, a1); c[k + 8] = cs(t, a1); t = cs(a0, a2); c[k + 4] = ca(t, a3); c[k + 12] = cs(t, a3); rot90(&a6); t = ca(a4, a6); c[k + 2] = ca(t, a5); c[k + 10] = cs(t, a5); t = cs(a4, a6); c[k + 6] = ca(t, a7); c[k + 14] = cs(t, a7); } }
void rows_of(Rows *R, const int *n, const int *ex, const double *co) { memcpy(R->n, n, sizeof R->n); R->ex = ex; R->co = co; memset(R->top, 0, sizeof R->top); int k = 0; for (int l = 0; l < N; l++) k += n[l]; for (int t = 0; t < k; t++) for (int i = 0; i < 8; i++) if (ex[8 * t + i] > R->top[i]) R->top[i] = ex[8 * t + i]; }
/* Newton's method from u at (s, t); the matrix of derivatives inverted at the end */
int solve(const int *n, const int *ex, const double *co, double *u, const double *s, const double *t, double *inv, int sky) { Rows R; rows_of(&R, n, ex, co); C S = { s[0], s[1] }, T = { t[0], t[1] }, x[8], J[N * N]; if (!newton(&R, (C *)u, S, T, sky)) return 0; memcpy(x, u, sizeof(C) * N); x[6] = S; x[7] = T; powers(&R, x); slopes(&R, J); zinv(1, N, J, (C *)inv, sky); return 1; }
/* CY: 6 x (nc + 1) x (nc + 1), CJ: 36 x (np + 1) x (np + 1) coefficients times 2^60, rounded to whole numbers; K = scale of each unknown */
int coefficients(const int *n, const int *ex, const double *co, const double *yc, double s0, double hs, const double *tc, double rt, int nc, int np, const double *K, double *CY, double *CJ, int sky) {
  Rows R; rows_of(&R, n, ex, co); static _Thread_local C Y[16][16][N], I[16][16][N * N]; C S0 = { s0, 0 }, T0 = { tc[0], tc[1] }; double Rs = 2 * hs, Rt = 2 * rt;
  for (int j = 0; j < 16; j++) { C yj[N]; memcpy(yj, yc, sizeof yj); C sj = { S0.r + Rs * EC[j][0], Rs * EC[j][1] }; if (!go(&R, yj, S0, T0, sj, T0, Rs / 4, sky)) return 1;
    for (int k = 0; k < 16; k++) { C *y = Y[j][k], x[8], J[N * N]; memcpy(y, yj, sizeof yj); C tk = { T0.r + Rt * EC[k][0], T0.i + Rt * EC[k][1] }; if (!go(&R, y, sj, T0, sj, tk, Rt / 4, sky)) return 2; memcpy(x, y, sizeof yj); x[6] = sj; x[7] = tk; powers(&R, x); slopes(&R, J); zinv(1, N, J, I[j][k], sky); } }
  for (int q = 0; q < N + N * N; q++) { C g[16][16], v[16]; int d = q < N ? nc : np; for (int j = 0; j < 16; j++) for (int k = 0; k < 16; k++) g[j][k] = q < N ? Y[j][k][q] : I[j][k][q - N];
    for (int k = 0; k < 16; k++) { for (int j = 0; j < 16; j++) v[j] = g[j][k]; fft16(v); for (int j = 0; j < 16; j++) g[j][k] = v[j]; } for (int j = 0; j < 16; j++) fft16(g[j]);
    double f = 0x1p-8, *o = q < N ? CY + 2 * q * (nc + 1) * (nc + 1) : CJ + 2 * (q - N) * (np + 1) * (np + 1), u = q < N ? 1 : 1.0 / K[(q - N) / N];
    for (int a = 0; a <= d; a++) for (int b = 0; b <= d - a; b++) { double z = ldexp(1.0, 60 - a - b), x = g[a][b].r * f, y = g[a][b].i * f; if (q >= N) { x *= u; y *= u; } o[2 * (a * (d + 1) + b)] = rint(x * z); o[2 * (a * (d + 1) + b) + 1] = rint(y * z); } }
  return 0; }
