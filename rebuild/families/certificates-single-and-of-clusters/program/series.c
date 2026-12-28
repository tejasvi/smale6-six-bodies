/* NOTICE.  This file was written for these texts, but products, quotients, powers or absolute values of complex numbers, or sums, stand in it in the order in which NumPy takes them for arrays
   (https://github.com/numpy/numpy; numpy/_core/src/umath, loops and pairwise sum; numpy/_core/src/npymath, npy_math_complex), so that the last digits are the same.
   Changed: one number at a time, without the cases of infinite numbers.  The notice of NumPy:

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
/* series.c: the solution of a polynomial system as a power series over a small box of three parameters, and the power series of the inverse of its Jacobian,
   in double precision with a fixed order of the operations (the order in which numpy does them), so that the last digits are the same on every machine.
   fused() (fused_exact.h) is the fused multiply-add: one rounding.  Compile WITHOUT contraction of a * b + c:   cc -O3 -ffp-contract=off -march=native -shared -fPIC series.c numbers.c -lm
   The system is a straight-line program; registers 0 .. np - 1, op 0 variable (0, 1, 2 parameters, then unknowns), 1 constant, 2 sum, 3 difference, 4 product, 5 negative, 6 times a constant, 7 power. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
#include "fused_exact.h"
enum { VAR = 0, CST = 1, ADD = 2, SUB = 3, MUL = 4, NEG = 5, KMUL = 6, POW = 7, GMAX = 8, NM = 165 };
int inverse(int cnt, int N, const double *A, double *out, int form);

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
        TG[i][j] = -1;
        if (d <= GMAX) { const int r = d - a; TG[i][j] = (d ? CO[d - 1] : 0) + r * (r + 1) / 2 + (r - b); }
    }
    ready = 1;
}
typedef struct { double r[NM], i[NM]; } S;
static inline void cprod(double ar, double ai, double br, double bi, double *r, double *i) { const double x = ai * bi, y = ai * br; *r = fused(ar, br, -x); *i = fused(ar, bi, y); }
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
        for (int q = 0; q < m; q++) { const double u = ai * b->i[q], v = ai * b->r[q]; x[q] = fused(ar, b->r[q], -u); y[q] = fused(ar, b->i[q], v); }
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
    double arg[2 * (3 + 32)], J[2048], Y[2048];
    S *V = malloc(sizeof(S) * (np + 3 + nu)), *Q = V + np, *Z = Q + 3;
    if (!V || nu > 32 || cd > GMAX) return 1;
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
int inverse_series(int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h, const double *X, int cd, int yd, int form, double *Yo)
{
    const P p = {np, op, a, b, kr, ki, nu, out};
    tables();
    const int n = CO[yd], m = CO[cd], N = nu * nu;
    S *V = malloc(sizeof(S) * (2 * (size_t)np + 3 + nu)), *low = V + np, *Q = low + np, *Z = Q + 3, *D = malloc(sizeof(S) * (size_t)np * nu), *J = malloc(sizeof(S) * N * 4), *Y = J + N, *JY = Y + N, *Yn = JY + N, t, u;
    char *has = calloc((size_t)np * nu, 1);
    double J0[2048], Y0[2048];
    if (!V || !D || !J || !has || nu > 32) return 1;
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
    free(V); free(D); free(J); free(has);
    return 0;
}
