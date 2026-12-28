/* equations.c: values and derivatives of the equations of a chart at many points, one point after the other, in a fixed order of operations in double precision.
   The equations are a straight-line program: instruction i has the code op[i], the registers a[i] and b[i], and the constant k[i].  A register without derivative (a constant, a parameter) is marked, its derivative is never formed.
   The product of complex numbers x and y is  re = fma(x.r, y.r, -(x.i y.i)),  im = fma(x.r, y.i, x.i y.r);  fma(a, b, c) = a b + c with one rounding.
   To be compiled with -ffp-contract=off, so that no other step is fused: then the last digits do not depend on the processor.
   Origin: the order of the operations is that of two libraries, OpenBLAS 0.3.34 and numpy 2.5.3. Copyright (c) 2011-2014, The OpenBLAS Project; Copyright (c) 2005-2025, NumPy Developers.
   Both are under the BSD-3-Clause licence, whose texts stand once in the release. */
#include <math.h>
#include <stdlib.h>
typedef struct { double r, i; } cx;
enum { VAR, CST, ADD, SUB, MUL, NEG, KMUL };
static inline cx mul(cx x, cx y) { cx z; z.r = fma(x.r, y.r, -(x.i * y.i)); z.i = fma(x.r, y.i, x.i * y.r); return z; }
static inline cx add(cx x, cx y) { x.r += y.r; x.i += y.i; return x; }
static inline cx sub(cx x, cx y) { x.r -= y.r; x.i -= y.i; return x; }
static inline cx neg(cx x) { x.r = -x.r; x.i = -x.i; return x; }
/* n instructions; N unknowns; X: B x N; P: B x 3 parameters (real); out: the registers of the N equations; F: B x N values; J: B x N x N derivatives.  Returns 1 if there is no memory */
int equations(int n, const int *op, const int *a, const int *b, const cx *k, int N, long B, const cx *X, const double *P, const int *out, cx *F, cx *J)
{
    cx *v = malloc(n * sizeof(cx)), *g = malloc((size_t)n * N * sizeof(cx)); char *has = calloc(n, 1); int i, j;
    if (!v || !g || !has) { free(v); free(g); free(has); return 1; }
    for (i = 0; i < n; i++) has[i] = op[i] == VAR ? a[i] < N : op[i] == CST ? 0 : op[i] <= MUL ? has[a[i]] | has[b[i]] : has[a[i]];
    for (long e = 0; e < B; e++) {
        for (i = 0; i < n; i++) {
            cx *G = g + (size_t)i * N; const int p = a[i], q = b[i];
            if (op[i] == VAR) {
                if (p < N) { v[i] = X[e * N + p]; for (j = 0; j < N; j++) { G[j].r = j == p; G[j].i = 0; } }
                else { v[i].r = P[e * 3 + p - N]; v[i].i = 0; }
                continue;
            }
            if (op[i] == CST) { v[i] = k[i]; continue; }
            const cx x = v[p], y = v[q], *gx = g + (size_t)p * N, *gy = g + (size_t)q * N; const int hx = has[p], hy = has[q];
            switch (op[i]) {
            case ADD: v[i] = add(x, y); if (has[i]) for (j = 0; j < N; j++) G[j] = hx && hy ? add(gx[j], gy[j]) : hx ? gx[j] : gy[j]; break;
            case SUB: v[i] = sub(x, y); if (has[i]) for (j = 0; j < N; j++) G[j] = hx && hy ? sub(gx[j], gy[j]) : hx ? gx[j] : neg(gy[j]); break;
            case MUL: v[i] = mul(x, y); if (has[i]) for (j = 0; j < N; j++) G[j] = hx && hy ? add(mul(gx[j], y), mul(x, gy[j])) : hx ? mul(gx[j], y) : mul(x, gy[j]); break;
            case NEG: v[i] = neg(x); if (has[i]) for (j = 0; j < N; j++) G[j] = neg(gx[j]); break;
            default: v[i] = mul(k[i], x); if (has[i]) for (j = 0; j < N; j++) G[j] = mul(k[i], gx[j]);
            }
        }
        for (i = 0; i < N; i++) {
            F[e * N + i] = v[out[i]];
            for (j = 0; j < N; j++) { cx z = {0, 0}; J[(e * N + i) * N + j] = has[out[i]] ? g[(size_t)out[i] * N + j] : z; }
        }
    }
    free(v); free(g); free(has); return 0;
}
