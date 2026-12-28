/* newton.c: Newton steps for a system of polynomial equations at many points, in a fixed order of plain operations (compile with -ffp-contract=off): the same numbers as newton_same_v1.py, point by point.
   The equations and their derivatives are given as a list of steps: 0 unknown a, 1 parameter a, 2 constant, 3 sum, 4 difference, 5 negative, 6 product, 7 number times step b, 8 reciprocal. */
#include <math.h>
typedef struct { double r, i; } C;
static C product(C a, C b) { C z = {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; return z; }
static C quotient(C a, C b)
{
    C z;
    if (fabs(b.r) >= fabs(b.i)) { const double r = b.i / b.r, d = b.r + b.i * r; z.r = (a.r + a.i * r) / d; z.i = (a.i - a.r * r) / d; }
    else { const double r = b.r / b.i, d = b.i + b.r * r; z.r = (a.r * r + a.i) / d; z.i = (a.i * r - a.r) / d; }
    return z;
}
/* z: n rows of P points, w: parameters, both changed to two arrays of real and imaginary parts; F: n steps, J: n x n steps; returns 1 for a singular matrix */
int newton(int P, int n, int steps, const int *op, const int *a, const int *b, const double *cr, const double *ci, const int *F, const int *J, double *zr, double *zi, const double *wr, const double *wi, int iters, double *err)
{
    static C V[4096];
    if (n > 8 || steps > 4096) return 2;
    for (int it = 0; it < iters; it++) {
        double worst = 0;
        for (int p = 0; p < P; p++) {
            C M[8][9], d[8];
            for (int s = 0; s < steps; s++) {
                C v;
                switch (op[s]) {
                case 0: v.r = zr[a[s] * P + p]; v.i = zi[a[s] * P + p]; break;
                case 1: v.r = wr[a[s] * P + p]; v.i = wi[a[s] * P + p]; break;
                case 2: v.r = cr[s]; v.i = ci[s]; break;
                case 3: v.r = V[a[s]].r + V[b[s]].r; v.i = V[a[s]].i + V[b[s]].i; break;
                case 4: v.r = V[a[s]].r - V[b[s]].r; v.i = V[a[s]].i - V[b[s]].i; break;
                case 5: v.r = -V[a[s]].r; v.i = -V[a[s]].i; break;
                case 6: v = product(V[a[s]], V[b[s]]); break;
                case 7: v.r = cr[s] * V[b[s]].r; v.i = cr[s] * V[b[s]].i; break;
                default: v = quotient((C){1.0, 0.0}, V[a[s]]);
                }
                V[s] = v;
            }
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r][c] = V[J[r * n + c]]; M[r][n] = V[F[r]]; }
            for (int k = 0; k < n; k++) {
                int q = k;
                double best = fabs(M[k][k].r) + fabs(M[k][k].i);
                for (int r = k + 1; r < n; r++) { const double s = fabs(M[r][k].r) + fabs(M[r][k].i); if (s > best) { best = s; q = r; } }
                if (best == 0) return 1;
                if (q != k) for (int c = 0; c <= n; c++) { const C t = M[k][c]; M[k][c] = M[q][c]; M[q][c] = t; }
                for (int r = k + 1; r < n; r++) {
                    const C f = quotient(M[r][k], M[k][k]);
                    for (int c = k + 1; c <= n; c++) { const C x = product(f, M[k][c]); M[r][c].r -= x.r; M[r][c].i -= x.i; }
                }
            }
            for (int k = n - 1; k >= 0; k--) {
                C s = M[k][n];
                for (int c = k + 1; c < n; c++) { const C x = product(M[k][c], d[c]); s.r -= x.r; s.i -= x.i; }
                d[k] = quotient(s, M[k][k]);
            }
            for (int k = 0; k < n; k++) {
                const double h = hypot(d[k].r, d[k].i);
                zr[k * P + p] -= d[k].r; zi[k * P + p] -= d[k].i;
                if (h > worst || h != h) worst = worst != worst ? worst : h;
            }
        }
        *err = worst;
    }
    return 0;
}
