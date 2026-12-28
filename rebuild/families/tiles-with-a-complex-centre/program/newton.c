/* newton.c: Newton steps for a system of polynomial equations at many points, eight points at a time, in a fixed order of plain operations (compile with -ffp-contract=off): the same numbers as newton_same_v1.py, point by point.
   The equations and their derivatives are given as a list of steps: 0 unknown a, 1 parameter a, 2 constant, 3 sum, 4 difference, 5 negative, 6 product, 7 number times step b, 8 reciprocal. */
#include <math.h>
#include <string.h>
#define W 8
typedef double D __attribute__((vector_size(8 * W)));
typedef long long M8 __attribute__((vector_size(8 * W)));
typedef struct { D r, i; } C;
static inline D pick(M8 m, D a, D b) { return (D)(((M8)a & m) | ((M8)b & ~m)); }
static inline D size1(D a) { return (D)((M8)a & (M8){0x7fffffffffffffffLL, 0x7fffffffffffffffLL, 0x7fffffffffffffffLL, 0x7fffffffffffffffLL, 0x7fffffffffffffffLL, 0x7fffffffffffffffLL, 0x7fffffffffffffffLL, 0x7fffffffffffffffLL}); }
static inline D all(double x) { return (D){x, x, x, x, x, x, x, x}; }
static inline C product(C a, C b) { C z = {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; return z; }
static inline C quotient(C a, C b)
{
    const M8 big = size1(b.r) >= size1(b.i);
    const D p = pick(big, b.r, b.i), q = pick(big, b.i, b.r), r = q / p, d = p + q * r;
    C z = {pick(big, a.r + a.i * r, a.r * r + a.i) / d, pick(big, a.i - a.r * r, a.i * r - a.r) / d};
    return z;
}
static inline int some(M8 m) { long long s = 0; for (int i = 0; i < W; i++) s |= m[i]; return s != 0; }
/* z: n rows of P points, w: parameters, both changed to two arrays of real and imaginary parts; F: n steps, J: n x n steps; returns 1 for a singular matrix */
int newton(int P, int n, int steps, const int *op, const int *a, const int *b, const double *cr, const double *ci, const int *F, const int *J, double *zr, double *zi, const double *wr, const double *wi, int iters, double *err)
{
    static C V[4096];
    if (n > 8 || steps > 4096) return 2;
    for (int it = 0; it < iters; it++) {
        double worst = 0;
        for (int p = 0; p < P; p += W) {
            C M[8][9], d[8], z[8];
            const int have = P - p < W ? P - p : W;          /* the last points stand twice when P is no multiple of 8 */
            for (int k = 0; k < n; k++) for (int l = 0; l < W; l++) { const int q = p + (l < have ? l : have - 1); z[k].r[l] = zr[k * P + q]; z[k].i[l] = zi[k * P + q]; }
            for (int s = 0; s < steps; s++) {
                C v;
                switch (op[s]) {
                case 0: v = z[a[s]]; break;
                case 1: for (int l = 0; l < W; l++) { const int q = p + (l < have ? l : have - 1); v.r[l] = wr[a[s] * P + q]; v.i[l] = wi[a[s] * P + q]; } break;
                case 2: v.r = all(cr[s]); v.i = all(ci[s]); break;
                case 3: v.r = V[a[s]].r + V[b[s]].r; v.i = V[a[s]].i + V[b[s]].i; break;
                case 4: v.r = V[a[s]].r - V[b[s]].r; v.i = V[a[s]].i - V[b[s]].i; break;
                case 5: v.r = -V[a[s]].r; v.i = -V[a[s]].i; break;
                case 6: v = product(V[a[s]], V[b[s]]); break;
                case 7: v.r = all(cr[s]) * V[b[s]].r; v.i = all(cr[s]) * V[b[s]].i; break;
                default: v = quotient((C){all(1.0), all(0.0)}, V[a[s]]);
                }
                V[s] = v;
            }
            for (int r = 0; r < n; r++) { for (int c = 0; c < n; c++) M[r][c] = V[J[r * n + c]]; M[r][n] = V[F[r]]; }
            for (int k = 0; k < n; k++) {
                M8 q; for (int l = 0; l < W; l++) q[l] = k;
                D best = size1(M[k][k].r) + size1(M[k][k].i);
                for (int r = k + 1; r < n; r++) { const D s = size1(M[r][k].r) + size1(M[r][k].i); const M8 m = s > best; best = pick(m, s, best); q = (q & ~m) | (m & r); }
                if (some(best == all(0.0))) return 1;
                for (int r = k + 1; r < n; r++) {
                    const M8 m = q == r;
                    if (some(m)) for (int c = 0; c <= n; c++) { const C t = M[k][c], u = M[r][c]; M[k][c].r = pick(m, u.r, t.r); M[k][c].i = pick(m, u.i, t.i); M[r][c].r = pick(m, t.r, u.r); M[r][c].i = pick(m, t.i, u.i); }
                }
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
            for (int k = 0; k < n; k++) for (int l = 0; l < have; l++) {
                const double x = d[k].r[l], y = d[k].i[l], h = sqrt(x * x + y * y);
                zr[k * P + p + l] -= x; zi[k * P + p + l] -= y;
                if (h > worst || h != h) worst = worst != worst ? worst : h;
            }
        }
        *err = worst;
    }
    return 0;
}
