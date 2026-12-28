/* early_newton.c: Newton's method of early_track.py on many points at once, the same digits bit for bit.
The equations and their derivatives come as a list of nodes; at every point J dz = F is solved and z becomes z - dz. Plain real arithmetic in a fixed order: no fused operation (compile with -ffp-contract=off), elimination with the pivot of largest
|re| + |im| (the first one of equals), division by Smith's rule. Returns 0, or 1 when a pivot is exactly zero; err = the largest |dz| of the last step, not a number when one is not a number.
what: 0 unknown a, 1 parameter a, 2 constant, 3 a + b, 4 a - b, 5 -a, 6 a b, 7 constant times a, 8 1 / a */
#include <math.h>
#include <stddef.h>
#include <string.h>
#define BLK 64
#define NMAX 8
typedef struct { double r, i; } cx;
static inline cx mul(cx a, cx b) { return (cx){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline cx quot(cx a, cx b) {
    if (fabs(b.r) >= fabs(b.i)) { double r = b.i / b.r, d = b.r + b.i * r; return (cx){(a.r + a.i * r) / d, (a.i - a.r * r) / d}; }
    double r = b.r / b.i, d = b.i + b.r * r; return (cx){(a.r * r + a.i) / d, (a.i * r - a.r) / d};
}
static inline double size(cx a) { return fabs(a.r) + fabs(a.i); }

/* z: n rows of P points (real and imaginary part), pv: parameters, P points each; work: nodes x BLK */
int early_newton(int nodes, const int *what, const int *a1, const int *a2, const double *cr, const double *ci, int n, const int *fo, const int *jo, int P, const cx *pv, cx *z, int iters, double *err, cx *work) {
    double top = 0; if (n < 1 || n > NMAX) return 2;
    for (int it = 0; it < iters; it++) {
        int odd = 0; top = 0;
        for (int p0 = 0; p0 < P; p0 += BLK) {
            int nb = P - p0 < BLK ? P - p0 : BLK;
            for (int i = 0; i < nodes; i++) {
                cx *v = work + (size_t)i * BLK; const cx *x = work + (size_t)a1[i] * BLK, *y = work + (size_t)a2[i] * BLK; double k = cr[i], l = ci[i];
                switch (what[i]) {
                case 0: memcpy(v, z + (size_t)a1[i] * P + p0, nb * sizeof(cx)); break;
                case 1: memcpy(v, pv + (size_t)a1[i] * P + p0, nb * sizeof(cx)); break;
                case 2: for (int q = 0; q < nb; q++) v[q] = (cx){k, l}; break;
                case 3: for (int q = 0; q < nb; q++) v[q] = (cx){x[q].r + y[q].r, x[q].i + y[q].i}; break;
                case 4: for (int q = 0; q < nb; q++) v[q] = (cx){x[q].r - y[q].r, x[q].i - y[q].i}; break;
                case 5: for (int q = 0; q < nb; q++) v[q] = (cx){-x[q].r, -x[q].i}; break;
                case 6: for (int q = 0; q < nb; q++) v[q] = mul(x[q], y[q]); break;
                case 7: for (int q = 0; q < nb; q++) v[q] = (cx){k * x[q].r, k * x[q].i}; break;
                case 8: for (int q = 0; q < nb; q++) v[q] = quot((cx){1.0, 0.0}, x[q]); break;
                default: return 2;
                }
            }
            for (int q = 0; q < nb; q++) {
                cx A[NMAX][NMAX], b[NMAX], d[NMAX];
                for (int r = 0; r < n; r++) { b[r] = work[(size_t)fo[r] * BLK + q]; for (int c = 0; c < n; c++) A[r][c] = work[(size_t)jo[r * n + c] * BLK + q]; }
                for (int k = 0; k < n; k++) {
                    int piv = k; double best = size(A[k][k]); int bad = isnan(best);              /* as numpy's argmax: the first one that is not a number wins */
                    for (int r = k + 1; r < n && !bad; r++) { double t = size(A[r][k]); if (isnan(t)) { best = t; piv = r; bad = 1; } else if (t > best) { best = t; piv = r; } }
                    if (best == 0.0) return 1;
                    if (piv != k) { for (int c = 0; c < n; c++) { cx t = A[k][c]; A[k][c] = A[piv][c]; A[piv][c] = t; } cx t = b[k]; b[k] = b[piv]; b[piv] = t; }
                    for (int r = k + 1; r < n; r++) {
                        cx f = quot(A[r][k], A[k][k]); for (int c = k + 1; c < n; c++) { cx t = mul(f, A[k][c]); A[r][c].r -= t.r; A[r][c].i -= t.i; }
                        cx t = mul(f, b[k]); b[r].r -= t.r; b[r].i -= t.i;
                    }
                }
                for (int k = n - 1; k >= 0; k--) { cx s = b[k]; for (int c = k + 1; c < n; c++) { cx t = mul(A[k][c], d[c]); s.r -= t.r; s.i -= t.i; } d[k] = quot(s, A[k][k]); }
                for (int k = 0; k < n; k++) { cx *w = z + (size_t)k * P + p0 + q; w->r -= d[k].r; w->i -= d[k].i; double a = hypot(d[k].r, d[k].i); if (isnan(a)) odd = 1; else if (a > top) top = a; }
            }
        }
        if (odd) top = NAN;
    }
    *err = top; return 0;
}
