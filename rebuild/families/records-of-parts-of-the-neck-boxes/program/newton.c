/* Newton steps for many points at once. The functions F and their matrix of derivatives J are given as one list of operations. At each point
   J dz = F is solved with row pivots on |re| + |im|, then z -= dz. Only plain double operations in a fixed order at every point; compiled with
   -ffp-contract=off the result has the same bits on every processor. 64 points are worked on side by side, real and imaginary parts in
   arrays of their own, so that a compiler can use the wide registers.
   op: 0 unknown a1 | 1 parameter a1 | 2 constant | 3 add | 4 subtract | 5 minus | 6 multiply | 7 real factor times a1 | 8 reciprocal
   z: n x P complex numbers (in and out), pv: npv x P, err: largest |dz| of the last step (NaN if one is), work: 64 x nn complex numbers.
   Returns 0, or 1 on a pivot that is exactly zero. */
#include <math.h>
#include <stddef.h>

enum { BLK = 64, NMAX = 8 };
typedef struct { double re[BLK], im[BLK]; } row;        /* one complex number for each of the points */
#define EACH for (int q = 0; q < nb; q++)

static inline void multiply(int nb, row *restrict r, const row *a, const row *b) {
    EACH { r->re[q] = a->re[q] * b->re[q] - a->im[q] * b->im[q]; r->im[q] = a->re[q] * b->im[q] + a->im[q] * b->re[q]; }
}

static inline void take_off(int nb, row *restrict r, const row *restrict a, const row *restrict b) {          /* r -= a b */
    EACH { r->re[q] -= a->re[q] * b->re[q] - a->im[q] * b->im[q]; r->im[q] -= a->re[q] * b->im[q] + a->im[q] * b->re[q]; }
}

static inline void divide(int nb, row *restrict r, const row *restrict a, const row *restrict b) {
    EACH {
        double ar = a->re[q], ai = a->im[q], br = b->re[q], bi = b->im[q];
        long first = fabs(br) >= fabs(bi);              /* divide by the larger part of b; both cases are computed, one is taken */
        double p = first ? br : bi, s = first ? bi : br, t = s / p, den = p + s * t;
        double x1 = ar + ai * t, x2 = ar * t + ai, y1 = ai - ar * t, y2 = ai * t - ar;
        double x = first ? x1 : x2, y = first ? y1 : y2;
        r->re[q] = x / den;
        r->im[q] = y / den;
    }
}

int newton_steps(int nn, const int *op, const int *a1, const int *a2, const double *cr, const double *ci, int n, const int *fo, const int *jo,
                 int P, const double *pv, double *z, int iters, double *err, row *work)
{
    row A[NMAX][NMAX], b[NMAX], dz[NMAX], f, one;
    double most = 0.0;
    int nan_seen = 0;
    for (int q = 0; q < BLK; q++) { one.re[q] = 1.0; one.im[q] = 0.0; }
    for (int it = 0; it < iters; it++)
        for (int p0 = 0; p0 < P; p0 += BLK) {
            int nb = P - p0 < BLK ? P - p0 : BLK;
            for (int i = 0; i < nn; i++) {
                row *v = work + i;
                const row *x = work + a1[i], *y = work + a2[i];
                switch (op[i]) {
                case 0: { const double *s = z + 2 * ((size_t)a1[i] * P + p0); EACH { v->re[q] = s[2 * q]; v->im[q] = s[2 * q + 1]; } break; }
                case 1: { const double *s = pv + 2 * ((size_t)a1[i] * P + p0); EACH { v->re[q] = s[2 * q]; v->im[q] = s[2 * q + 1]; } break; }
                case 2: EACH { v->re[q] = cr[i]; v->im[q] = ci[i]; } break;
                case 3: EACH { v->re[q] = x->re[q] + y->re[q]; v->im[q] = x->im[q] + y->im[q]; } break;
                case 4: EACH { v->re[q] = x->re[q] - y->re[q]; v->im[q] = x->im[q] - y->im[q]; } break;
                case 5: EACH { v->re[q] = -x->re[q]; v->im[q] = -x->im[q]; } break;
                case 6: multiply(nb, v, x, y); break;
                case 7: EACH { v->re[q] = cr[i] * x->re[q]; v->im[q] = cr[i] * x->im[q]; } break;
                case 8: divide(nb, v, &one, x); break;
                default: return -1;
                }
            }
            for (int r = 0; r < n; r++) {
                b[r] = work[fo[r]];
                for (int c = 0; c < n; c++) A[r][c] = work[jo[r * n + c]];
            }
            for (int k = 0; k < n; k++) {
                double best[BLK], piv[BLK];
                long zero = 0;
                EACH { best[q] = fabs(A[k][k].re[q]) + fabs(A[k][k].im[q]); piv[q] = k; }
                for (int r = k + 1; r < n; r++)
                    EACH {
                        double t = fabs(A[r][k].re[q]) + fabs(A[r][k].im[q]), old = best[q], was = piv[q], now = r;
                        long more = t > old;
                        piv[q] = more ? now : was;
                        best[q] = more ? t : old;
                    }
                EACH zero |= (long)(best[q] == 0.0);
                if (zero) return 1;
                for (int r = k + 1; r < n; r++) {
                    long some = 0;
                    EACH some |= (long)(piv[q] == (double)r);
                    for (int c = k; some && c <= n; c++) {
                        row *u = c < n ? &A[k][c] : &b[k], *w = c < n ? &A[r][c] : &b[r];
                        EACH {
                            long here = piv[q] == (double)r;
                            double ur = u->re[q], ui = u->im[q], wr = w->re[q], wi = w->im[q];
                            u->re[q] = here ? wr : ur; u->im[q] = here ? wi : ui;
                            w->re[q] = here ? ur : wr; w->im[q] = here ? ui : wi;
                        }
                    }
                }
                for (int r = k + 1; r < n; r++) {
                    divide(nb, &f, &A[r][k], &A[k][k]);
                    for (int c = k + 1; c < n; c++) take_off(nb, &A[r][c], &f, &A[k][c]);
                    take_off(nb, &b[r], &f, &b[k]);
                }
            }
            for (int k = n - 1; k >= 0; k--) {
                for (int c = k + 1; c < n; c++) take_off(nb, &b[k], &A[k][c], &dz[c]);
                divide(nb, &dz[k], &b[k], &A[k][k]);
            }
            for (int k = 0; k < n; k++) {
                double *s = z + 2 * ((size_t)k * P + p0);
                EACH { s[2 * q] -= dz[k].re[q]; s[2 * q + 1] -= dz[k].im[q]; }
                if (it == iters - 1) EACH {
                    double a = hypot(dz[k].re[q], dz[k].im[q]);
                    if (isnan(a)) nan_seen = 1;
                    else if (a > most) most = a;
                }
            }
        }
    err[0] = nan_seen ? NAN : most;
    return 0;
}
