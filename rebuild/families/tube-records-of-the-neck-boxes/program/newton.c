/* Newton steps for many points at once. The functions F and their matrix of derivatives J are given as one list of operations. At each point
   J dz = F is solved with row pivots on |re| + |im|, then z -= dz. Only plain double operations in a fixed order: compiled with
   -ffp-contract=off the result has the same bits on every processor. 64 points are treated side by side; where the points of a block need
   different rows or cases, both are computed and one is chosen.
   op: 0 unknown a1 | 1 parameter a1 | 2 constant | 3 add | 4 subtract | 5 minus | 6 multiply
   z: n x P (in and out), pv: npv x P, complex numbers as pairs; err: largest |dz| of the last step (NaN if one is not a number).
   Returns 0, or 1 on a pivot that is exactly zero. */
#include <math.h>
#include <stddef.h>
#include <string.h>

enum { BLK = 64, NMAX = 8 };
typedef struct { double r[BLK], i[BLK]; } block;            /* one complex number at each of 64 points */

#define EACH for (int q = 0; q < BLK; q++)

static inline void multiply(block *v, const block *x, const block *y) {
    EACH { double a = x->r[q] * y->r[q] - x->i[q] * y->i[q], b = x->r[q] * y->i[q] + x->i[q] * y->r[q]; v->r[q] = a; v->i[q] = b; }
}

static inline void subtract_product(block *v, const block *x, const block *y) {      /* v -= x y */
    EACH { double a = x->r[q] * y->r[q] - x->i[q] * y->i[q], b = x->r[q] * y->i[q] + x->i[q] * y->r[q]; v->r[q] -= a; v->i[q] -= b; }
}

static inline void divide(block *v, const block *x, const block *y) {                /* x / y: first through the larger part of y */
    EACH {
        double a = x->r[q], b = x->i[q], c = y->r[q], d = y->i[q];
        int big = fabs(c) >= fabs(d);
        double s = big ? c : d, t = big ? d : c, r = t / s, den = s + t * r;
        double ar = a * r, br = b * r, u = big ? a + br : ar + b, w = big ? b - ar : br - a;
        v->r[q] = u / den;
        v->i[q] = w / den;
    }
}

int newton_steps(int nn, const int *op, const int *a1, const int *a2, const double *cr, const double *ci, int n, const int *fo, const int *jo,
                 int P, const double *pv, double *z, int iters, double *err, block *v)
{
    double most = 0.0;
    int nan_seen = 0;
    for (int it = 0; it < iters; it++) {
        most = 0.0;
        nan_seen = 0;
        for (int p0 = 0; p0 < P; p0 += BLK) {
            int nb = P - p0 < BLK ? P - p0 : BLK;           /* a last block that is not full repeats its first point */
            for (int k = 0; k < nn; k++) {
                block *t = v + k;
                const block *x = v + a1[k], *y = v + a2[k];
                switch (op[k]) {
                case 0: case 1: {
                    const double *s = (op[k] ? pv : z) + 2 * ((size_t)a1[k] * P + p0);
                    EACH { int m = q < nb ? q : 0; t->r[q] = s[2 * m]; t->i[q] = s[2 * m + 1]; }
                    break; }
                case 2: EACH { t->r[q] = cr[k]; t->i[q] = ci[k]; } break;
                case 3: EACH { t->r[q] = x->r[q] + y->r[q]; t->i[q] = x->i[q] + y->i[q]; } break;
                case 4: EACH { t->r[q] = x->r[q] - y->r[q]; t->i[q] = x->i[q] - y->i[q]; } break;
                case 5: EACH { t->r[q] = -x->r[q]; t->i[q] = -x->i[q]; } break;
                case 6: multiply(t, x, y); break;
                default: return -1;
                }
            }
            block A[NMAX][NMAX + 1], dz[NMAX], f;            /* column n is the right side */
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < n; c++) A[r][c] = v[jo[r * n + c]];
                A[r][n] = v[fo[r]];
            }
            for (int k = 0; k < n; k++) {
                double best[BLK], row[BLK];
                int zero = 0;
                EACH { best[q] = fabs(A[k][k].r[q]) + fabs(A[k][k].i[q]); row[q] = k; }
                for (int r = k + 1; r < n; r++)
                    EACH { double t = fabs(A[r][k].r[q]) + fabs(A[r][k].i[q]); int m = t > best[q]; best[q] = m ? t : best[q]; row[q] = m ? r : row[q]; }
                EACH zero |= best[q] == 0.0;
                if (zero) return 1;
                for (int r = k + 1; r < n; r++)
                    for (int c = k; c <= n; c++)
                        EACH {
                            int m = row[q] == r;
                            double a = A[k][c].r[q], b = A[r][c].r[q], d = A[k][c].i[q], e = A[r][c].i[q];
                            A[k][c].r[q] = m ? b : a; A[r][c].r[q] = m ? a : b; A[k][c].i[q] = m ? e : d; A[r][c].i[q] = m ? d : e;
                        }
                for (int r = k + 1; r < n; r++) {
                    divide(&f, &A[r][k], &A[k][k]);
                    for (int c = k + 1; c <= n; c++) subtract_product(&A[r][c], &f, &A[k][c]);
                }
            }
            for (int k = n - 1; k >= 0; k--) {
                for (int c = k + 1; c < n; c++) subtract_product(&A[k][n], &A[k][c], &dz[c]);
                divide(&dz[k], &A[k][n], &A[k][k]);
            }
            for (int k = 0; k < n; k++) {
                double *t = z + 2 * ((size_t)k * P + p0), size[BLK];
                EACH size[q] = sqrt(dz[k].r[q] * dz[k].r[q] + dz[k].i[q] * dz[k].i[q]);
                for (int q = 0; q < nb; q++) {
                    t[2 * q] -= dz[k].r[q];
                    t[2 * q + 1] -= dz[k].i[q];
                    if (size[q] != size[q]) nan_seen = 1;
                    else if (size[q] > most) most = size[q];
                }
            }
        }
    }
    err[0] = nan_seen ? NAN : most;
    return 0;
}
