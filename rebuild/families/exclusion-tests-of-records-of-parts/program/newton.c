/* Newton steps for many points at once. The functions F and their matrix of derivatives J are given as one list of operations. At each point
   J dz = F is solved with row pivots on |re| + |im|, then z -= dz. Only plain double operations in a fixed order; compiled with
   -ffp-contract=off the result has the same bits on every processor. BLK points go through together: short loops of fixed length, which the
   compiler can turn into operations on wide registers.
   op: 0 unknown a1 | 1 parameter a1 | 2 constant | 3 add | 4 subtract | 5 minus | 6 multiply | 7 real factor times a1
   z: n x P (in and out), pv: npv x P, both complex; work: room for nn blocks. Returns 0, or 1 on a pivot that is exactly zero. */
#include <math.h>
#include <stddef.h>

#define BLK 32
#define NMAX 5
#define EACH for (int q = 0; q < BLK; q++)

typedef struct { double r[BLK], i[BLK]; } vec;                     /* one complex number for each point of a block */
typedef struct { double large[BLK], t[BLK], den[BLK]; } divisor;   /* is the real part the larger one; smaller / larger; larger + smaller t */

static inline void load(vec *restrict v, const double *restrict s, int nb) {      /* a block that is not full repeats its last point */
    if (nb == BLK) EACH { v->r[q] = s[2 * q]; v->i[q] = s[2 * q + 1]; }
    else EACH { int k = q < nb ? q : nb - 1; v->r[q] = s[2 * k]; v->i[q] = s[2 * k + 1]; }
}

static inline void submul(vec *restrict v, const vec *restrict x, const vec *restrict y) {      /* v -= x y */
    EACH {
        double re = x->r[q] * y->r[q] - x->i[q] * y->i[q], im = x->r[q] * y->i[q] + x->i[q] * y->r[q];
        v->r[q] -= re;
        v->i[q] -= im;
    }
}

static inline void prepare(divisor *restrict d, const vec *restrict b) {
    EACH {
        double x = b->r[q], y = b->i[q];
        int large = fabs(x) >= fabs(y);
        double u = large ? x : y, w = large ? y : x, t = w / u;
        d->large[q] = large ? 1.0 : 0.0;
        d->t[q] = t;
        d->den[q] = u + w * t;
    }
}

static inline void divide(vec *restrict v, const vec *restrict a, const divisor *restrict d) {
    EACH {
        double x = a->r[q], y = a->i[q], t = d->t[q], den = d->den[q];
        int large = d->large[q] == 1.0;
        double u = large ? x : y, w = large ? y : x, p = w - u * t, m = u * t - w;
        v->r[q] = (u + w * t) / den;
        v->i[q] = (large ? p : m) / den;
    }
}

static int solve(int n, vec A[NMAX][NMAX + 1], vec *dz) {          /* the right side is column n */
    vec *row[NMAX];
    divisor d[NMAX];
    for (int r = 0; r < n; r++) row[r] = A[r];
    for (int k = 0; k < n; k++) {
        double best[BLK], piv[BLK];
        int zero = 0, other = 0;
        EACH { best[q] = fabs(row[k][k].r[q]) + fabs(row[k][k].i[q]); piv[q] = k; }
        for (int r = k + 1; r < n; r++) {
            const vec *x = row[r] + k;
            double number = r;
            EACH {
                double t = fabs(x->r[q]) + fabs(x->i[q]);
                int more = t > best[q];
                best[q] = more ? t : best[q];
                piv[q] = more ? number : piv[q];
            }
        }
        EACH { zero |= best[q] == 0.0; other |= piv[q] != piv[0]; }
        if (zero) return 1;
        if (!other) {                                             /* the same row for all points */
            int r = (int)piv[0];
            vec *t = row[k]; row[k] = row[r]; row[r] = t;
        } else for (int r = k + 1; r < n; r++) for (int c = k; c <= n; c++) {
            vec *restrict x = row[k] + c, *restrict y = row[r] + c;
            double number = r;
            EACH {
                int here = piv[q] == number;
                double xr = x->r[q], xi = x->i[q], yr = y->r[q], yi = y->i[q];
                x->r[q] = here ? yr : xr; x->i[q] = here ? yi : xi;
                y->r[q] = here ? xr : yr; y->i[q] = here ? xi : yi;
            }
        }
        prepare(d + k, row[k] + k);
        for (int r = k + 1; r < n; r++) {
            vec f;
            divide(&f, row[r] + k, d + k);
            for (int c = k + 1; c <= n; c++) submul(row[r] + c, &f, row[k] + c);
        }
    }
    for (int k = n - 1; k >= 0; k--) {
        vec s = row[k][n];
        for (int c = k + 1; c < n; c++) submul(&s, row[k] + c, dz + c);
        divide(dz + k, &s, d + k);
    }
    return 0;
}

int newton_steps(int nn, const int *op, const int *a1, const int *a2, const double *cr, const double *ci, int n, const int *fo, const int *jo,
                 int P, const double *pv, double *z, int iters, vec *work)
{
    for (int it = 0; it < iters; it++)
        for (int p0 = 0; p0 < P; p0 += BLK) {
            int nb = P - p0 < BLK ? P - p0 : BLK;
            for (int i = 0; i < nn; i++) {
                vec *restrict v = work + i;
                const vec *restrict x = work + a1[i], *restrict y = work + a2[i];
                double kr = cr[i], ki = ci[i];
                switch (op[i]) {
                case 0: load(v, z + 2 * ((size_t)a1[i] * P + p0), nb); break;
                case 1: load(v, pv + 2 * ((size_t)a1[i] * P + p0), nb); break;
                case 2: EACH { v->r[q] = kr; v->i[q] = ki; } break;
                case 3: EACH { v->r[q] = x->r[q] + y->r[q]; v->i[q] = x->i[q] + y->i[q]; } break;
                case 4: EACH { v->r[q] = x->r[q] - y->r[q]; v->i[q] = x->i[q] - y->i[q]; } break;
                case 5: EACH { v->r[q] = -x->r[q]; v->i[q] = -x->i[q]; } break;
                case 6: EACH { v->r[q] = x->r[q] * y->r[q] - x->i[q] * y->i[q]; v->i[q] = x->r[q] * y->i[q] + x->i[q] * y->r[q]; } break;
                case 7: EACH { v->r[q] = kr * x->r[q]; v->i[q] = kr * x->i[q]; } break;
                default: return -1;
                }
            }
            vec A[NMAX][NMAX + 1], dz[NMAX];
            for (int r = 0; r < n; r++) {
                for (int c = 0; c < n; c++) A[r][c] = work[jo[r * n + c]];
                A[r][n] = work[fo[r]];
            }
            if (solve(n, A, dz)) return 1;
            for (int k = 0; k < n; k++) {
                double *s = z + 2 * ((size_t)k * P + p0);
                for (int q = 0; q < nb; q++) { s[2 * q] -= dz[k].r[q]; s[2 * q + 1] -= dz[k].i[q]; }
            }
        }
    return 0;
}
