#include <complex.h>
#include <math.h>
#include <stddef.h>
typedef double complex cplx;
#define BLK 64
#define NMAX 8
static inline double cabs1(cplx a) { return fabs(creal(a)) + fabs(cimag(a)); }
static inline cplx cmul(cplx a, cplx b) {
    double ar = creal(a), ai = cimag(a), br = creal(b), bi = cimag(b);
    return CMPLX(ar * br - ai * bi, ar * bi + ai * br);
}
static inline cplx cdivv(cplx a, cplx b) {
    double ar = creal(a), ai = cimag(a), br = creal(b), bi = cimag(b);
    if (fabs(br) >= fabs(bi)) {
        double r = bi / br, den = br + bi * r;
        return CMPLX((ar + ai * r) / den, (ai - ar * r) / den);
    } else {
        double r = br / bi, den = bi + br * r;
        return CMPLX((ar * r + ai) / den, (ai * r - ar) / den);
    }
}
int newton_c(int nn, const int *op, const int *a1, const int *a2, const double *cr, const double *ci,
             int n, const int *fo, const int *jo, int ncls, int P, int npv, const cplx *pv, cplx *z, int iters,
             double *err, cplx *work)
{
    for (int c = 0; c < ncls; c++) {
        cplx *zc = z + (size_t)c * n * P;
        double maxdz = 0.0;
        for (int it = 0; it < iters; it++) {
            maxdz = 0.0;
            int nan_seen = 0;
            for (int p0 = 0; p0 < P; p0 += BLK) {
                int nb = P - p0 < BLK ? P - p0 : BLK;
                for (int i = 0; i < nn; i++) {
                    cplx *v = work + (size_t)i * BLK;
                    const cplx *x = work + (size_t)a1[i] * BLK, *y = work + (size_t)a2[i] * BLK;
                    switch (op[i]) {
                    case 0: { const cplx *s = zc + (size_t)a1[i] * P + p0; for (int q = 0; q < nb; q++) v[q] = s[q]; break; }
                    case 1: { const cplx *s = pv + (size_t)a1[i] * P + p0; for (int q = 0; q < nb; q++) v[q] = s[q]; break; }
                    case 2: { cplx k = CMPLX(cr[i], ci[i]); for (int q = 0; q < nb; q++) v[q] = k; break; }
                    case 3: for (int q = 0; q < nb; q++) v[q] = x[q] + y[q]; break;
                    case 4: for (int q = 0; q < nb; q++) v[q] = x[q] - y[q]; break;
                    case 5: for (int q = 0; q < nb; q++) v[q] = -x[q]; break;
                    case 6: for (int q = 0; q < nb; q++) v[q] = cmul(x[q], y[q]); break;
                    case 7: { double k = cr[i]; for (int q = 0; q < nb; q++) v[q] = CMPLX(k * creal(x[q]), k * cimag(x[q])); break; }
                    case 8: for (int q = 0; q < nb; q++) v[q] = cdivv(CMPLX(1.0, 0.0), x[q]); break;
                    default: return -1;
                    }
                }
                for (int q = 0; q < nb; q++) {
                    cplx A[NMAX][NMAX], b[NMAX], dz[NMAX];
                    for (int r = 0; r < n; r++) {
                        b[r] = work[(size_t)fo[r] * BLK + q];
                        for (int cc = 0; cc < n; cc++)
                            A[r][cc] = work[(size_t)jo[r * n + cc] * BLK + q];
                    }
                    for (int k = 0; k < n; k++) {
                        int piv = k;
                        double best = cabs1(A[k][k]);
                        for (int r = k + 1; r < n; r++) {
                            double t = cabs1(A[r][k]);
                            if (t > best) { best = t; piv = r; }
                        }
                        if (best == 0.0) return 1 + c;
                        if (piv != k) {
                            for (int cc = k; cc < n; cc++) { cplx t = A[k][cc]; A[k][cc] = A[piv][cc]; A[piv][cc] = t; }
                            cplx t = b[k]; b[k] = b[piv]; b[piv] = t;
                        }
                        for (int r = k + 1; r < n; r++) {
                            cplx f = cdivv(A[r][k], A[k][k]);
                            for (int cc = k + 1; cc < n; cc++) A[r][cc] -= cmul(f, A[k][cc]);
                            b[r] -= cmul(f, b[k]);
                        }
                    }
                    for (int k = n - 1; k >= 0; k--) {
                        cplx s = b[k];
                        for (int cc = k + 1; cc < n; cc++) s -= cmul(A[k][cc], dz[cc]);
                        dz[k] = cdivv(s, A[k][k]);
                    }
                    for (int k = 0; k < n; k++) {
                        zc[(size_t)k * P + p0 + q] -= dz[k];
                        double a = cabs(dz[k]);
                        if (isnan(a)) nan_seen = 1;
                        else if (a > maxdz) maxdz = a;
                    }
                }
            }
            if (nan_seen) maxdz = NAN;
        }
        err[c] = maxdz;
    }
    return 0;
}
