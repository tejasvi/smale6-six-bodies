/* Newton steps for many points at once. The functions F and their matrix of derivatives J are given as one list of operations. At each point
   J dz = F is solved with row pivots on |re| + |im|, then z -= dz. Only plain double operations in a fixed order, W points side by side;
   compiled with -ffp-contract=off the result has the same bits on every processor.
   z: n x P complex (in and out), pv: the parameters at the same points. Returns 0, or 1 on a pivot that is exactly zero. */
#include <stddef.h>
#include <stdlib.h>
#include "system.h"

#ifdef __AVX512F__
#define W 8
#else
#define W 4
#endif
typedef double V __attribute__((vector_size(8 * W)));
typedef long long M __attribute__((vector_size(8 * W)));
typedef struct { V r, i; } C;
#define BLK 64
#define NMAX 6

static inline V sel(M m, V a, V b) { return (V)((m & (M)a) | (~m & (M)b)); }
static inline V vabs(V a) { return (V)((M)a & 0x7fffffffffffffffLL); }
static inline C cmul(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }

/* a / b, scaled by the larger part of b */
static inline C cdivv(C a, C b)
{
    M m = vabs(b.r) >= vabs(b.i);
    V big = sel(m, b.r, b.i), small = sel(m, b.i, b.r), t = small / big, den = big + small * t;
    return (C){sel(m, a.r + a.i * t, a.r * t + a.i) / den, sel(m, a.i - a.r * t, a.i * t - a.r) / den};
}

static int steps_at(const System *s, int P, const double *pv, double *z, int iters, double *work)
{
    const int nn = s->nodes, n = s->n, *op = s->op, *a1 = s->a1, *a2 = s->a2, *fo = s->equations, *jo = s->derivatives;
    const double *cr = s->cr, *ci = s->ci;
    for (int it = 0; it < iters; it++) {
        for (int p0 = 0; p0 < P; p0 += BLK) {
            int nb = P - p0 < BLK ? P - p0 : BLK;
            for (int i = 0; i < nn; i++) {
                double *restrict vr = work + (size_t)i * 2 * BLK, *restrict vi = vr + BLK;
                const double *xr = work + (size_t)a1[i] * 2 * BLK, *xi = xr + BLK, *yr = work + (size_t)a2[i] * 2 * BLK, *yi = yr + BLK;
                switch (op[i]) {
                case 0: case 1: {
                    const double *s = (op[i] ? pv : z) + 2 * ((size_t)a1[i] * P + p0);
                    for (int q = 0; q < BLK; q++) { int p = q < nb ? q : nb - 1; vr[q] = s[2 * p]; vi[q] = s[2 * p + 1]; }
                    break; }
                case 2: for (int q = 0; q < BLK; q++) { vr[q] = cr[i]; vi[q] = ci[i]; } break;
                case 3: for (int q = 0; q < BLK; q++) { vr[q] = xr[q] + yr[q]; vi[q] = xi[q] + yi[q]; } break;
                case 4: for (int q = 0; q < BLK; q++) { vr[q] = xr[q] - yr[q]; vi[q] = xi[q] - yi[q]; } break;
                case 5: for (int q = 0; q < BLK; q++) { vr[q] = -xr[q]; vi[q] = -xi[q]; } break;
                case 6: for (int q = 0; q < BLK; q++) { vr[q] = xr[q] * yr[q] - xi[q] * yi[q]; vi[q] = xr[q] * yi[q] + xi[q] * yr[q]; } break;
                case 7: for (int q = 0; q < BLK; q++) { vr[q] = cr[i] * xr[q]; vi[q] = cr[i] * xi[q]; } break;
                default: return -1;
                }
            }
            for (int q0 = 0; q0 < nb; q0 += W) {
                C A[NMAX][NMAX], b[NMAX], dz[NMAX];
                for (int r = 0; r < n; r++) {
                    const double *s = work + (size_t)fo[r] * 2 * BLK + q0;
                    for (int l = 0; l < W; l++) { b[r].r[l] = s[l]; b[r].i[l] = s[BLK + l]; }
                    for (int c = 0; c < n; c++) {
                        s = work + (size_t)jo[r * n + c] * 2 * BLK + q0;
                        for (int l = 0; l < W; l++) { A[r][c].r[l] = s[l]; A[r][c].i[l] = s[BLK + l]; }
                    }
                }
                for (int k = 0; k < n; k++) {
                    V best = vabs(A[k][k].r) + vabs(A[k][k].i);
                    M piv = (M){0} + k;
                    for (int r = k + 1; r < n; r++) {
                        V t = vabs(A[r][k].r) + vabs(A[r][k].i);
                        M m = t > best;
                        best = sel(m, t, best);
                        piv = (m & ((M){0} + r)) | (~m & piv);
                    }
                    for (int l = 0; l < W && q0 + l < nb; l++) if (best[l] == 0.0) return 1;
                    for (int r = k + 1; r < n; r++) {
                        M m = piv == r;
                        for (int c = k; c < n; c++) {
                            C x = A[k][c], y = A[r][c];
                            A[k][c] = (C){sel(m, y.r, x.r), sel(m, y.i, x.i)};
                            A[r][c] = (C){sel(m, x.r, y.r), sel(m, x.i, y.i)};
                        }
                        C x = b[k], y = b[r];
                        b[k] = (C){sel(m, y.r, x.r), sel(m, y.i, x.i)};
                        b[r] = (C){sel(m, x.r, y.r), sel(m, x.i, y.i)};
                    }
                    for (int r = k + 1; r < n; r++) {
                        C f = cdivv(A[r][k], A[k][k]), t;
                        for (int c = k + 1; c < n; c++) { t = cmul(f, A[k][c]); A[r][c].r -= t.r; A[r][c].i -= t.i; }
                        t = cmul(f, b[k]); b[r].r -= t.r; b[r].i -= t.i;
                    }
                }
                for (int k = n - 1; k >= 0; k--) {
                    C s = b[k];
                    for (int c = k + 1; c < n; c++) { C t = cmul(A[k][c], dz[c]); s.r -= t.r; s.i -= t.i; }
                    dz[k] = cdivv(s, A[k][k]);
                }
                for (int k = 0; k < n; k++) {
                    double *s = z + 2 * ((size_t)k * P + p0 + q0);
                    for (int l = 0; l < W && q0 + l < nb; l++) { s[2 * l] -= dz[k].r[l]; s[2 * l + 1] -= dz[k].i[l]; }
                }
            }
        }
    }
    return 0;
}

int newton_steps(const System *s, int P, const double *pv, double *z, int iters)
{
    double *work = malloc(sizeof(double) * 2 * BLK * s->nodes);
    int bad = steps_at(s, P, pv, z, iters, work);
    free(work);
    return bad;
}

/* Newton continuation along the segment from a to b: the root u (2 numbers), and over it P solutions z (5 x P) */
int segment(const System *root, const System *five, double *u, int P, double *z, const double *a, const double *b, int steps)
{
    double *work = malloc(sizeof(double) * 2 * BLK * (root->nodes + five->nodes)), *pv = malloc(sizeof(double) * 10 * (P + 1));
    int bad = 0;
    for (int k = 1; k <= steps && !bad; k++) {
        double f = (double)k / steps, p[10] = {0};
        for (int i = 0; i < 3; i++) p[2 * i] = a[i] + (b[i] - a[i]) * f;
        bad = steps_at(root, 1, p, u, 5, work);
        for (int i = 0; i < 4; i++) p[6 + i] = u[i];
        for (int i = 0; i < 5; i++) for (int q = 0; q < P; q++) { pv[2 * (i * P + q)] = p[2 * i]; pv[2 * (i * P + q) + 1] = p[2 * i + 1]; }
        if (P && !bad) bad = steps_at(five, P, pv, z, 5, work);
    }
    free(work); free(pv);
    return bad;
}

/* the three parameters at the points of the torus shrunk by the factor sv: middle c, half width r */
static void pins(int N, const double *c, const double *r, double sv, const double *circle, double *out)
{
    int st = 32 / N, P = N * N * N, step[3] = {N * N, N, 1};
    for (int k = 0; k < 3; k++) for (int p = 0; p < P; p++) {
        const double *t = circle + 2 * (p / step[k] % N * st);
        out[2 * ((size_t)k * P + p)] = c[k] + r[k] * (sv * t[0]);
        out[2 * ((size_t)k * P + p) + 1] = r[k] * (sv * t[1]);
    }
}

/* from the middle of a box to the points |z| = 1 in 33 steps of four Newton steps. below: for every step the values of (u2, u3), or NULL; keep: the
   values of every step, or NULL; z: n x P, the values in the middle in front, at the end those on the torus; pv: 5 x P, at the end the parameters there */
int way_out(const System *s, int N, const double *c, const double *r, const double *circle, const double *below, double *keep, double *pv, double *z)
{
    size_t P = (size_t)N * N * N, m = 2 * s->n * P;
    double *work = malloc(sizeof(double) * 2 * BLK * s->nodes);
    int bad = 0;
    for (int k = 0; k < 33 && !bad; k++) {
        pins(N, c, r, k / 32.0, circle, pv);
        if (below) for (size_t q = 0; q < 4 * P; q++) pv[6 * P + q] = below[4 * P * k + q];
        bad = steps_at(s, (int)P, pv, z, 4, work);
        if (keep) for (size_t q = 0; q < m; q++) keep[m * k + q] = z[q];
    }
    free(work);
    return bad;
}
