/* solution.c: the solution of ten polynomial equations for ten complex unknowns over a small box of three parameters, as power series in the parameters, and the power series of the inverse of its Jacobian.
   Plain double precision; nothing here depends on the last digits (the numbers are used rounded to 2^-32 and 2^-14, and the few that lie near a tie are listed in the tables).
   cc -O2 -shared -fPIC -o solution.so solution.c -lm
   The equations come as a straight-line program of registers: 0 letter (0, 1, 2 the parameters, 3 .. 12 the unknowns), 1 constant, 2 sum, 3 difference, 4 product, 5 negative, 6 times a constant, 7 power. */
#include <math.h>
#include <stdlib.h>
#include <string.h>
enum { LETTER, CONSTANT, SUM, DIFFERENCE, PRODUCT, NEGATIVE, TIMES, POWER, N = 10, G = 8, NM = 165 };
typedef struct { double r[NM], i[NM]; } Series;                          /* coefficients of the monomials u^a v^b w^c, by degree a + b + c, then a falling, then b falling */
typedef struct { int n; const int *op, *a, *b; const double *k; const int *out; } Program;
static int DEG[NM], CO[G + 1], AT[NM][NM];                               /* degree; number of monomials up to a degree; place of a product */

__attribute__((constructor)) static void tables(void)
{
    int A[NM], B[NM], n = 0;
    for (int d = 0; d <= G; d++) {
        for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { A[n] = a; B[n] = b; DEG[n++] = d; }
        CO[d] = n;
    }
    for (int p = 0; p < NM; p++) for (int q = 0; q < NM; q++) {
        const int d = DEG[p] + DEG[q], s = d - A[p] - A[q];              /* s = exponent of v plus exponent of w */
        AT[p][q] = d > G ? -1 : (d ? CO[d - 1] : 0) + s * (s + 1) / 2 + s - B[p] - B[q];
    }
}
static void constant(Series *o, double r, double i, int n) { memset(o->r, 0, n * sizeof(double)); memset(o->i, 0, n * sizeof(double)); o->r[0] = r; o->i[0] = i; }
static void combine(Series *o, double s, const Series *a, double t, const Series *b, int n) { for (int k = 0; k < n; k++) { o->r[k] = s * a->r[k] + t * b->r[k]; o->i[k] = s * a->i[k] + t * b->i[k]; } }
static void product(Series *o, const Series *a, const Series *b, int g)
{
    Series s;
    constant(&s, 0, 0, CO[g]);
    for (int p = 0; p < CO[g]; p++) {
        const double x = a->r[p], y = a->i[p];
        const int *at = AT[p], m = CO[g - DEG[p]];
        if (x == 0 && y == 0) continue;
        for (int q = 0; q < m; q++) { s.r[at[q]] += x * b->r[q] - y * b->i[q]; s.i[at[q]] += x * b->i[q] + y * b->r[q]; }
    }
    memcpy(o->r, s.r, CO[g] * sizeof(double)); memcpy(o->i, s.i, CO[g] * sizeof(double));
}
/* all registers as series up to degree g; low[r] = the power before the last one */
static void run(const Program *p, const Series *letters, Series *v, Series *low, int g)
{
    for (int r = 0; r < p->n; r++) {
        const Series *a = v + p->a[r], *b = v + p->b[r];
        switch (p->op[r]) {
        case LETTER: v[r] = letters[p->a[r]]; break;
        case CONSTANT: constant(v + r, p->k[r], 0, CO[g]); break;
        case SUM: combine(v + r, 1, a, 1, b, CO[g]); break;
        case DIFFERENCE: combine(v + r, 1, a, -1, b, CO[g]); break;
        case PRODUCT: product(v + r, a, b, g); break;
        case NEGATIVE: combine(v + r, -1, a, 0, a, CO[g]); break;
        case TIMES: combine(v + r, p->k[r], a, 0, a, CO[g]); break;
        case POWER: { Series t = *a; for (int k = 2; k < p->b[r]; k++) product(&t, &t, a, g); low[r] = t; product(v + r, &t, a, g); } break;
        }
    }
}
/* the Jacobian along the letters, series up to degree g */
static void jacobian(const Program *p, const Series *v, const Series *low, Series *d, Series *J, int g)
{
    Series t, u;
    for (int r = 0; r < p->n; r++) for (int j = 0; j < N; j++) {
        Series *o = d + r * N + j;
        const Series *a = d + p->a[r] * N + j, *b = d + p->b[r] * N + j;
        constant(o, 0, 0, CO[g]);
        switch (p->op[r]) {
        case LETTER: o->r[0] = p->a[r] == 3 + j; break;
        case SUM: combine(o, 1, a, 1, b, CO[g]); break;
        case DIFFERENCE: combine(o, 1, a, -1, b, CO[g]); break;
        case PRODUCT: product(&t, a, v + p->b[r], g); product(&u, b, v + p->a[r], g); combine(o, 1, &t, 1, &u, CO[g]); break;
        case NEGATIVE: combine(o, -1, a, 0, a, CO[g]); break;
        case TIMES: combine(o, p->k[r], a, 0, a, CO[g]); break;
        case POWER: product(&t, a, low + r, g); combine(o, p->b[r], &t, 0, &t, CO[g]); break;
        }
    }
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) J[i * N + j] = d[p->out[i] * N + j];
}
/* inverse of the constant terms of J, by elimination with the largest pivot */
static int inverse(const Series *J, double R[N][N], double I[N][N])
{
    double a[N][2 * N], b[N][2 * N];
    memset(a, 0, sizeof a); memset(b, 0, sizeof b);
    for (int i = 0; i < N; i++) { for (int j = 0; j < N; j++) { a[i][j] = J[i * N + j].r[0]; b[i][j] = J[i * N + j].i[0]; } a[i][N + i] = 1; }
    for (int c = 0; c < N; c++) {
        int p = c;
        for (int i = c; i < N; i++) if (hypot(a[i][c], b[i][c]) > hypot(a[p][c], b[p][c])) p = i;
        const double x = a[p][c], y = b[p][c], n = x * x + y * y;
        if (!(n > 0)) return 1;
        for (int j = 0; j < 2 * N; j++) {
            const double s = a[p][j], t = b[p][j];
            a[p][j] = a[c][j]; b[p][j] = b[c][j];
            a[c][j] = (s * x + t * y) / n; b[c][j] = (t * x - s * y) / n;
        }
        for (int i = 0; i < N; i++) if (i != c) {
            const double s = a[i][c], t = b[i][c];
            for (int j = 0; j < 2 * N; j++) { a[i][j] -= s * a[c][j] - t * b[c][j]; b[i][j] -= s * b[c][j] + t * a[c][j]; }
        }
    }
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { R[i][j] = a[i][N + j]; I[i][j] = b[i][N + j]; }
    return 0;
}
/* centre and half widths of the box, x = the solution at the centre (re, im), rough at first, good afterwards.  gx > 0: X = the ten series up to degree gx, Y = the inverse of the
   Jacobian up to degree gy (row, column, monomial, re, im).  The return value is not 0 if Newton's method does not come to rest. */
int solution(int n, const int *op, const int *a, const int *b, const double *k, const int *out, const double *centre, const double *half, double *x, int gx, int gy, double *X, double *Y)
{
    const Program p = {n, op, a, b, k, out};
    static Series *v;
    if (!v) v = malloc(sizeof(Series) * (2 * n + n * N + 3 + N + 4 * N * N));
    if (!v) return 1;
    Series *low = v + n, *d = low + n, *z = d + n * N, *u = z + 3, *J = u + N, *W = J + N * N, *P = W + N * N, *Q = P + N * N, t;
    double R[N][N], I[N][N], step = 1, last = 1;
    int bad = 0;
    for (int i = 0; i < 3; i++) constant(z + i, centre[i], 0, NM);
    for (int i = 0; i < N; i++) constant(u + i, x[2 * i], x[2 * i + 1], NM);
    for (int s = 0; s < 40 && !bad && (step > 1e-13 || step < last / 2); s++) {      /* Newton's method at the centre, until the steps no longer shrink */
        run(&p, z, v, low, 0); jacobian(&p, v, low, d, J, 0);
        bad = inverse(J, R, I); last = step; step = 0;
        for (int i = 0; i < N && !bad; i++) {
            double r = 0, m = 0;
            for (int j = 0; j < N; j++) { const Series *f = v + out[j]; r += R[i][j] * f->r[0] - I[i][j] * f->i[0]; m += R[i][j] * f->i[0] + I[i][j] * f->r[0]; }
            u[i].r[0] -= r; u[i].i[0] -= m; step = fmax(step, hypot(r, m));
        }
        bad |= !(step < 1e3);
    }
    bad |= !(step < 1e-9);
    for (int i = 0; i < N; i++) { x[2 * i] = u[i].r[0]; x[2 * i + 1] = u[i].i[0]; }
    if (gx > 0 && !bad) {
        for (int i = 0; i < 3; i++) z[i].r[1 + i] = half[i];
        for (int s = 1; s <= gx + 2; s++) {                              /* step s makes the coefficients of degree s right */
            const int g = s < gx ? s : gx;
            run(&p, z, v, low, g);
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { const Series *f = v + out[j]; for (int q = 0; q < CO[g]; q++) { u[i].r[q] -= R[i][j] * f->r[q] - I[i][j] * f->i[q]; u[i].i[q] -= R[i][j] * f->i[q] + I[i][j] * f->r[q]; } }
        }
        run(&p, z, v, low, gy); jacobian(&p, v, low, d, J, gy);
        for (int i = 0; i < N * N; i++) constant(W + i, R[i / N][i % N], I[i / N][i % N], NM);
        for (int s = 0; s < 4; s++) {                                    /* W <- W (2 - J W): right up to degree 1, 3, 7 */
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { Series *o = P + i * N + j; constant(o, 2 * (i == j), 0, CO[gy]); for (int l = 0; l < N; l++) { product(&t, J + i * N + l, W + l * N + j, gy); combine(o, 1, o, -1, &t, CO[gy]); } }
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { Series *o = Q + i * N + j; constant(o, 0, 0, CO[gy]); for (int l = 0; l < N; l++) { product(&t, W + i * N + l, P + l * N + j, gy); combine(o, 1, o, 1, &t, CO[gy]); } }
            memcpy(W, Q, sizeof(Series) * N * N);
        }
        for (int i = 0; i < N; i++) for (int q = 0; q < CO[gx]; q++) { *X++ = u[i].r[q]; *X++ = u[i].i[q]; }
        for (int i = 0; i < N * N; i++) for (int q = 0; q < CO[gy]; q++) { *Y++ = W[i].r[q]; *Y++ = W[i].i[q]; }
    }
    return bad;
}
