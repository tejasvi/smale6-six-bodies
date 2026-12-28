/* corner.c: the six equations of a corner chart, a root of them followed over boxes in two parameters, and the numbers of a leaf:
   the quadratic polynomial that fits the root at nine points of the box, and the inverse of the matrix of derivatives in its middle.
   The equations are power series in the parameter t, six terms and an exact rest; every sum has the order in which it is written here.
   Compile without fused products of the compiler's own (-ffp-contract=off): the last digits follow the order of the operations. */
#include <math.h>
#include <stdint.h>
#include <string.h>
#define N 6
#define K 6
typedef struct { double r, i; } C;
typedef C Jet[K + 1];
void solve_complex(int n, const C *A, const C *b, C *x, int form);
void inverse_complex(int n, const C *A, C *out, int form);
void fit(double *column);
static const C Z = {0, 0};
static inline C mu(C a, C b) { return (C){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C ad(C a, C b) { return (C){a.r + b.r, a.i + b.i}; }
static inline C su(C a, C b) { return (C){a.r - b.r, a.i - b.i}; }
static inline C re(double x, C a) { return (C){x * a.r, x * a.i}; }
static inline C ne(C a) { return (C){-a.r, -a.i}; }

/* the program of the equations: steps (kind, a, b) on the nine inputs, which come first */
enum { PRODUCT, SUM, DIFFERENCE, NEGATIVE, SHIFT, NUMBER, UNKNOWN };
#define INPUTS 9
#define MOST 160
static int steps, prog[MOST][3], rows[N];
static C numbers[32], OM;
void set_program(int n, const int *p, const int *r, int m, const double *ab)
{
    steps = n;
    memcpy(prog, p, n * sizeof prog[0]);
    memcpy(rows, r, sizeof rows);
    OM = (C){-0.5, sqrt(3.) / 2};
    for (int k = 0; k < m; k++) numbers[k] = (C){ab[2 * k] + ab[2 * k + 1] * OM.r, ab[2 * k + 1] * OM.i};
}
static void times(double t, const C *x, const C *y, C *o)
{
    C c[K + 1], s;
    for (int n = 0; n < K; n++) {
        s = Z;
        for (int i = 0; i <= n; i++) s = ad(s, mu(x[i], y[n - i]));
        o[n] = s;
    }
    for (int m = 0; m <= K; m++) {
        s = Z;
        for (int i = m + 1; i < K; i++) s = ad(s, mu(x[i], y[K + m - i]));
        if (m < K) { s = ad(s, mu(x[K], y[m])); s = ad(s, mu(x[m], y[K])); }
        else s = ad(s, mu(x[K], y[K]));
        c[m] = s;
    }
    s = c[K];
    for (int m = K - 1; m >= 0; m--) s = ad(c[m], re(t, s));
    o[K] = s;
}
static C value(double t, const C *x) { C s = x[K]; for (int m = K - 1; m >= 0; m--) s = ad(x[m], re(t, s)); return s; }
static void set(C *x, C a0, C a1, C a2, C a4, C a5) { x[0] = a0; x[1] = a1; x[2] = a2; x[3] = Z; x[4] = a4; x[5] = a5; x[6] = Z; }
static void run(double u, double t, const C *y, Jet *v)
{
    const C one = {1, 0}, om2 = {-1 - OM.r, -OM.i}, w = {2 * OM.r + 1, 2 * OM.i};
    set(v[0], OM, Z, Z, re(0.5, y[0]), re(0.5, y[1]));
    set(v[1], om2, Z, Z, re(-0.5, y[0]), re(0.5, y[1]));
    set(v[2], OM, y[2], Z, Z, Z);
    set(v[3], om2, Z, y[3], Z, Z);
    set(v[4], OM, Z, y[4], Z, Z);
    set(v[5], Z, mu(w, y[2]), y[5], Z, Z);
    set(v[6], one, Z, Z, Z, (C){-u, 0});
    set(v[7], one, Z, Z, Z, (C){-1, 0});
    set(v[8], one, Z, Z, Z, Z);
    for (int s = 0; s < steps; s++) {
        const int *p = prog[s];
        C *o = v[INPUTS + s];
        const C *a = v[p[1]], *b = v[p[2]];
        switch (p[0]) {
        case PRODUCT: times(t, a, b, o); break;
        case SUM: for (int k = 0; k <= K; k++) o[k] = ad(a[k], b[k]); break;
        case DIFFERENCE: for (int k = 0; k <= K; k++) o[k] = su(a[k], b[k]); break;
        case NEGATIVE: for (int k = 0; k <= K; k++) o[k] = ne(a[k]); break;
        case SHIFT: for (int k = 0; k < K; k++) o[k] = a[k + 1]; o[K] = Z; break;
        case NUMBER: for (int k = 0; k <= K; k++) o[k] = mu(numbers[p[2]], a[k]); break;
        case UNKNOWN: for (int k = 0; k <= K; k++) o[k] = mu(y[p[2]], a[k]); break;
        }
    }
}
void equations(double u, double t, const C *y, C *f) { Jet v[INPUTS + MOST]; run(u, t, y, v); for (int i = 0; i < N; i++) f[i] = value(t, v[rows[i]]); }
/* derivatives, by rows */
void derivatives(double u, double t, const C *y, C *J)
{
    Jet v[INPUTS + MOST], d[INPUTS + MOST], q;
    run(u, t, y, v);
    for (int k = 0; k < N; k++) {
        C e[N];
        const C w = {2 * OM.r + 1, 2 * OM.i};
        for (int i = 0; i < N; i++) e[i] = (C){i == k, 0};
        memset(d, 0, INPUTS * sizeof d[0]);
        d[0][4] = re(0.5, e[0]); d[0][5] = re(0.5, e[1]);
        d[1][4] = re(-0.5, e[0]); d[1][5] = re(0.5, e[1]);
        d[2][1] = e[2]; d[3][2] = e[3]; d[4][2] = e[4]; d[5][1] = mu(w, e[2]); d[5][2] = e[5];
        for (int s = 0; s < steps; s++) {
            const int *p = prog[s];
            C *o = d[INPUTS + s];
            const C *a = d[p[1]], *b = d[p[2]];
            switch (p[0]) {
            case PRODUCT: times(t, a, v[p[2]], o); times(t, v[p[1]], b, q); for (int i = 0; i <= K; i++) o[i] = ad(o[i], q[i]); break;
            case SUM: for (int i = 0; i <= K; i++) o[i] = ad(a[i], b[i]); break;
            case DIFFERENCE: for (int i = 0; i <= K; i++) o[i] = su(a[i], b[i]); break;
            case NEGATIVE: for (int i = 0; i <= K; i++) o[i] = ne(a[i]); break;
            case SHIFT: for (int i = 0; i < K; i++) o[i] = a[i + 1]; o[K] = Z; break;
            case NUMBER: for (int i = 0; i <= K; i++) o[i] = mu(numbers[p[2]], a[i]); break;
            case UNKNOWN: for (int i = 0; i <= K; i++) o[i] = ad(mu(e[p[2]], v[p[1]][i]), mu(y[p[2]], a[i])); break;
            }
        }
        for (int i = 0; i < N; i++) J[i * N + k] = value(t, d[rows[i]]);
    }
}
static double largest(const C *v) { double m = 0; for (int i = 0; i < N; i++) { const double a = hypot(v[i].r, v[i].i); if (!(a <= m)) m = a; } return m; }
/* Newton's method until the steps are as small as rounding makes them; 0: no root */
int newton(double u, double t, C *y)
{
    C f[N], J[N * N], d[N];
    double before = -1;
    for (int it = 0; it < 40; it++) {
        derivatives(u, t, y, J);
        equations(u, t, y, f);
        for (int i = 0; i < N; i++) f[i] = ne(f[i]);
        solve_complex(N, J, f, d, 1);
        for (int i = 0; i < N; i++) y[i] = ad(y[i], d[i]);
        const double n = largest(d), s = 1 + largest(y);
        if (n <= 1e-15 * s || (before >= 0 && n <= 1e-11 * s && n >= 0.5 * before)) break;
        before = n;
    }
    equations(u, t, y, f);
    return largest(f) < 1e-9;
}
/* the root moved from one point of the parameters to another in equal steps */
int follow(double u0, double t0, double u1, double t1, int n, C *y)
{
    for (int k = 1; k <= n; k++) { const double a = (double)k / n; if (!newton(u0 + a * (u1 - u0), t0 + a * (t1 - t0), y)) return 0; }
    return 1;
}
/* numbers of the leaf over the box (centre, half width of u, of t, in units of 2^-60), y = root near its middle: 36 coefficients, 36 entries of the inverse, as doubles.
   later = 1: the derivatives are taken at y itself, not at the root that Newton's method finds from there */
int leaf(const int64_t *box, const C *y, int later, double *out)
{
    C at[9][N], J[N * N], inv[N * N];
    for (int p = 0; p < 9; p++) {
        const double u = (double)(box[0] + box[1] * (p / 3 - 1)) * 0x1p-60, t = (double)(box[2] + box[3] * (p % 3 - 1)) * 0x1p-60;
        memcpy(at[p], y, sizeof at[p]);
        if (!newton(u, t, at[p])) return 0;
        if (p == 4) derivatives(u, t, later ? y : at[p], J);
    }
    for (int i = 0; i < N; i++) for (int s = 0; s < 2; s++) {
        double c[9];
        for (int p = 0; p < 9; p++) c[p] = s ? at[p][i].i : at[p][i].r;
        fit(c);
        for (int k = 0; k < 6; k++) out[2 * (k * N + i) + s] = c[k];
    }
    inverse_complex(N, J, inv, 1);
    memcpy(out + 72, inv, sizeof inv);
    return 1;
}
