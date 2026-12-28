/* tiles.c: the numbers of one leaf: a zero of n equations in n complex unknowns over a small box of three parameters, two real ones t1, t2 and
   a complex one p, as polynomials of degree 6, and the inverse of the matrix of derivatives as polynomials of degree 1.

   The box is t1 = c1 + h1 u1, t2 = c2 + h2 u2, p = c3 + h3 u3 with |u1|, |u2|, |u3| <= 1.  The zeros are computed at 49 x 81 points: u1 and u2 at the
   seven zeros of the seventh Chebyshev polynomial, u3 in the middle and at twenty points on each of four circles.  At these points the monomials
   in u3 are orthogonal, and so are the products of Chebyshev polynomials in u1 and u2, so the polynomial that fits best is a sum over the points.
   Coefficients are rounded to whole numbers (2^-32, the inverse 2^-14) and packed: 2 |c| + (1 if c < 0) in 5, 4 or 3 bytes.

   Double precision, every operation written out; compile without contraction (-ffp-contract=off), then every processor gives the same numbers. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { NODES = 7, ANGLES = 20, RINGS = 4, DEGREE = 6, MOST = 10, MAXNODES = 4000 };
typedef struct { double re, im; } Z;
static inline Z add(Z a, Z b) { return (Z){a.re + b.re, a.im + b.im}; }
static inline Z sub(Z a, Z b) { return (Z){a.re - b.re, a.im - b.im}; }
static inline Z mul(Z a, Z b) { return (Z){a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static inline Z over(Z a, Z b) { const double q = b.re * b.re + b.im * b.im; return (Z){(a.re * b.re + a.im * b.im) / q, (a.im * b.re - a.re * b.im) / q}; }
static inline double size(Z a) { const double r = fabs(a.re), i = fabs(a.im); return r > i ? r : i; }

/* cos((2 k + 1) pi / 14), and cos and sin of k pi / 10 */
static const double NODE[NODES] = {0x1.f329c0558e969p-1, 0x1.904c37505de4bp-1, 0x1.bc4c04d71abc1p-2, 0.0, -0x1.bc4c04d71abc1p-2, -0x1.904c37505de4bp-1, -0x1.f329c0558e969p-1};
static const double C10[6] = {1.0, 0x1.e6f0e134454ffp-1, 0x1.9e3779b97f4a8p-1, 0x1.2cf2304755a5ep-1, 0x1.3c6ef372fe950p-2, 0.0};
static double cosine(int k) { k = ((k % 20) + 20) % 20; if (k > 10) k = 20 - k; return k <= 5 ? C10[k] : -C10[10 - k]; }
static const double RADIUS[RINGS] = {0.25, 0.5, 0.75, 1.0};

/* the straight-line program: operation, two operands */
typedef struct { int n, count; const signed char *op; const int32_t *a, *b; const double *value; const int32_t *rows, *slopes; } Program;

static void evaluate(const Program *P, const Z *z, Z t1, Z t2, Z p, Z *v)
{
    for (int i = 0; i < P->count; i++) {
        const int a = P->a[i], b = P->b[i];
        switch (P->op[i]) {
        case 0: v[i] = (Z){P->value[i], 0}; break;
        case 1: v[i] = z[a]; break;
        case 2: v[i] = a == 0 ? t1 : a == 1 ? t2 : p; break;
        case 3: v[i] = add(v[a], v[b]); break;
        case 4: v[i] = sub(v[a], v[b]); break;
        case 5: v[i] = mul(v[a], v[b]); break;
        default: v[i] = (Z){-v[a].re, -v[a].im};
        }
    }
}

/* L U = M with exchanges of rows; 0 when a pivot vanishes */
static int factor(int n, Z M[MOST][MOST], int *row)
{
    for (int j = 0; j < n; j++) {
        int p = j;
        double best = -1;
        for (int i = j; i < n; i++) { const double s = M[i][j].re * M[i][j].re + M[i][j].im * M[i][j].im; if (s > best) best = s, p = i; }
        if (!(best > 0)) return 0;
        row[j] = p;
        if (p != j) for (int k = 0; k < n; k++) { const Z t = M[j][k]; M[j][k] = M[p][k]; M[p][k] = t; }
        for (int i = j + 1; i < n; i++) {
            const Z q = M[i][j] = over(M[i][j], M[j][j]);
            for (int k = j + 1; k < n; k++) M[i][k] = sub(M[i][k], mul(q, M[j][k]));
        }
    }
    return 1;
}

static void back(int n, Z M[MOST][MOST], const int *row, Z *x)
{
    for (int j = 0; j < n; j++) if (row[j] != j) { const Z t = x[j]; x[j] = x[row[j]]; x[row[j]] = t; }
    for (int i = 0; i < n; i++) for (int k = 0; k < i; k++) x[i] = sub(x[i], mul(M[i][k], x[k]));
    for (int i = n - 1; i >= 0; i--) { for (int k = i + 1; k < n; k++) x[i] = sub(x[i], mul(M[i][k], x[k])); x[i] = over(x[i], M[i][i]); }
}

static void derivatives(const Program *P, const Z *v, Z M[MOST][MOST])
{
    for (int i = 0; i < P->n; i++) for (int j = 0; j < P->n; j++) { const int e = P->slopes[i * P->n + j]; M[i][j] = e < 0 ? (Z){0, 0} : v[e]; }
}

/* Newton's method: 0 when it does not come to rest; then one more step */
static int newton(const Program *P, Z *z, Z t1, Z t2, Z p, Z *v)
{
    const int n = P->n;
    int row[MOST], last = 0;
    Z M[MOST][MOST], d[MOST];
    for (int k = 0; k < 60; k++) {
        evaluate(P, z, t1, t2, p, v);
        derivatives(P, v, M);
        for (int i = 0; i < n; i++) d[i] = v[P->rows[i]];
        if (!factor(n, M, row)) return 0;
        back(n, M, row, d);
        double step = 0, most = 0;
        for (int i = 0; i < n; i++) { const double s = size(d[i]), m = size(z[i]); if (!(s <= 1e100)) return 0; if (s > step) step = s; if (m > most) most = m; }
        const double f = step > 0.2 * (1 + most) ? 0.2 * (1 + most) / step : 1;
        for (int i = 0; i < n; i++) z[i] = (Z){z[i].re - f * d[i].re, z[i].im - f * d[i].im};
        if (last) return 1;
        if (step < 1e-11 * (1 + most)) last = 1;
    }
    return 0;
}

/* the best polynomial of a given degree for values f[7][7][81]: coefficients of u1^a u2^b u3^c, a + b + c <= degree, in the order of growing degree, a, b */
static const int CHEB[7][7] = {{1}, {0, 1}, {-1, 0, 2}, {0, -3, 0, 4}, {1, 0, -8, 0, 8}, {0, 5, 0, -20, 0, 16}, {-1, 0, 18, 0, -48, 0, 32}};
static void fit(int degree, const Z *f, int stride, Z *out)
{
    static _Thread_local double T[7][NODES];
    static _Thread_local int ready = 0;
    static _Thread_local Z U[1 + RINGS * ANGLES][DEGREE + 1];
    static _Thread_local double weight[DEGREE + 1];
    if (!ready) {
        for (int k = 0; k < NODES; k++) { T[0][k] = 1; T[1][k] = NODE[k]; for (int i = 2; i < 7; i++) T[i][k] = 2 * NODE[k] * T[i - 1][k] - T[i - 2][k]; }
        for (int c = 0; c <= DEGREE; c++) {
            U[0][c] = (Z){c == 0, 0};
            weight[c] = c == 0;
            for (int r = 0; r < RINGS; r++) {
                double q = 1;
                for (int k = 0; k < c; k++) q *= RADIUS[r];
                for (int a = 0; a < ANGLES; a++) U[1 + r * ANGLES + a][c] = (Z){q * cosine(a * c), -q * cosine(a * c - 5)};       /* conj(u3^c) */
                weight[c] += ANGLES * q * q;
            }
        }
        ready = 1;
    }
    Z m[DEGREE + 1][7][7];
    memset(m, 0, sizeof m);
    for (int c = 0; c <= degree; c++) {
        Z g[NODES][NODES], h[7][NODES], d[7][7];
        for (int k = 0; k < NODES; k++) for (int l = 0; l < NODES; l++) {
            Z s = {0, 0};
            for (int q = 0; q < 1 + RINGS * ANGLES; q++) s = add(s, mul(U[q][c], f[((k * NODES + l) * (1 + RINGS * ANGLES) + q) * (size_t)stride]));
            g[k][l] = (Z){s.re / weight[c], s.im / weight[c]};
        }
        for (int i = 0; i <= degree - c; i++) for (int l = 0; l < NODES; l++) {
            Z s = {0, 0};
            for (int k = 0; k < NODES; k++) s.re += T[i][k] * g[k][l].re, s.im += T[i][k] * g[k][l].im;
            h[i][l] = (Z){s.re * (i ? 2 : 1) / 7, s.im * (i ? 2 : 1) / 7};
        }
        for (int i = 0; i <= degree - c; i++) for (int j = 0; i + j <= degree - c; j++) {
            Z s = {0, 0};
            for (int l = 0; l < NODES; l++) s.re += T[j][l] * h[i][l].re, s.im += T[j][l] * h[i][l].im;
            d[i][j] = (Z){s.re * (j ? 2 : 1) / 7, s.im * (j ? 2 : 1) / 7};
        }
        for (int i = 0; i <= degree - c; i++) for (int j = 0; i + j <= degree - c; j++)
            for (int a = 0; a <= i; a++) for (int b = 0; b <= j; b++) {
                const double w = (double)CHEB[i][a] * CHEB[j][b];
                m[c][a][b].re += w * d[i][j].re;
                m[c][a][b].im += w * d[i][j].im;
            }
    }
    int at = 0;
    for (int g = 0; g <= degree; g++) for (int a = 0; a <= g; a++) for (int b = 0; a + b <= g; b++) out[at++] = m[g - a - b][a][b];
}

static uint8_t *put(uint8_t *o, double v, double unit, int bytes, int64_t change, int *bad)
{
    const int64_t c = (int64_t)rint(v * unit) + change;
    const uint64_t q = 2 * (uint64_t)(c < 0 ? -c : c) + (c < 0);
    if (q >> (8 * bytes)) *bad = 1;
    for (int i = 0; i < bytes; i++) o[i] = (uint8_t)(q >> (8 * i));
    return o + bytes;
}

/* box: c1, h1, c2, h2, re c3, im c3, h3 over 2^24; start: a zero near the middle; steps: how many steps from there to the middle of the discs;
   change: differences to be added to the whole numbers (0 = none).  Results: centre (n * 552 bytes), slopes (n * n * 24 bytes).  Returns 0 when all went well */
int leaf(int n, int count, const signed char *op, const int32_t *a, const int32_t *b, const double *value, const int32_t *rows, const int32_t *slopes,
         const int64_t *box, const double *start, int steps, const int32_t *change, uint8_t *centre, uint8_t *inverse)
{
    const Program P = {n, count, op, a, b, value, rows, slopes};
    const double one = 16777216.0, c1 = box[0] / one, h1 = box[1] / one, c2 = box[2] / one, h2 = box[3] / one, h3 = box[6] / one;
    const Z c3 = {box[4] / one, box[5] / one};
    const int points = NODES * NODES * (1 + RINGS * ANGLES);
    Z *f = malloc(sizeof(Z) * points * n), *y = malloc(sizeof(Z) * points * n * n), *v = malloc(sizeof(Z) * (count + 1)), out[84];
    int bad = !f || !y || !v;
    for (int k = 0; !bad && k < NODES; k++) for (int l = 0; !bad && l < NODES; l++) {
        Z z[MOST], ring[ANGLES][MOST];
        for (int i = 0; i < n; i++) z[i] = (Z){start[2 * i], start[2 * i + 1]};
        for (int s = 1; !bad && s <= steps; s++)
            bad = !newton(&P, z, (Z){c1 + h1 * NODE[k] * s / steps, 0}, (Z){c2 + h2 * NODE[l] * s / steps, 0}, c3, v);
        for (int q = 0; !bad && q < 1 + RINGS * ANGLES; q++) {
            const Z t1 = {c1 + h1 * NODE[k], 0}, t2 = {c2 + h2 * NODE[l], 0};
            Z p = c3, *w = z;
            if (q) {
                const int r = (q - 1) / ANGLES, g = (q - 1) % ANGLES;
                w = ring[g];
                for (int s = 1; !bad && s <= steps; s++) {
                    if (r == 0 && s == 1) memcpy(w, z, sizeof(Z) * n);
                    const double u = (r ? RADIUS[r - 1] : 0) + (RADIUS[r] - (r ? RADIUS[r - 1] : 0)) * s / steps;
                    p = (Z){c3.re + h3 * (u * cosine(g)), c3.im + h3 * (u * cosine(g - 5))};
                    bad = !newton(&P, w, t1, t2, p, v);
                }
            }
            const size_t at = (size_t)(k * NODES + l) * (1 + RINGS * ANGLES) + q;
            int row[MOST];
            Z M[MOST][MOST], x[MOST];
            evaluate(&P, w, t1, t2, p, v);
            derivatives(&P, v, M);
            if (!factor(n, M, row)) bad = 1;
            for (int j = 0; !bad && j < n; j++) {
                for (int i = 0; i < n; i++) x[i] = (Z){i == j, 0};
                back(n, M, row, x);
                for (int i = 0; i < n; i++) y[at * n * n + i * n + j] = x[i];
            }
            for (int i = 0; i < n; i++) f[at * n + i] = w[i];
        }
    }
    int at = 0;
    uint8_t *o = centre;
    for (int i = 0; !bad && i < n; i++) {
        fit(DEGREE, f + i, n, out);
        for (int part = 0; part < 2; part++) for (int t = 0, g = 0; g <= DEGREE; g++) for (int q = 0; q < (g + 1) * (g + 2) / 2; q++, t++, at++)
            o = put(o, part ? out[t].im : out[t].re, 4294967296.0, g <= 1 ? 5 : g <= 3 ? 4 : 3, change ? change[at] : 0, &bad);
    }
    o = inverse;
    for (int i = 0; !bad && i < n * n; i++) {
        fit(1, y + i, n * n, out);
        for (int part = 0; part < 2; part++) for (int t = 0; t < 4; t++, at++) o = put(o, part ? out[t].im : out[t].re, 16384.0, 3, change ? change[at] : 0, &bad);
    }
    free(f); free(y); free(v);
    return bad;
}
