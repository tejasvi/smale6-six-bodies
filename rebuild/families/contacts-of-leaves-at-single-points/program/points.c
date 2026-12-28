/* points.c: the numbers of the certificates at single points.   points CHART < INPUT > OUTPUT

   A certificate says that nine equations in nine complex unknowns have a solution near x at one point of the three parameters.  Its numbers are x and the inverse of the matrix of
   derivatives at x, both times 2^40 and rounded.  x is found by Newton's method in doubles.  CHART (data/chart.txt) holds the nine equations as one list of steps, one line a step:
   0 re im (a constant), 1 k (variable k: 0 to 2 the parameters, 3 to 11 the unknowns), 2 a (minus), 3 a b (sum), 4 a b (difference), 5 a b (product); the last line names the nine results.

   INPUT, one line a point:   the three parameters;   s, how many points back in this input the start of Newton's method lies, or 0;   if s = 0: b and 18 whole numbers, the start in
   units of 2^-b;   n and n pairs "k u": part k of x (0 to 8 real, 9 to 17 imaginary parts) is moved by u units in its last place;   m and m pairs "i v": v is added to number i.
   OUTPUT, one line a point:  18 + 162 whole numbers: real parts of x, imaginary parts, then the inverse row by row, real parts, imaginary parts.

   The solutions near a fold depend on the last bits of x, and these depend on the way on which Newton's method came to them; that is what the pairs "k u" and "i v" are for.
   Every step is a single operation on doubles in a fixed order (compile without contraction of products and sums): the digits are the same on every machine. */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { N = 9, P = 3, STEPS = 4096, M = 2 * N + 2 * N * N, POINTS = 4096 };
typedef struct { double r, i; } cx;
static int steps, result[N], code[STEPS], A[STEPS], B[STEPS]; static cx constant[STEPS], V[STEPS], G[STEPS][N]; static char moves[STEPS];

static cx mul(cx a, cx b) { cx c = { a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r }; return c; }
static cx add(cx a, cx b) { cx c = { a.r + b.r, a.i + b.i }; return c; }
static cx sub(cx a, cx b) { cx c = { a.r - b.r, a.i - b.i }; return c; }
static cx neg(cx a) { cx c = { -a.r, -a.i }; return c; }
static double size(cx a) { return a.r * a.r + a.i * a.i; }
static cx inverse(cx b) {                                                   /* 1 / b, the larger part of b first (R. L. Smith, 1962) */
    cx c; double t, d;
    if (fabs(b.r) >= fabs(b.i)) { t = b.i / b.r; d = b.r + b.i * t; c.r = 1 / d; c.i = -t / d; } else { t = b.r / b.i; d = b.r * t + b.i; c.r = t / d; c.i = -1 / d; }
    return c;
}
static void equations(const double *p, const cx *x) {                       /* values V and derivatives G of all steps */
    static const cx zero;
    for (int k = 0; k < steps; k++) {
        int a = A[k], b = B[k], j, u = code[k] > 1 && moves[a], v = code[k] > 2 && moves[b]; moves[k] = u || v;
        if (code[k] == 0) V[k] = constant[k];
        else if (code[k] == 1) {
            if (a < P) { V[k].r = p[a]; V[k].i = 0; } else { V[k] = x[a - P]; moves[k] = 1; for (j = 0; j < N; j++) { G[k][j] = zero; G[k][j].r = j == a - P; } }
        } else if (code[k] == 2) { V[k] = neg(V[a]); if (u) for (j = 0; j < N; j++) G[k][j] = neg(G[a][j]); }
        else if (code[k] == 3) { V[k] = add(V[a], V[b]); for (j = 0; j < N; j++) if (u || v) G[k][j] = !v ? G[a][j] : !u ? G[b][j] : add(G[a][j], G[b][j]); }
        else if (code[k] == 4) { V[k] = sub(V[a], V[b]); for (j = 0; j < N; j++) if (u || v) G[k][j] = !v ? G[a][j] : !u ? neg(G[b][j]) : sub(G[a][j], G[b][j]); }
        else { V[k] = mul(V[a], V[b]); for (j = 0; j < N; j++) if (u || v) G[k][j] = !u ? mul(V[a], G[b][j]) : !v ? mul(V[b], G[a][j]) : add(mul(V[b], G[a][j]), mul(V[a], G[b][j])); }
    }
}
static int solve(cx Q[N][2 * N], int m) {                                   /* Gauss and Jordan; the pivot is the largest entry of its column, the first one of equal ones */
    for (int c = 0; c < N; c++) {
        int p = c; for (int r = c + 1; r < N; r++) if (size(Q[r][c]) > size(Q[p][c])) p = r;
        if (size(Q[p][c]) == 0) return 0;
        for (int j = 0; j < m; j++) { cx t = Q[c][j]; Q[c][j] = Q[p][j]; Q[p][j] = t; }
        cx q = inverse(Q[c][c]); for (int j = 0; j < m; j++) Q[c][j] = mul(Q[c][j], q);
        for (int r = 0; r < N; r++) if (r != c && size(Q[r][c]) != 0) { cx f = Q[r][c]; for (int j = 0; j < m; j++) Q[r][j] = sub(Q[r][j], mul(f, Q[c][j])); }
    }
    return 1;
}
static void matrix(cx Q[N][2 * N]) { static const cx zero; for (int r = 0; r < N; r++) for (int j = 0; j < N; j++) Q[r][j] = moves[result[r]] ? G[result[r]][j] : zero; }
static int newton(const double *p, cx *x) {
    static cx Q[N][2 * N]; double m = 1, s = 1;
    for (int n = 0; n < 40; n++) {
        equations(p, x); matrix(Q); for (int r = 0; r < N; r++) Q[r][N] = neg(V[result[r]]);
        if (!solve(Q, N + 1)) return 0;
        m = 0; s = 1;
        for (int j = 0; j < N; j++) { x[j] = add(x[j], Q[j][N]); if (size(Q[j][N]) > m) m = size(Q[j][N]); if (size(x[j]) > s) s = size(x[j]); }
        if (!(m < 1e12)) return 0;
        if (m < 1e-28 * s) return 1;
    }
    return m < 1e-20 * s;
}
static int numbers(const double *p, const cx *x, double *y) {               /* the 180 numbers, not yet rounded */
    static cx Q[N][2 * N]; equations(p, x); matrix(Q);
    for (int r = 0; r < N; r++) for (int j = 0; j < N; j++) { Q[r][N + j].r = r == j; Q[r][N + j].i = 0; }
    if (!solve(Q, 2 * N)) return 0;
    for (int j = 0; j < N; j++) { y[j] = x[j].r * 0x1p40; y[N + j] = x[j].i * 0x1p40; }
    for (int r = 0; r < N; r++) for (int j = 0; j < N; j++) { y[2 * N + N * r + j] = Q[r][N + j].r * 0x1p40; y[2 * N + N * N + N * r + j] = Q[r][N + j].i * 0x1p40; }
    return 1;
}
static double *part(cx *x, int k) { return k < N ? &x[k].r : &x[k - N].i; }
static double moved(double v, long u) { int64_t b; if (v == 0 || u == 0) return v; memcpy(&b, &v, 8); b += v > 0 ? u : -u; memcpy(&v, &b, 8); return v; }
static int chart(const char *name) {
    FILE *f = fopen(name, "r"); if (!f || fscanf(f, "%d", &steps) != 1 || steps > STEPS) return 0;
    for (int k = 0; k < steps; k++) {
        if (fscanf(f, "%d", &code[k]) != 1) return 0;
        if (code[k] == 0 ? fscanf(f, "%la %la", &constant[k].r, &constant[k].i) != 2 : code[k] < 3 ? fscanf(f, "%d", &A[k]) != 1 : fscanf(f, "%d %d", &A[k], &B[k]) != 2) return 0;
    }
    for (int k = 0; k < N; k++) if (fscanf(f, "%d", &result[k]) != 1) return 0;
    fclose(f); return 1;
}
#ifndef FIT
int main(int argc, char **argv) {
    static cx old[POINTS][N]; double p[P], y[M]; int64_t w[M]; int s, b, n, k; long u;
    if (argc < 2 || !chart(argv[1])) { fputs("points: the chart was not read\n", stderr); return 2; }
    for (int at = 0; scanf("%la %la %la %d", &p[0], &p[1], &p[2], &s) == 4; at++) {
        if (at >= POINTS || s < 0 || s > at) return 3;
        cx *x = old[at];
        if (s) memcpy(x, old[at - s], sizeof old[at]);
        else { if (scanf("%d", &b) != 1) return 3; for (int j = 0; j < 2 * N; j++) { if (scanf("%ld", &u) != 1) return 3; *part(x, j) = ldexp((double)u, -b); } }
        if (!newton(p, x)) return 4;
        if (scanf("%d", &n) != 1) return 3;
        while (n-- > 0) { if (scanf("%d %ld", &k, &u) != 2 || k < 0 || k >= 2 * N) return 3; *part(x, k) = moved(*part(x, k), u); }
        if (!numbers(p, x, y)) return 4;
        for (k = 0; k < M; k++) { if (!(fabs(y[k]) < 0x1p62)) return 4; w[k] = (int64_t)nearbyint(y[k]); }
        if (scanf("%d", &n) != 1) return 3;
        while (n-- > 0) { if (scanf("%d %ld", &k, &u) != 2 || k < 0 || k >= M) return 3; w[k] += u; }
        for (k = 0; k < M; k++) printf(k ? " %lld" : "%lld", (long long)w[k]);
        putchar('\n');
    }
    return feof(stdin) ? 0 : 3;
}
#endif
