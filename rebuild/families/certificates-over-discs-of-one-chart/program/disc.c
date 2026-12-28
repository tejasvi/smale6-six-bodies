/* disc.c: a certificate over a disc of masses once more. One line a disc on the standard input: D D3 (degrees) real (1: a disc on the real axis) m3c h3 tR tI h (whole numbers, unit 2^-60)
   and twelve decimal numbers, a start for the solution in the middle of the disc. Output, one line a disc: the coefficients of the six unknowns (six times D3 + 1 rows of D + 1 pairs), then
   those of the inverse of the Jacobian (36 times 3 rows of 3 pairs), whole numbers, unit 2^-60, each first rounded to 53 bits; or the word LOST.
   All arithmetic in long double (x87), one operation after the other, so that every machine gives the same digits.  Build: gcc -O2 disc.c -o disc -lm */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <complex.h>
typedef long double L; typedef long double complex C;
#include "system.h"
#define U60 1152921504606846976.0L
static C mk(L a, L b) { C z; ((L *) &z)[0] = a; ((L *) &z)[1] = b; return z; }
static L ab2(C a) { return creall(a) * creall(a) + cimagl(a) * cimagl(a); }
static C dv(C a, C b) { L n = ab2(b), x = creall(a), y = cimagl(a), p = creall(b), q = cimagl(b); return mk((x * p + y * q) / n, (y * p - x * q) / n); }

/* M x = b for n right sides (columns of B), Gauss with the largest pivot of the column */
static int solve(C M[6][6], C B[6][6], int n) {
    for (int k = 0; k < 6; k++) {
        int p = k; L m = ab2(M[k][k]);
        for (int i = k + 1; i < 6; i++) { L a = ab2(M[i][k]); if (a > m) { m = a; p = i; } }
        if (!(m > 0)) return 0;
        if (p != k) { for (int j = 0; j < 6; j++) { C t = M[k][j]; M[k][j] = M[p][j]; M[p][j] = t; } for (int j = 0; j < n; j++) { C t = B[k][j]; B[k][j] = B[p][j]; B[p][j] = t; } }
        for (int i = k + 1; i < 6; i++) { C f = dv(M[i][k], M[k][k]); for (int j = k + 1; j < 6; j++) M[i][j] = M[i][j] - f * M[k][j]; for (int j = 0; j < n; j++) B[i][j] = B[i][j] - f * B[k][j]; }
    }
    for (int k = 5; k >= 0; k--) for (int j = 0; j < n; j++) { C s = B[k][j]; for (int i = k + 1; i < 6; i++) s = s - M[k][i] * B[i][j]; B[k][j] = dv(s, M[k][k]); }
    return 1;
}
static int newton(C *u, C th, C m3) {
    for (int it = 0, near = 0; it < 60; it++) {
        C F[6], M[6][6], B[6][6]; sysFM(u, th, m3, F, M); for (int i = 0; i < 6; i++) B[i][0] = F[i];
        if (!solve(M, B, 1)) return 0;
        L d = 0, s = 0; for (int i = 0; i < 6; i++) { u[i] = u[i] - B[i][0]; L a = ab2(B[i][0]), b = ab2(u[i]); if (a > d) d = a; if (b > s) s = b; }
        if (!(d < 1e30L)) return 0;
        if (near) return 1;
        if (d < 1e-20L * (1 + s)) near = 1;                 /* one step more, then all digits stand */
    }
    return 0;
}
/* from the middle along a ray, eight steps with the tangent */
static int walk(C *u, C th0, C m30, C th1, C m31) {
    for (int s = 1; s <= 8; s++) {
        C F[6], M[6][6], B[6][6], T[6], G[6], a = th0 + (th1 - th0) * ((s - 1) / 8.0L), b = m30 + (m31 - m30) * ((s - 1) / 8.0L);
        sysFM(u, a, b, F, M); sysT(u, a, b, T, G); for (int i = 0; i < 6; i++) B[i][0] = T[i] * ((th1 - th0) / 8.0L) + G[i] * ((m31 - m30) / 8.0L);
        if (!solve(M, B, 1)) return 0;
        for (int i = 0; i < 6; i++) u[i] = u[i] - B[i][0];
        if (!newton(u, th0 + (th1 - th0) * (s / 8.0L), m30 + (m31 - m30) * (s / 8.0L))) return 0;
    }
    return 1;
}
static void mul(C R[6][6], C A[6][6], C B[6][6]) { for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { C s = A[i][0] * B[0][j]; for (int k = 1; k < 6; k++) s = s + A[i][k] * B[k][j]; R[i][j] = s; } }
static void out(L x) { double d = (double) x; double s = rint(d * 1152921504606846976.0); __int128 v = (__int128) s; char b[48]; int n = 0, g = v < 0; if (g) v = -v; do { b[n++] = '0' + (int) (v % 10); v /= 10; } while (v); putchar(' '); if (g) putchar('-'); while (n) putchar(b[--n]); }
static L CS[41], SN[41];                                    /* cos and sin of 2 pi k / N, N = 4 D + 8, from the first by turning */
static void circle(int N) {
    static const L c40 = 0.98768834059513772619004024769343726L, s40 = 0.15643446504023086901010531946716689L, c56 = 0.993712209893242583533148241947378697L, s56 = 0.111964476103307858468705935272024203L;
    L c = N == 40 ? c40 : c56, s = N == 40 ? s40 : s56; CS[0] = 1; SN[0] = 0;
    for (int k = 1; k <= N / 2; k++) { CS[k] = CS[k - 1] * c - SN[k - 1] * s; SN[k] = SN[k - 1] * c + CS[k - 1] * s; }
}
static C cf[13][4][6];
static void poly(C *u, int D, int D3, L w, L t) { for (int i = 0; i < 6; i++) { C s = 0; for (int j = D; j >= 0; j--) { C r = cf[j][D3][i]; for (int k = D3 - 1; k >= 0; k--) r = r * t + cf[j][k][i]; s = s * w + r; } u[i] = s; } }

int main(void) {
    int D, D3, real; long long m3c, h3, tR, tI, h; L st[12];
    while (scanf("%d %d %d %lld %lld %lld %lld %lld", &D, &D3, &real, &m3c, &h3, &tR, &tI, &h) == 8) {
        for (int i = 0; i < 12; i++) if (scanf("%Lf", &st[i]) != 1) return 2;
        int N = 4 * D + 8; if ((N != 40 && N != 56) || D3 != 3) return 3;
        circle(N); C th = mk(tR / U60, tI / U60), m3 = mk(m3c / U60, 0), uc[6]; L hh = h / U60, hk = h3 / U60;
        for (int i = 0; i < 6; i++) uc[i] = mk(st[2 * i], st[2 * i + 1]);
        int ok = newton(uc, th, m3);
        /* the nodes: the middle and four circles of N points, five values of m3 (zeros of the fifth Chebyshev polynomial) */
        static const L T5[5] = {0.95105651629515357211643933337938L, 0.58778525229247312916870595463907L, 0, -0.58778525229247312916870595463907L, -0.95105651629515357211643933337938L};
        static C g[13][5][6]; memset(g, 0, sizeof g);        /* least squares in w for every value of m3: the powers of w are orthogonal over the circles */
        for (int a = 0; a < 5 && ok; a++) {
            C u[6]; memcpy(u, uc, sizeof u); ok = walk(u, th, m3, th, m3 + hk * T5[a]); for (int i = 0; i < 6; i++) g[0][a][i] = u[i];
            for (int q = 1; q <= 4 && ok; q++) for (int k = 0; k < N && ok; k++) {
                L r = q / 4.0L, x = k <= N / 2 ? CS[k] : CS[N - k], y = k <= N / 2 ? SN[k] : -SN[N - k]; C w = mk(r * x, r * y), cw = mk(r * x, -r * y), p = 1;
                memcpy(u, uc, sizeof u); ok = walk(u, th, m3, th + hh * w, m3 + hk * T5[a]);
                for (int j = 0; j <= D; j++) { for (int i = 0; i < 6; i++) g[j][a][i] = g[j][a][i] + p * u[i]; p = p * cw; }
            }
        }
        if (!ok) { puts("LOST"); continue; }
        for (int j = 0; j <= D; j++) { L n = j == 0; for (int q = 1; q <= 4; q++) { L r = q / 4.0L, p = 1; for (int e = 0; e < 2 * j; e++) p = p * r; n = n + N * p; } for (int a = 0; a < 5; a++) for (int i = 0; i < 6; i++) g[j][a][i] = g[j][a][i] / n; }
        /* least squares in the second variable: degree 3 through five points */
        static L Q[4][5]; static int have = 0;
        if (!have) {
            C A[6][6], B[6][6]; have = 1; memset(B, 0, sizeof B);
            for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) A[i][j] = i == j;
            for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { L s = 0; for (int a = 0; a < 5; a++) { L p = 1; for (int e = 0; e < i + j; e++) p = p * T5[a]; s = s + p; } A[i][j] = s; }
            for (int i = 0; i < 4; i++) for (int a = 0; a < 5; a++) { L p = 1; for (int e = 0; e < i; e++) p = p * T5[a]; B[i][a] = p; }
            if (!solve(A, B, 5)) return 4;
            for (int i = 0; i < 4; i++) for (int a = 0; a < 5; a++) Q[i][a] = creall(B[i][a]);
        }
        for (int j = 0; j <= D; j++) for (int k = 0; k < 4; k++) for (int i = 0; i < 6; i++) { C s = 0; for (int a = 0; a < 5; a++) s = s + g[j][a][i] * Q[k][a]; cf[j][k][i] = s; }
        for (int i = 0; i < 6; i++) for (int k = 0; k < 4; k++) for (int j = 0; j <= D; j++) { out(creall(cf[j][k][i])); if (real) fputs(" 0", stdout); else out(cimagl(cf[j][k][i])); }
        /* the inverse of the Jacobian to second order: divided differences with step 1/1000 of the Jacobian along the polynomials */
        L e = (L) 1e-3; C P[3][3][6][6], X[6][6], Y0[6][6];
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) { C u[6], F[6]; L w = (a - 1) * e, t = (b - 1) * e; poly(u, D, 3, w, t); sysFM(u, th + hh * w, m3 + hk * t, F, P[a][b]); }
        memcpy(X, P[1][1], sizeof X); for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) Y0[i][j] = i == j;
        if (!solve(X, Y0, 6)) { puts(" LOST"); continue; }
        C W[6][6], T[6][6], WW[6][6], TT[6][6], WT[6][6], A[6][6], B[6][6], R[3][3][6][6]; memset(R, 0, sizeof R);
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) {
            W[i][j] = (P[2][1][i][j] - P[0][1][i][j]) / (2 * e); T[i][j] = (P[1][2][i][j] - P[1][0][i][j]) / (2 * e);
            WW[i][j] = (P[2][1][i][j] - 2 * P[1][1][i][j] + P[0][1][i][j]) / (e * e); TT[i][j] = (P[1][2][i][j] - 2 * P[1][1][i][j] + P[1][0][i][j]) / (e * e);
            WT[i][j] = (P[2][2][i][j] - P[2][0][i][j] - P[0][2][i][j] + P[0][0][i][j]) / (4 * e * e);
        }
        C YW[6][6], YT[6][6], S[6][6], V[6][6]; mul(A, Y0, W); mul(YW, A, Y0); mul(B, Y0, T); mul(YT, B, Y0);     /* Y0 W Y0, Y0 T Y0 */
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { R[0][0][i][j] = Y0[i][j]; R[1][0][i][j] = -YW[i][j]; R[0][1][i][j] = -YT[i][j]; }
        mul(S, A, YW); mul(V, Y0, WW); mul(X, V, Y0); for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) R[2][0][i][j] = S[i][j] - 0.5L * X[i][j];
        mul(S, B, YT); mul(V, Y0, TT); mul(X, V, Y0); for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) R[0][2][i][j] = S[i][j] - 0.5L * X[i][j];
        mul(S, A, YT); mul(P[0][0], B, YW); mul(V, Y0, WT); mul(X, V, Y0); for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) R[1][1][i][j] = S[i][j] + P[0][0][i][j] - X[i][j];
        for (int i = 0; i < 6; i++) for (int q = 0; q < 6; q++) for (int k = 0; k < 3; k++) for (int j = 0; j < 3; j++) { out(creall(R[j][k][i][q])); if (real) fputs(" 0", stdout); else out(cimagl(R[j][k][i][q])); }
        putchar('\n');
    }
    return 0;
}
