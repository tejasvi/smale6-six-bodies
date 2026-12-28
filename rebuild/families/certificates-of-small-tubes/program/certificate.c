/* certificate.c: the numbers of a certificate, computed from its box and its zero.

   A certificate says: over one box of the three mass ratios (m1, m2, m3 over m0) the ten base equations in ten complex unknowns
   (Z10 in the Lean files) have one zero, and no second, in a tube around a given polynomial curve.  It holds the box, the zero at the centre of the box, a polynomial of
   degree 6 for the zero over the box and a linear approximation of the inverse Jacobi matrix.  The last two are functions of
   the first two; this program computes them.  The last digits count: they are part of the text of the Lean file.  So the order
   of the operations is fixed and no operations may be joined (-ffp-contract=off).  exp, log, pow, sin, cos, atan2 and log1p are those of
   the GNU C library on a processor with fused multiply-add; compared: 2.36 to 2.44.

   cc -O2 -ffp-contract=off -o certificate certificate.c -lm
   certificate RECORDS FIRST COUNT      writes for every record 2,520 doubles (see put_out) to the standard output
   certificate test                     do the functions of this system give the same last digits as ours? (0 = yes, 5 = no)

   A record has 440 bytes: kind (0 or 1), version (1 or 2), 2 bytes: which of the 10 unknowns are zero on the whole branch (kind 1),
   3 bytes: to which of the 20 radii 2^64 has to be added, 1 byte for write_lean.py (how much wider the box was made); G (9 bytes), E (30 bytes), 1 byte 0; the chart (3 doubles),
   the box (6 doubles: low ends, high ends), the zero at the centre (10 complex numbers), then the 20 radii (8 bytes each). */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <complex.h>
typedef double complex cx;
enum { U = 10, NODES = 343, MONO = 84 };

typedef struct { int kind, version, none; int G[3][3], E[U][3]; double chart[3], lo[3], hi[3]; cx y[U]; } Tube;   /* E = the powers as they stand in the certificate */
typedef struct { cx uc[U]; double rho[3], mid[3], half[3], lam[4]; long kP[6]; cx C[MONO][U], Y[U][U][4]; } Numbers;

/* ---- four functions whose last digits differ from one library to the other, written out here from published formulas, with fused multiply-add where the published certificates had it */
/* the quotient: R. L. Smith, Algorithm 116, Communications of the ACM 5 (1962) */
static cx over(cx z, cx n) { double a = creal(z), b = cimag(z), c = creal(n), d = cimag(n), r, m;
  if (fabs(c) < fabs(d)) { r = c / d; m = fma(c, r, d); return CMPLX(fma(a, r, b) / m, fma(b, r, -a) / m); }
  r = d / c; m = fma(d, r, c); return CMPLX(fma(b, r, a) / m, fma(-a, r, b) / m); }
/* the length of (x, y): C. F. Borges, An improved algorithm for hypot(a, b), arXiv:1904.09481; a^2 + b^2 = 2ab + (a - b)^2 where the two sides are of like size */
static double length(double x, double y) {
  double a = fabs(x), b = fabs(y), d; int e; if (a < b) { d = a; a = b; b = d; }
  if (!isfinite(a + b) || b * 0x1p54 <= a) return a + b;
  if (a > 0x1p400 || a < 0x1p-300) { frexp(a, &e); return ldexp(length(ldexp(a, -e), ldexp(b, -e)), e); }
  d = a - b; return sqrt(2 * b >= a ? fma(2 * b, a, d * d) : fma(a, a, b * b)); }
static double size(cx z) { return length(creal(z), cimag(z)); }
/* a^2 + b^2 - 1 out of five numbers, the squares, their exact rests and -1: always the two smallest are added (N. J. Higham, The accuracy of floating point summation, 1993),
   what each sum loses is kept and added at the end (T. Ogita, S. M. Rump, S. Oishi, Accurate sum and dot product, 2005) */
static double beyond_one(double a, double b) {
  double v[5] = {a * a, b * b, -1}, lost[4], t; v[3] = fma(a, a, -v[0]); v[4] = fma(b, b, -v[1]);
  for (int n = 5; n > 1; n--) { for (int i = 0; i < 2; i++) for (int j = i + 1; j < n; j++) if (fabs(v[j]) < fabs(v[i])) { t = v[i]; v[i] = v[j]; v[j] = t; }
    t = v[1] + v[0]; lost[5 - n] = (v[1] - t) + v[0]; v[0] = t; v[1] = v[n - 1]; }
  return v[0] + lost[3] + lost[2] + lost[1] + lost[0]; }
/* the complex logarithm: W. Kahan, Branch cuts for complex elementary functions (1987); near the unit circle by log1p(|z|^2 - 1) / 2 */
static cx logarithm(cx z) {
  double a = fabs(creal(z)), b = fabs(cimag(z)), d; if (a < b) { d = a; a = b; b = d; }
  int real = b < 0x1p-53, near = a >= 1 ? a < 2 && b < 1 : a >= .5 && (real || fma(b, b, a * a) >= .5);
  double r = near ? log1p(a >= 1 || real ? fma(b, b, (a - 1) * (a + 1)) : beyond_one(a, b)) / 2 : log(length(a, b));
  return CMPLX(r, atan2(cimag(z), creal(z))); }

/* ---- polynomials: monomials of degree <= 6 in three variables, Chebyshev nodes, least squares */
static int EX[MONO][3];
static double NODE[NODES][3], FIT6[MONO][NODES], FIT1[4][NODES];
static void least_squares(int n, int (*ex)[3], double (*P)[NODES]) {
  static double Q[MONO][NODES], R[MONO][MONO]; memset(R, 0, sizeof R);
  for (int i = 0; i < n; i++) {
    for (int g = 0; g < NODES; g++) { double v = 1; for (int k = 0; k < 3; k++) for (int r = 0; r < ex[i][k]; r++) v *= NODE[g][k]; Q[i][g] = v; }
    for (int pass = 0; pass < 2; pass++)
      for (int j = 0; j < i; j++) { double d = 0; for (int g = 0; g < NODES; g++) d += Q[j][g] * Q[i][g]; R[j][i] += d; for (int g = 0; g < NODES; g++) Q[i][g] -= d * Q[j][g]; }
    double nr = 0; for (int g = 0; g < NODES; g++) nr += Q[i][g] * Q[i][g]; nr = sqrt(nr); R[i][i] = nr; for (int g = 0; g < NODES; g++) Q[i][g] /= nr; }
  for (int g = 0; g < NODES; g++)
    for (int i = n - 1; i >= 0; i--) { double v = Q[i][g]; for (int j = i + 1; j < n; j++) v -= R[i][j] * P[j][g]; P[i][g] = v / R[i][i]; } }
static void prepare(void) {
  int n = 0; for (int s = 0; s <= 6; s++) for (int a = 0; a <= s; a++) for (int b = 0; b <= s - a; b++) { EX[n][0] = a; EX[n][1] = b; EX[n][2] = s - a - b; n++; }
  double ch[7]; for (int k = 0; k < 7; k++) ch[k] = cos((2 * k + 1) * M_PI / 14.0);
  int g = 0; for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) { NODE[g][0] = ch[a]; NODE[g][1] = ch[b]; NODE[g][2] = ch[c]; g++; }
  least_squares(MONO, EX, FIT6); int e1[4][3] = {{0,0,0},{0,0,1},{0,1,0},{1,0,0}}; least_squares(4, e1, FIT1); }

/* ---- the ten equations: unknowns d0 .. d3 and six numbers R with R^3 (1 + d_i d_j)^2 = 1; s, a, w = m1^(-1/2), m1 / m2, m2 / m3 */
static const int PAIR[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static int pair_of(int x, int z) { int a = x < z ? x : z, b = x < z ? z : x; for (int q = 0; q < 6; q++) if (PAIR[q][0] == a && PAIR[q][1] == b) return q; return -1; }
static void equations(const cx y[U], double s, double a, double w, cx F[U], cx J[U][U]) {
  const cx *d = y, *R = y + 4; double cw[4] = {a * s * s, a, 1, 1}, cq[6] = {1, 1, w, 1, w, w}; cx W[4];
  for (int i = 0; i < 4; i++) W[i] = cw[i] * d[i];
  if (J) memset(J, 0, sizeof(cx[U][U]));
  F[0] = W[0] + W[1] + W[2] + W[3]; if (J) for (int i = 0; i < 4; i++) J[0][i] = cw[i];
  for (int q = 0; q < 6; q++) { int i = PAIR[q][0], j = PAIR[q][1]; cx o = 1 + cq[q] * d[i] * d[j], r = R[q];
    F[1 + q] = r * r * r * o * o - 1;
    if (J) { cx g = 2 * r * r * r * o * cq[q]; J[1 + q][i] = g * d[j]; J[1 + q][j] = g * d[i]; J[1 + q][4 + q] = 3 * r * r * o * o; } }
  static const int TR[3][3] = {{1,2,3},{2,1,3},{3,1,2}};
  for (int row = 0; row < 3; row++) { int k = TR[row][0], l = TR[row][1], m = TR[row][2], i = 7 + row;
    int q0 = pair_of(0, k), ql = pair_of(k, l), ql0 = pair_of(0, l), qm = pair_of(k, m), qm0 = pair_of(0, m);
    F[i] = (W[0] - W[k]) * R[q0] + W[l] * (R[ql] - R[ql0]) + W[m] * (R[qm] - R[qm0]);
    if (J) { J[i][0] = cw[0] * R[q0]; J[i][k] = -cw[k] * R[q0]; J[i][l] = cw[l] * (R[ql] - R[ql0]); J[i][m] = cw[m] * (R[qm] - R[qm0]);
      J[i][4 + q0] = W[0] - W[k]; J[i][4 + ql] = W[l]; J[i][4 + ql0] = -W[l]; J[i][4 + qm] = W[m]; J[i][4 + qm0] = -W[m]; } } }
static int solve(cx A[U][U], cx *B, int m) {   /* A X = B with m right sides, row by row; A is lost */
  for (int c = 0; c < U; c++) {
    int p = c; double best = size(A[c][c]); for (int r = c + 1; r < U; r++) { double v = size(A[r][c]); if (v > best) { best = v; p = r; } }
    if (!(best > 0) || !isfinite(best)) return 0;
    if (p != c) { for (int k = 0; k < U; k++) { cx t = A[c][k]; A[c][k] = A[p][k]; A[p][k] = t; } for (int k = 0; k < m; k++) { cx t = B[c * m + k]; B[c * m + k] = B[p * m + k]; B[p * m + k] = t; } }
    for (int r = c + 1; r < U; r++) { cx f = over(A[r][c], A[c][c]); if (f == 0) continue; for (int k = c; k < U; k++) A[r][k] -= f * A[c][k]; for (int k = 0; k < m; k++) B[r * m + k] -= f * B[c * m + k]; } }
  for (int c = U - 1; c >= 0; c--) for (int k = 0; k < m; k++) { cx v = B[c * m + k]; for (int j = c + 1; j < U; j++) v -= A[c][j] * B[j * m + k]; B[c * m + k] = over(v, A[c][c]); }
  return 1; }

/* ---- following a zero from one point of the masses to another: Newton steps that stay on the sheet of the square root */
static double step_size(const cx F[U], const cx y[U]) { double ym = 0, mr = 0; for (int i = 0; i < U; i++) if (size(y[i]) > ym) ym = size(y[i]);
  for (int i = 0; i < U; i++) { double r = size(F[i]) / (size(y[i]) + 1e-9 * ym + 1e-12); if (r > mr) mr = r; } return mr; }
static int finite_all(const cx y[U]) { for (int i = 0; i < U; i++) if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) return 0; return 1; }
static int newton(const cx op[6], const cx Rp[6], cx y[U], double s, double a, double w) {
  int ok = 0; cx F[U], J[U][U]; double cq[6] = {1, 1, w, 1, w, w};
  for (int z = 0; z < 14; z++) {
    equations(y, s, a, w, F, J);
    for (int q = 0; q < 6; q++) { int i = PAIR[q][0], j = PAIR[q][1]; cx R = y[4 + q]; if (size(R) < 1e-300) R = 1e-300;
      cx qq = op[q] * cexp(-1.5 * logarithm(over(R, Rp[q]))), o = 1 + cq[q] * y[i] * y[j];
      F[1 + q] = o - qq; for (int l = 0; l < U; l++) J[1 + q][l] = 0;
      J[1 + q][i] = cq[q] * y[j]; J[1 + q][j] = cq[q] * y[i]; J[1 + q][4 + q] = over(1.5 * qq, R); }
    for (int i = 0; i < U; i++) F[i] = -F[i];
    if (!solve(J, F, 1)) return 0;
    for (int i = 0; i < U; i++) y[i] += F[i];
    if (!finite_all(y)) return 0;
    ok = step_size(F, y) < (z < 10 ? 1e-11 : 1e-7); if (ok) break; }
  if (!ok) return 0;
  for (int q = 0; q < 6; q++) { int i = PAIR[q][0], j = PAIR[q][1]; cx R = y[4 + q]; if (size(R) < 1e-300) R = 1e-300;
    cx qq = op[q] * cexp(-1.5 * logarithm(over(R, Rp[q]))), o = 1 + cq[q] * y[i] * y[j]; if (!(size(o - qq) / (size(qq) + 1e-13) < 1e-3)) return 0; }
  double m = 0; for (int q = 0; q < 6; q++) { double v = fabs(log(size(y[4 + q]) / size(Rp[q]))); if (!isfinite(v)) return 0; if (v > m) m = v; }
  return m < .7; }
static void sheet(const cx y[U], double w, cx op[6], cx Rp[6]) { double cq[6] = {1, 1, w, 1, w, w};
  for (int q = 0; q < 6; q++) { op[q] = 1 + cq[q] * y[PAIR[q][0]] * y[PAIR[q][1]]; Rp[q] = size(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q]; } }
static int walk(const cx y0[U], const double A[3], const double B[3], int K, cx out[U]) {   /* K equal steps, the next value guessed from the last two */
  cx y[U], yo[U], pr[U], yn[U]; int good = 1, have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s = A[0] + t * (B[0] - A[0]), nu = A[1] + t * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < U; i++) pr[i] = have ? 2 * y[i] - yo[i] : y[i];
    memcpy(yn, pr, sizeof yn); cx op[6], Rp[6]; sheet(y, wl, op, Rp); int ok = newton(op, Rp, yn, s, nu * nu, w);
    double m4 = 0, ch = 0; for (int i = 0; i < 4; i++) if (size(y[i]) > m4) m4 = size(y[i]);
    for (int i = 0; i < U; i++) { double r = size(yn[i] - pr[i]) / (size(y[i]) + 1e-3 * m4 + 1e-3); if (r > ch) ch = r; }
    good = good && ok && ch < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return good; }

/* kind 1 only: Newton with scaled unknowns, steps in equal ratios, and a first guess from the logarithmic derivatives at the centre */
static int newton_scaled(cx y[U], double s, double a, double w) {
  int ok = 0; cx F[U], J[U][U];
  for (int k = 0; k < 14; k++) {
    equations(y, s, a, w, F, J); double cs[U];
    for (int i = 0; i < U; i++) { cs[i] = size(y[i]); if (!(cs[i] > 1e-300)) cs[i] = 1; }
    for (int r = 0; r < U; r++) { double m = 0; for (int c = 0; c < U; c++) { J[r][c] *= cs[c]; if (size(J[r][c]) > m) m = size(J[r][c]); }
      double rs = m > 0 ? 1 / m : 1; for (int c = 0; c < U; c++) J[r][c] *= rs; F[r] = -F[r] * rs; }
    if (!solve(J, F, 1)) return 0;
    double mr = 0; for (int i = 0; i < U; i++) { y[i] += F[i] * cs[i]; double q = size(F[i]); if (q > mr) mr = q; }
    if (!finite_all(y)) return 0;
    ok = mr < 1e-11; if (ok) break; }
  return ok; }
static int walk_ratio(const cx y0[U], const double A[3], const double B[3], int K, cx out[U]) {
  cx y[U], yo[U], pr[U], yn[U]; int good = 1, have = 0; memcpy(y, y0, sizeof y);
  for (int k = 1; k <= K && good; k++) {
    double t = (double)k / K, s = A[0] * pow(B[0] / A[0], t), nu = A[1] * pow(B[1] / A[1], t), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < U; i++) { if (!have) { pr[i] = y[i]; continue; }
      cx q = size(yo[i]) > 1e-300 ? over(y[i], yo[i]) : 1; double m = size(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok = newton_scaled(yn, s, nu * nu, w);
    double rc = 0; for (int i = 0; i < U; i++) { double r = size(yn[i] - pr[i]) / (size(pr[i]) + 1e-12); if (r > rc) rc = r; }
    good = ok && rc < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; }
  memcpy(out, y, sizeof y); return good; }
static int slopes(const cx yc[U], const int zero[U], const double C[3], cx D[3][U]) {
  double h = 1e-5; cx F0[U], J[U][U]; equations(yc, C[0], C[1] * C[1], C[2], F0, J);
  for (int q = 0; q < 3; q++) { cx f[2][U];
    for (int sg = 0; sg < 2; sg++) { double P[3] = {C[0], C[1], C[2]}; P[q] *= exp(sg == 0 ? h : -h); equations(yc, P[0], P[1] * P[1], P[2], f[sg], NULL); }
    cx A[U][U], b[U]; memcpy(A, J, sizeof A); for (int i = 0; i < U; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!solve(A, b, 1)) return 0;
    for (int i = 0; i < U; i++) { D[q][i] = size(yc[i]) < 1e-300 || zero[i] ? 0 : over(b[i], yc[i]); if (!isfinite(creal(D[q][i])) || !isfinite(cimag(D[q][i]))) return 0; } }
  return 1; }
static int walk_guess(const cx y0[U], const int zero[U], const double A[3], const double B[3], int K, int ratio, const cx D[3][U], cx out[U]) {
  cx y[U], yo[U], pr[U], yn[U]; int have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s, nu, w = A[2] * pow(B[2] / A[2], t);
    if (ratio) { s = A[0] * pow(B[0] / A[0], t); nu = A[1] * pow(B[1] / A[1], t); } else { s = A[0] + t * (B[0] - A[0]); nu = A[1] + t * (B[1] - A[1]); }
    if (!have) { double l0 = log(s / A[0]), l1 = log(nu / A[1]), l2 = log(w / A[2]); for (int i = 0; i < U; i++) pr[i] = y[i] * cexp(D[0][i] * l0 + D[1][i] * l1 + D[2][i] * l2); }
    else for (int i = 0; i < U; i++) { if (!ratio) { pr[i] = 2 * y[i] - yo[i]; continue; } cx q = size(yo[i]) > 1e-300 ? over(y[i], yo[i]) : 1; double m = size(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok;
    if (ratio) ok = newton_scaled(yn, s, nu * nu, w); else { cx op[6], Rp[6]; sheet(y, wl, op, Rp); ok = newton(op, Rp, yn, s, nu * nu, w); }
    if (!ok) return 0;
    for (int i = 0; i < U; i++) { if (zero[i]) continue; if (!(size(yn[i] - pr[i]) < .01 * size(pr[i]) + 1e-14)) return 0; }
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return 1; }

/* ---- charts.  kind 0: chart = the three ratios of the masses at the centre of the tree;  kind 1: chart = the masses there.  A box is a box in x, the ratios are powers of x. */
static int usual(const int G[3][3]) { static const int G0[3][3] = {{0,-6,0},{0,-6,-6},{-6,-6,-6}}; return !memcmp(G, G0, sizeof G0); }
static void from_x(const Tube *t, const double x[3], double *s, double *nu, double *w) {
  const double *H = t->chart;
  if (x[0] == 0 || x[1] == 0 || x[2] == 0) {
    double r0 = H[0], a = H[0] / H[1], ww = H[1] / H[2];
    for (int l = 0; l < 3; l++) { int d1 = t->G[0][l] - t->G[1][l], d2 = t->G[1][l] - t->G[2][l];
      if (t->G[0][l]) r0 *= pow(x[l], (double)t->G[0][l]); if (d1) a *= pow(x[l], (double)d1); if (d2) ww *= pow(x[l], (double)d2); }
    *s = 1 / sqrt(r0); *nu = sqrt(a); *w = ww; return; }
  double r[3]; for (int k = 0; k < 3; k++) { r[k] = H[k]; for (int l = 0; l < 3; l++) if (t->G[k][l]) r[k] *= pow(x[l], (double)t->G[k][l]); }
  *s = 1 / sqrt(r[0]); *nu = sqrt(r[0] / r[1]); *w = r[1] / r[2]; }
typedef struct { double m[3], h[3]; } Mid;   /* kind 0: middle and half width of the box in the powers of the ratios */
static void middle(double l, double h, double e, double *a, double *b) { *a = .5 * (pow(l, 1 / e) + pow(h, 1 / e)); *b = .5 * (pow(h, 1 / e) - pow(l, 1 / e)); }
static void box_ratios(const Tube *t, Mid *M) { const double *T = t->chart, *l = t->lo, *h = t->hi;
  middle(T[0] * pow(l[0], 6), T[0] * pow(h[0], 6), 6, &M->m[0], &M->h[0]);
  middle(sqrt(T[1]) * pow(l[1], 3), sqrt(T[1]) * pow(h[1], 3), 3, &M->m[1], &M->h[1]);
  middle(sqrt(T[2]) * pow(l[2], 3), sqrt(T[2]) * pow(h[2], 3), 3, &M->m[2], &M->h[2]); }
static void ratios(const Tube *t, const Mid *M, const double X[3], double P[3]) {   /* P = s, nu, w at the point X of the cube */
  if (t->kind) { double x[3]; for (int k = 0; k < 3; k++) x[k] = .5 * (t->lo[k] + t->hi[k]) + .5 * (t->hi[k] - t->lo[k]) * X[k]; from_x(t, x, &P[0], &P[1], &P[2]); return; }
  double ss = pow(M->m[1] + M->h[1] * X[1], 3), ns = pow(M->m[2] + M->h[2] * X[2], 3), ws = pow(M->m[0] + M->h[0] * X[0], 6);
  if (usual(t->G)) { P[0] = ss; P[1] = ns; P[2] = ws; return; }
  double ly[3] = {log(ws), 2 * log(ss), 2 * log(ns)}, lm[3];
  for (int k = 0; k < 3; k++) lm[k] = (t->G[k][0] * ly[0] + t->G[k][1] * ly[1] + t->G[k][2] * ly[2]) / 6.0;
  P[0] = exp(-.5 * lm[0]); P[1] = exp(.5 * (lm[0] - lm[1])); P[2] = exp(lm[1] - lm[2]); }

/* ---- the zero at the 343 nodes of the box */
static int at_nodes(const Tube *t, const int zero[U], cx Us[NODES][U]) {
  Mid M; if (!t->kind) box_ratios(t, &M); double O[3] = {0, 0, 0}, C[3], P[3]; ratios(t, &M, O, C); static const int KS[3] = {6, 24, 96}, KR[3] = {16, 64, 256};
  if (!t->kind) { for (int g = 0; g < NODES; g++) { ratios(t, &M, NODE[g], P); int ok = 0; for (int r = 0; r < 3 && !ok; r++) ok = walk(t->y, C, P, KS[r], Us[g]); if (!ok) return 0; } return 1; }
  int wide = 0; for (int k = 0; k < 3; k++) if ((t->hi[k] > 0 ? t->lo[k] / t->hi[k] : 1) < .125) wide = 1;
  cx D[3][U]; int have = slopes(t->y, zero, C, D);
  for (int g = 0; g < NODES; g++) { ratios(t, &M, NODE[g], P); int ok = 0;
    if (have) { if (wide) for (int r = 0; r < 3 && !ok; r++) ok = walk_guess(t->y, zero, C, P, KR[r], 1, (const cx (*)[U])D, Us[g]); for (int r = 0; r < 3 && !ok; r++) ok = walk_guess(t->y, zero, C, P, KS[r], 0, (const cx (*)[U])D, Us[g]); }
    if (wide) for (int r = 0; r < 3 && !ok; r++) ok = walk_ratio(t->y, C, P, KR[r], Us[g]);
    for (int r = 0; r < 3 && !ok; r++) ok = walk(t->y, C, P, KS[r], Us[g]);
    if (!ok) return 0; }
  return 1; }

/* ---- the equations in the scaled unknowns eta = u / (uc x^E), and their Jacobi matrix at a point */
typedef struct { cx cP[6], cR[6]; int a[6][3], o[6][3], b[6][3]; int nt[4]; cx c[4][6]; int nx[4][6][3], ui[4][6], uq[4][6]; } Rows;
static void lowest(const int a[3], const int b[3], int o[3]) { for (int k = 0; k < 3; k++) o[k] = a[k] < b[k] ? a[k] : b[k]; }
static void scaled_rows(const Tube *t, const Numbers *N, Rows *D) {
  const int (*E)[3] = t->E; const cx *uc = N->uc; int Z[3] = {0, 0, 0};
  for (int q = 0; q < 6; q++) { int i = PAIR[q][0], j = PAIR[q][1], r = 4 + q, nP[3], m[3], n[3], L[3];
    D->cP[q] = uc[i] * uc[j]; for (int k = 0; k < 3; k++) nP[k] = E[i][k] + E[j][k];
    lowest(Z, nP, m); D->cR[q] = uc[r] * uc[r] * uc[r];
    for (int k = 0; k < 3; k++) n[k] = 3 * E[r][k] + 2 * m[k];
    lowest(Z, n, L); for (int k = 0; k < 3; k++) { D->a[q][k] = nP[k] - m[k]; D->o[q][k] = -m[k]; D->b[q][k] = n[k] - L[k]; } }
  double wc[4] = {1, N->rho[0], N->rho[1], N->rho[2]}; int wn[4][3] = {{0,0,0}}; for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) wn[k + 1][l] = t->G[k][l];
  cx c[6]; int nx[6][3], ui[6], uq[6];
  for (int q = 0; q < 4; q++) { c[q] = wc[q] * uc[q]; for (int k = 0; k < 3; k++) nx[q][k] = wn[q][k] + E[q][k]; ui[q] = q; uq[q] = -1; }
  int nt = 4;
  for (int row = 0; row < 4; row++) {
    if (row > 0) { static const int TR[3][3] = {{1,2,3},{2,1,3},{3,1,2}}; int k = TR[row - 1][0], l = TR[row - 1][1], m = TR[row - 1][2];
      int tt[6][3] = {{1, 0, pair_of(0, k)}, {-1, k, pair_of(0, k)}, {1, l, pair_of(k, l)}, {-1, l, pair_of(0, l)}, {1, m, pair_of(k, m)}, {-1, m, pair_of(0, m)}};
      nt = 6; for (int z = 0; z < 6; z++) { int sg = tt[z][0], i = tt[z][1], q = tt[z][2];
        c[z] = sg * wc[i] * uc[i] * uc[4 + q]; for (int v = 0; v < 3; v++) nx[z][v] = wn[i][v] + E[i][v] + E[4 + q][v]; ui[z] = i; uq[z] = 4 + q; } }
    int L[3] = {nx[0][0], nx[0][1], nx[0][2]}; double g = 0;
    for (int z = 0; z < nt; z++) { lowest(L, nx[z], L); if (size(c[z]) > g) g = size(c[z]); }
    D->nt[row] = nt;
    for (int z = 0; z < nt; z++) { D->c[row][z] = c[z] / g; for (int k = 0; k < 3; k++) D->nx[row][z][k] = nx[z][k] - L[k]; D->ui[row][z] = ui[z]; D->uq[row][z] = uq[z]; } } }
static double power(const double x[3], const int n[3]) { return pow(x[0], n[0]) * pow(x[1], n[1]) * pow(x[2], n[2]); }
static void jacobi(const Rows *D, const cx e[U], const double x[3], cx J[U][U]) {
  memset(J, 0, sizeof(cx[U][U]));
  for (int q = 0; q < 6; q++) { int i = PAIR[q][0], j = PAIR[q][1], r = 4 + q;
    cx a = D->cP[q] * power(x, D->a[q]), O = power(x, D->o[q]) + a * (e[i] * e[j]), b = D->cR[q] * power(x, D->b[q]), R2 = e[r] * e[r];
    cx g = 2.0 * (b * ((R2 * e[r]) * O) * a); J[1 + q][i] = g * e[j]; J[1 + q][j] = g * e[i]; J[1 + q][r] = 3.0 * (b * (R2 * (O * O))); }
  static const int AT[4] = {0, 7, 8, 9};
  for (int rr = 0; rr < 4; rr++) { int row = AT[rr];
    for (int z = 0; z < D->nt[rr]; z++) { cx v = D->c[rr][z] * power(x, D->nx[rr][z]); int u0 = D->ui[rr][z], u1 = D->uq[rr][z];
      if (u1 < 0) J[row][u0] += v; else { J[row][u0] += v * e[u1]; J[row][u1] += v * e[u0]; } } } }

/* ---- all numbers of one certificate */
static double grid(double v, int bits) { return nearbyint(ldexp(v, bits)); }
static double on_grid(double v) { return ldexp(grid(v, 64), -64); }
static void row_factors(const Tube *t, Numbers *N) {   /* lam: one over the largest coefficient of each row; kP: binary size of the products */
  cx u[U]; double rc[3]; for (int j = 0; j < U; j++) u[j] = on_grid(creal(N->uc[j])) + I * on_grid(cimag(N->uc[j])); for (int k = 0; k < 3; k++) rc[k] = on_grid(N->rho[k]);
  static const int T[4][6][3] = {{{0,0,-1},{1,1,-1},{2,2,-1},{3,3,-1}}, {{0,0,4},{2,2,7},{3,3,8},{1,1,4},{2,2,5},{3,3,6}}, {{0,0,5},{1,1,7},{3,3,9},{1,1,4},{2,2,5},{3,3,6}}, {{0,0,6},{1,1,8},{2,2,9},{1,1,4},{2,2,5},{3,3,6}}};
  for (int r = 0; r < 4; r++) { double mx = 0; for (int k = 0; k < (r ? 6 : 4); k++) { cx v = 1; if (T[r][k][0]) v *= rc[T[r][k][0] - 1]; v *= u[T[r][k][1]]; if (T[r][k][2] >= 0) v *= u[T[r][k][2]]; if (size(v) > mx) mx = size(v); }
    N->lam[r] = 1.0 / mx; }
  for (int q = 0; q < 6; q++) { int i = PAIR[q][0], j = PAIR[q][1];
    double a = length(grid(creal(N->uc[i]), 64), grid(cimag(N->uc[i]), 64)) / 18446744073709551616.0, b = length(grid(creal(N->uc[j]), 64), grid(cimag(N->uc[j]), 64)) / 18446744073709551616.0, c = a * b;
    if (t->kind) { double x1 = 1, x2 = 1; for (int k = 0; k < 3; k++) { double x = on_grid(N->mid[k]); long e = t->E[i][k] + t->E[j][k], m = e < 0 ? e : 0; x1 *= pow(x, (double)-m); x2 *= pow(x, (double)(e - m)); } c *= x2; if (x1 > c) c = x1; }
    long k = 0; if (c > 1) { double r = nearbyint(log2(c)); k = r < 0 ? 0 : r > 64 ? 64 : (long)r; } N->kP[q] = k; } }
static void centre(const Tube *t, int zero[U], cx sc[U], int E[U][3], Numbers *N) {   /* middle of the box, masses, scale of the unknowns; E = the powers before the third place is multiplied by m3 / m2 */
  for (int k = 0; k < 3; k++) { N->mid[k] = .5 * (t->lo[k] + t->hi[k]); N->half[k] = .5 * (t->hi[k] - t->lo[k]); }
  int us = usual(t->G); double w = 0;
  if (t->kind) for (int k = 0; k < 3; k++) N->rho[k] = t->chart[k];
  else { double wc = t->chart[0], s = sqrt(t->chart[1]), ac = t->chart[2]; w = wc;
    if (us) { N->rho[0] = 1 / (s * s); N->rho[1] = N->rho[0] / ac; N->rho[2] = N->rho[1] / wc; }
    else { double ly[3] = {log(wc), 2 * log(s), log(ac)}; for (int k = 0; k < 3; k++) N->rho[k] = exp((t->G[k][0] * ly[0] + t->G[k][1] * ly[1] + t->G[k][2] * ly[2]) / 6.0); } }
  if (t->kind || !us) w = N->rho[1] / N->rho[2];
  for (int j = 0; j < U; j++) { for (int k = 0; k < 3; k++) E[j][k] = t->E[j][k] - (j == 3 ? t->G[1][k] - t->G[2][k] : 0);
    zero[j] = t->kind ? (t->none >> j & 1) || t->y[j] == 0 : size(t->y[j]) < 1e-12; sc[j] = zero[j] ? .1 : t->y[j];
    if (t->kind && !zero[j]) { double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(N->mid[k], (double)E[j][k]); sc[j] = t->y[j] / xv; }
    N->uc[j] = sc[j]; }
  N->uc[3] = sc[3] * w; }
static int curve(const Tube *t, Numbers *N, cx et[NODES][U]) {   /* the polynomial of degree 6 */
  static cx Us[NODES][U]; int zero[U], E[U][3]; cx sc[U]; centre(t, zero, sc, E, N);
  if (!at_nodes(t, zero, Us)) return 0;
  for (int g = 0; g < NODES; g++) for (int j = 0; j < U; j++) { double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(N->mid[k] + N->half[k] * NODE[g][k], (double)E[j][k]); et[g][j] = over(Us[g][j], sc[j] * xv); }
  for (int i = 0; i < MONO; i++) for (int j = 0; j < U; j++) { cx s = 0; for (int g = 0; g < NODES; g++) s += FIT6[i][g] * et[g][j]; N->C[i][j] = s; }
  return 1; }
static int inverse(const Tube *t, Numbers *N, const cx et[NODES][U]) {   /* the linear approximation of the inverse Jacobi matrix */
  static cx Ji[NODES][U * U]; Rows D; scaled_rows(t, N, &D);
  for (int g = 0; g < NODES; g++) { double x[3]; for (int k = 0; k < 3; k++) x[k] = N->mid[k] + N->half[k] * NODE[g][k];
    cx J[U][U]; jacobi(&D, et[g], x, J); for (int a = 0; a < U; a++) for (int b = 0; b < U; b++) Ji[g][a * U + b] = a == b; if (!solve(J, Ji[g], U)) return 0; }
  for (int m = 0; m < 4; m++) for (int k = 0; k < U * U; k++) { cx s = 0; for (int g = 0; g < NODES; g++) s += FIT1[m][g] * Ji[g][k]; N->Y[k / U][k % U][m] = s; }
  row_factors(t, N); return 1; }

#ifndef NO_MAIN
enum { SIZE = 440, OUT = 2520 };
static void put_out(const Tube *t, const Numbers *N) {   /* whole numbers, written as doubles: 3 rho, 3 mid, 3 half, 20 uc, 4 lam, 6 kP, 1,680 of the curve, 800 of the inverse, all in the order of the Lean file; -1 at the end */
  static double o[OUT]; int n = 0;
  for (int k = 0; k < 3; k++) o[n++] = grid(N->rho[k], 64);
  for (int k = 0; k < 3; k++) o[n++] = grid(N->mid[k], 64);
  for (int k = 0; k < 3; k++) o[n++] = grid(N->half[k], 64);
  for (int j = 0; j < U; j++) o[n++] = grid(creal(N->uc[j]), 64);
  for (int j = 0; j < U; j++) o[n++] = grid(cimag(N->uc[j]), 64);
  for (int r = 0; r < 4; r++) o[n++] = grid(N->lam[r], 64);
  for (int q = 0; q < 6; q++) o[n++] = N->kP[q];
  for (int j = 0; j < U; j++) for (int p = 0; p < 2; p++) for (int i = 0; i < MONO; i++) o[n++] = grid(p ? cimag(N->C[i][j]) : creal(N->C[i][j]), 64);
  for (int a = 0; a < U; a++) for (int b = 0; b < U; b++) for (int p = 0; p < 2; p++) for (int m = 0; m < 4; m++) o[n++] = grid(p ? cimag(N->Y[a][b][m]) : creal(N->Y[a][b][m]), 32);
  o[n] = -1; fwrite(o, sizeof(double), OUT, stdout); }
static void get(const unsigned char *r, Tube *t) {
  memset(t, 0, sizeof *t); t->kind = r[0]; t->version = r[1]; t->none = r[2] | r[3] << 8; const signed char *s = (const signed char *)r + 8;
  for (int k = 0; k < 9; k++) t->G[k / 3][k % 3] = s[k]; for (int k = 0; k < 30; k++) t->E[k / 3][k % 3] = s[9 + k];
  double d[29]; memcpy(d, r + 48, sizeof d); for (int k = 0; k < 3; k++) { t->chart[k] = d[k]; t->lo[k] = d[3 + k]; t->hi[k] = d[6 + k]; } for (int j = 0; j < U; j++) t->y[j] = d[9 + 2 * j] + I * d[10 + 2 * j]; }
static int same_functions(int show) {   /* a checksum over 7 functions at 4,000 points */
  unsigned long s = 88172645463325252UL, h = 14695981039346656037UL;
  for (int i = 0; i < 4000; i++) { double r[4]; for (int k = 0; k < 4; k++) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; r[k] = (s >> 11) * 0x1p-53; }
    double v[9] = {exp(4 * r[0] - 2), log(.1 + 3 * r[1]), pow(.5 + r[0], 8 * r[1] - 4), pow(.5 + r[2], 6), pow(.5 + r[3], 1 / 6.), sin(6.3 * r[2] - 3.15), cos(6.3 * r[3] - 3.15), atan2(r[0] - .5, r[1] - .5), log1p(r[2] - .5)};
    for (int k = 0; k < 9; k++) { unsigned long b; memcpy(&b, v + k, 8); h = (h ^ b) * 1099511628211UL; } }
  if (show) printf("%016lx\n", h); return h == 0xc15814293a9ec6caUL; }
int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "test")) return same_functions(argc > 2) ? 0 : 5;
  if (argc != 4) { fprintf(stderr, "certificate RECORDS FIRST COUNT\n"); return 2; }
  FILE *f = fopen(argv[1], "rb"); long first = atol(argv[2]), count = atol(argv[3]); if (!f || fseek(f, first * SIZE, SEEK_SET)) { perror(argv[1]); return 2; }
  prepare(); unsigned char r[SIZE]; static Tube t; static Numbers N; static cx et[NODES][U];
  for (long i = 0; i < count; i++) { if (fread(r, SIZE, 1, f) != 1) { fprintf(stderr, "record %ld is missing\n", first + i); return 3; }
    get(r, &t); if (!curve(&t, &N, et) || !inverse(&t, &N, (const cx (*)[U])et)) { fprintf(stderr, "record %ld: the zero was lost\n", first + i); return 4; } put_out(&t, &N); }
  return 0; }
#endif
