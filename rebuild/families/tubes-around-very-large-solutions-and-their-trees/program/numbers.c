/* numbers.c: the numbers of the certificates of one solution over given boxes.
 *
 * Ten unknowns u = (d0 d1 d2 d3 R01 R02 R03 R12 R13 R23), three masses m1 m2 m3 (the first mass is 1), ten equations:
 *   d0 + m1 d1 + m2 d2 + m3 d3 = 0,   R_ij^3 (1 + d_i d_j)^2 = 1,   and for k = 1, 2, 3 the force on body k against that on body 0.
 * d3 is kept as d3 m3 / m2. A box is a product of intervals in x1 x2 x3 with m_k = rho_k x1^G[k][1] x2^G[k][2] x3^G[k][3].
 *
 * Input, one solution after the other:
 *   line 1:  kind of steps, a sum of: 1 = with the sign of 1 + P kept in the box as well; 2 = large powers trimmed; 4 = for very large solutions: every system of equations is scaled in three
 *            passes before it is solved, the length of a step is measured without a floor when an unknown is above 10^6, longer geometric paths; 8 = the powers at an end x = 0 are read off
 *            nearer to the centre, at 2^-5 and 2^-7 of it, with 2,400 steps;  G(9)  rho(3)  root box(6: lo hi of x1, x2, x3; lo = 0 is an infinite ratio of masses)  masses of the start as s = m1^-1/2, nu = (m1/m2)^1/2, w = m2/m3   start state (20)  least m3 of the region
 *   line 2:  the tree: the nodes in the order in which they are taken from a stack; 0 1 2 = halved along this axis, any other letter = not halved
 *   line 3:  number of additions, then for each: node, its own tree in the same way; such a node is reached straight from the root centre
 *   line 4:  number of wanted nodes, then their numbers, increasing
 *   line 5:  number of single boxes, then for each: its number, lo and hi of x1, x2, x3, and 20 whole numbers: the state at its centre is reached straight from the root centre and then
 *            changed by so many units in the last place (these boxes were found by another search, whose states at the centres ended on other last digits)
 * Output, binary, for every wanted node: node, 30 exponents, 6 shifts (int32); 6 box numbers, 10 complex values, 4 row factors,
 *   84 x 10 complex coefficients of the centre, 10 x 10 x 4 complex coefficients of the approximate inverse (double).
 * All steps are plain double operations in a fixed order; compile without fused operations (-ffp-contract=off). */
#include <complex.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef double complex cplx;
double length(cplx z), length2(double x, double y); cplx logarithm(cplx z);          /* glibc_steps.c */
enum { NU = 10, NM = 84, NG = 343, NY = 4 };
static int G[3][3];
static const int PAIRS[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static const int TR[3][3] = {{1, 2, 3}, {2, 1, 3}, {3, 1, 2}};
static double GX[NG][3], P6[NM][NG], P1[NY][NG];      /* the points of the fit; the fits of degree 6 and of degree 1 */
static int MON[NM][3]; static double RHO[3]; static int SAFE, TRIM, LARGE, NEAR, NUL[NU];

/* rows of the least squares fit at the 7 x 7 x 7 points: Gram-Schmidt twice, then the triangular solve */
static void projector(int nm, int (*ex)[3], double (*P)[NG]) {
  static double Q[NM][NG], R[NM][NM]; memset(R, 0, sizeof R);
  for (int i = 0; i < nm; i++) {
    for (int g = 0; g < NG; g++) { double v = 1; for (int k = 0; k < 3; k++) for (int r = 0; r < ex[i][k]; r++) v *= GX[g][k]; Q[i][g] = v; }
    for (int pass = 0; pass < 2; pass++)
      for (int j = 0; j < i; j++) { double d = 0; for (int g = 0; g < NG; g++) d += Q[j][g] * Q[i][g]; R[j][i] += d; for (int g = 0; g < NG; g++) Q[i][g] -= d * Q[j][g]; }
    double nr = 0; for (int g = 0; g < NG; g++) nr += Q[i][g] * Q[i][g]; nr = sqrt(nr); R[i][i] = nr; for (int g = 0; g < NG; g++) Q[i][g] /= nr; }
  for (int g = 0; g < NG; g++) for (int i = nm - 1; i >= 0; i--) { double v = Q[i][g]; for (int j = i + 1; j < nm; j++) v -= R[i][j] * P[j][g]; P[i][g] = v / R[i][i]; } }
static void init(void) {
  double ch[7]; for (int k = 0; k < 7; k++) ch[k] = cos((2 * k + 1) * M_PI / 14.0);
  int g = 0; for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) { GX[g][0] = ch[a]; GX[g][1] = ch[b]; GX[g][2] = ch[c]; g++; }
  int n = 0; for (int s = 0; s <= 6; s++) for (int a = 0; a <= s; a++) for (int b = 0; b <= s - a; b++) { MON[n][0] = a; MON[n][1] = b; MON[n][2] = s - a - b; n++; }
  projector(NM, MON, P6); projector(NY, MON, P1); }

/* the quotient of complex numbers after R. L. Smith (Algorithm 116, 1962): the smaller part of the divisor over the larger one, every product fused with its sum */
static cplx over(cplx p, cplx q) {
  double a = creal(p), b = cimag(p), c = creal(q), d = cimag(q);
  if (fabs(d) > fabs(c)) { double t = c / d, n = fma(t, c, d); return CMPLX(fma(t, a, b) / n, fma(t, b, -a) / n); }
  double t = d / c, n = fma(t, d, c); return CMPLX(fma(t, b, a) / n, fma(-t, a, b) / n); }

/* the physical parameters s = m1^-1/2, nu = (m1/m2)^1/2, w = m2/m3 at the point x */
static void phys(const double x[3], double p[3]) {
  if (x[0] == 0 || x[1] == 0 || x[2] == 0) {          /* an end of a box at 0: ratios with the differences of the powers */
    double r0 = RHO[0], a = RHO[0] / RHO[1], w = RHO[1] / RHO[2];
    for (int l = 0; l < 3; l++) { int d1 = G[0][l] - G[1][l], d2 = G[1][l] - G[2][l]; if (G[0][l]) r0 *= pow(x[l], (double)G[0][l]); if (d1) a *= pow(x[l], (double)d1); if (d2) w *= pow(x[l], (double)d2); }
    p[0] = 1 / sqrt(r0); p[1] = sqrt(a); p[2] = w; return; }
  double r[3]; for (int k = 0; k < 3; k++) { r[k] = RHO[k]; for (int l = 0; l < 3; l++) if (G[k][l]) r[k] *= pow(x[l], (double)G[k][l]); }
  p[0] = 1 / sqrt(r[0]); p[1] = sqrt(r[0] / r[1]); p[2] = r[1] / r[2]; }
static void at(const double B[3][2], const double X[3], double p[3]) {
  double x[3]; for (int k = 0; k < 3; k++) x[k] = .5 * (B[k][0] + B[k][1]) + .5 * (B[k][1] - B[k][0]) * X[k]; phys(x, p); }
static void centre(const double B[3][2], double p[3]) { double X[3] = {0, 0, 0}; at(B, X, p); }

/* the ten equations and their derivatives, a = nu^2 */
static int Qp(int x, int z) { int a = x < z ? x : z, b = x < z ? z : x; for (int q = 0; q < 6; q++) if (PAIRS[q][0] == a && PAIRS[q][1] == b) return q; return -1; }
static void equations(const cplx y[NU], double s, double a, double w, cplx F[NU], cplx J[NU][NU]) {
  const cplx *d = y, *R = y + 4; double cw[4] = {a * s * s, a, 1, 1}, cq[6] = {1, 1, w, 1, w, w}; cplx W[4];
  for (int i = 0; i < 4; i++) W[i] = cw[i] * d[i];
  if (J) memset(J, 0, sizeof(cplx[NU][NU]));
  F[0] = W[0] + W[1] + W[2] + W[3]; if (J) for (int i = 0; i < 4; i++) J[0][i] = cw[i];
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx o = 1 + cq[q] * d[i] * d[j], r = R[q];
    F[1 + q] = r * r * r * o * o - 1;
    if (J) { cplx g = 2 * r * r * r * o * cq[q]; J[1 + q][i] = g * d[j]; J[1 + q][j] = g * d[i]; J[1 + q][4 + q] = 3 * r * r * o * o; } }
  for (int row = 0; row < 3; row++) { int k = TR[row][0], l = TR[row][1], m = TR[row][2], i = 7 + row;
    int q0 = Qp(0, k), ql = Qp(k, l), ql0 = Qp(0, l), qm = Qp(k, m), qm0 = Qp(0, m);
    F[i] = (W[0] - W[k]) * R[q0] + W[l] * (R[ql] - R[ql0]) + W[m] * (R[qm] - R[qm0]);
    if (J) { J[i][0] = cw[0] * R[q0]; J[i][k] = -cw[k] * R[q0]; J[i][l] = cw[l] * (R[ql] - R[ql0]); J[i][m] = cw[m] * (R[qm] - R[qm0]);
      J[i][4 + q0] = W[0] - W[k]; J[i][4 + ql] = W[l]; J[i][4 + ql0] = -W[l]; J[i][4 + qm] = W[m]; J[i][4 + qm0] = -W[m]; } } }
/* A X = B with pivots by size, B is NU x nr; A is destroyed */
static int solve0(cplx A[NU][NU], cplx *B, int nr) {
  int n = NU;
  for (int c = 0; c < n; c++) {
    int p = c; double best = length(A[c][c]); for (int r = c + 1; r < n; r++) if (length(A[r][c]) > best) { best = length(A[r][c]); p = r; }
    if (!(best > 0) || !isfinite(best)) return 0;
    if (p != c) { for (int k = 0; k < n; k++) { cplx t = A[c][k]; A[c][k] = A[p][k]; A[p][k] = t; } for (int k = 0; k < nr; k++) { cplx t = B[c * nr + k]; B[c * nr + k] = B[p * nr + k]; B[p * nr + k] = t; } }
    for (int r = c + 1; r < n; r++) { cplx f = over(A[r][c], A[c][c]); if (f == 0) continue; for (int k = c; k < n; k++) A[r][k] -= f * A[c][k]; for (int k = 0; k < nr; k++) B[r * nr + k] -= f * B[c * nr + k]; } }
  for (int c = n - 1; c >= 0; c--) for (int k = 0; k < nr; k++) { cplx v = B[c * nr + k]; for (int j = c + 1; j < n; j++) v -= A[c][j] * B[j * nr + k]; B[c * nr + k] = over(v, A[c][c]); }
  return 1; }
/* the same after rows and columns were scaled to size 1 in three passes, for solutions whose unknowns differ by many orders of size */
static int solve(cplx A[NU][NU], cplx *B, int nr) {
  if (!LARGE) return solve0(A, B, nr);
  double cs[NU], rs[NU]; for (int i = 0; i < NU; i++) cs[i] = rs[i] = 1;
  for (int p = 0; p < 3; p++) {
    for (int r = 0; r < NU; r++) { double m = 0; for (int c = 0; c < NU; c++) { double v = length(A[r][c]); if (v > m) m = v; } if (!(m > 0) || !isfinite(m)) return 0; double f = 1 / m; rs[r] *= f; for (int c = 0; c < NU; c++) A[r][c] *= f; }
    for (int c = 0; c < NU; c++) { double m = 0; for (int r = 0; r < NU; r++) { double v = length(A[r][c]); if (v > m) m = v; } if (!(m > 0) || !isfinite(m)) return 0; double f = 1 / m; cs[c] *= f; for (int r = 0; r < NU; r++) A[r][c] *= f; } }
  for (int r = 0; r < NU; r++) for (int k = 0; k < nr; k++) B[r * nr + k] *= rs[r];
  if (!solve0(A, B, nr)) return 0;
  for (int c = 0; c < NU; c++) for (int k = 0; k < nr; k++) B[c * nr + k] *= cs[c];
  return 1; }
/* one Newton step y += -J^-1 F; returns the largest relative change, -1 if it fails */
static double step(cplx y[NU], cplx F[NU], cplx J[NU][NU]) {
  for (int i = 0; i < NU; i++) F[i] = -F[i];
  if (!solve(J, F, 1)) return -1;
  double ym = 0; int bad = 0;
  for (int i = 0; i < NU; i++) { y[i] += F[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; }
  if (bad) { for (int i = 0; i < NU; i++) y[i] = 1.0; return -1; }
  for (int i = 0; i < NU; i++) if (length(y[i]) > ym) ym = length(y[i]);
  double mr = 0; for (int i = 0; i < NU; i++) { double r = length(F[i]) / (length(y[i]) + (LARGE && ym > 1e6 && !(i < 4 && length(y[i]) < 1e-12) ? 0 : 1e-9 * ym + 1e-12)); if (r > mr) mr = r; }
  return mr; }
static int newton(cplx y[NU], double s, double a, double w, int it) {
  cplx F[NU], J[NU][NU];
  for (int k = 0; k < it; k++) { equations(y, s, a, w, F, J); double r = step(y, F, J); if (r < 0) return 0; if (r < 1e-11) return 1; }
  return 0; }
/* the same with the pair equations as 1 + P = (1 + P)_before (R / R_before)^(-3/2): the solution with the other sign of 1 + P is no solution of these */
static void pair_o(const cplx y[NU], double w, cplx o[6]) { double cq[6] = {1, 1, w, 1, w, w}; for (int q = 0; q < 6; q++) o[q] = 1 + cq[q] * y[PAIRS[q][0]] * y[PAIRS[q][1]]; }
static int newton_safe(const cplx op[6], const cplx Rp[6], cplx y[NU], double s, double a, double w, int it) {
  int ok = 0; cplx F[NU], J[NU][NU]; double cq[6] = {1, 1, w, 1, w, w};
  for (int z = 0; z < it; z++) {
    equations(y, s, a, w, F, J);
    for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx R = y[4 + q]; if (length(R) < 1e-300) R = 1e-300;
      cplx qq = op[q] * cexp(-1.5 * logarithm(over(R, Rp[q]))), o = 1 + cq[q] * y[i] * y[j];
      F[1 + q] = o - qq; for (int l = 0; l < NU; l++) J[1 + q][l] = 0;
      J[1 + q][i] = cq[q] * y[j]; J[1 + q][j] = cq[q] * y[i]; J[1 + q][4 + q] = over(1.5 * qq, R); }
    double r = step(y, F, J); if (r < 0) return 0;
    ok = r < (z < it - 4 ? 1e-11 : 1e-7); if (ok) break; }
  if (!ok) return 0;
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx R = y[4 + q]; if (length(R) < 1e-300) R = 1e-300;
    cplx qq = op[q] * cexp(-1.5 * logarithm(over(R, Rp[q]))), o = 1 + cq[q] * y[i] * y[j]; if (!(length(o - qq) / (length(qq) + 1e-13) < 1e-3)) return 0; }
  return 1; }
static int safe_step(const cplx y[NU], double wt, cplx yn[NU], double s, double nu, double w, double most) {
  cplx op[6], Rp[6]; pair_o(y, wt, op); for (int q = 0; q < 6; q++) Rp[q] = length(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q];
  if (!newton_safe(op, Rp, yn, s, nu * nu, w, 14)) return 0;
  double m = 0; for (int q = 0; q < 6; q++) { double a = fabs(log(length(yn[4 + q]) / length(Rp[q]))); if (!isfinite(a)) return 0; if (a > m) m = a; }
  return m < most; }
static double change(const cplx *yn, const cplx *pr, const cplx *y) {
  double m4 = 0; for (int i = 0; i < 4; i++) if (length(y[i]) > m4) m4 = length(y[i]);
  double mr = 0; for (int i = 0; i < NU; i++) { double r = length(yn[i] - pr[i]) / (length(y[i]) + 1e-3 * m4 + 1e-3); if (r > mr) mr = r; } return mr; }

/* the solution followed from the parameters A to B in small steps, with a plain Newton polish at the end */
static int follow1(const cplx y0[NU], const double A[3], const double B[3], cplx out[NU], double hmax, double cmax) {
  double t = 0, h = hmax, to = 0; cplx y[NU], yo[NU], pr[NU], yn[NU]; int have = 0, n = 0; memcpy(y, y0, sizeof y);
  while (t < 1 - 1e-13) {
    if (h > 1 - t) h = 1 - t; if (h > hmax) h = hmax;
    double tt = t + h, s = A[0] + tt * (B[0] - A[0]), nu = A[1] + tt * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], tt);
    for (int i = 0; i < NU; i++) pr[i] = have ? y[i] + (y[i] - yo[i]) * h / (t - to) : y[i];
    memcpy(yn, pr, sizeof yn); double wt = A[2] * pow(B[2] / A[2], t); int ok = safe_step(y, wt, yn, s, nu, w, .2); n++;
    if (ok && change(yn, pr, y) < cmax) { memcpy(yo, y, sizeof yo); to = t; memcpy(y, yn, sizeof y); t = tt; h *= 1.6; have = 1; }
    else { h /= 2; if (h < 1e-9 || n > 20000) return 0; } }
  cplx yp[NU]; memcpy(yp, y, sizeof yp);
  if (newton(yp, B[0], B[1] * B[1], B[2], 12) && change(yp, y, y) < 1e-6) memcpy(y, yp, sizeof y);
  memcpy(out, y, sizeof y); return 1; }
static int follow(const cplx y0[NU], const double A[3], const double B[3], cplx out[NU]) { return follow1(y0, A, B, out, .01, 2e-3) || follow1(y0, A, B, out, .002, 2e-4); }
/* K equal steps with a straight prediction */
static int steps(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]) {
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int good = 1, have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s = A[0] + t * (B[0] - A[0]), nu = A[1] + t * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < NU; i++) pr[i] = have ? 2 * y[i] - yo[i] : y[i];
    memcpy(yn, pr, sizeof yn); int ok = SAFE ? safe_step(y, wl, yn, s, nu, w, .7) : newton(yn, s, nu * nu, w, 12);
    good = good && ok && change(yn, pr, y) < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return good; }

/* boxes with a long axis (lower end below an eighth of the upper one): Newton with scaled columns and rows, geometric steps, and a geometric prediction for each unknown */
static int newton_scaled(cplx y[NU], double s, double a, double w, int it) {
  cplx F[NU], J[NU][NU];
  for (int k = 0; k < it; k++) {
    equations(y, s, a, w, F, J); double cs[NU];
    for (int i = 0; i < NU; i++) { cs[i] = length(y[i]); if (!(cs[i] > 1e-300)) cs[i] = 1; }
    for (int r = 0; r < NU; r++) { double m = 0; for (int c = 0; c < NU; c++) { J[r][c] *= cs[c]; if (length(J[r][c]) > m) m = length(J[r][c]); }
      double rs = m > 0 ? 1 / m : 1; for (int c = 0; c < NU; c++) J[r][c] *= rs; F[r] = -F[r] * rs; }
    if (!solve(J, F, 1)) return 0;
    int bad = 0; double mr = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i] * cs[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; double q = length(F[i]); if (q > mr) mr = q; }
    if (bad) return 0;
    if (mr < 1e-11) return 1; }
  return 0; }
static int geometric_steps(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]) {
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int good = 1, have = 0; memcpy(y, y0, sizeof y);
  for (int k = 1; k <= K && good; k++) {
    double t = (double)k / K, s = A[0] * pow(B[0] / A[0], t), nu = A[1] * pow(B[1] / A[1], t), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < NU; i++) { if (!have) { pr[i] = y[i]; continue; }
      cplx q = length(yo[i]) > 1e-300 ? over(y[i], yo[i]) : 1; double m = length(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok = newton_scaled(yn, s, nu * nu, w, 14);
    double rc = 0; for (int i = 0; i < NU; i++) { double r = length(yn[i] - pr[i]) / (length(pr[i]) + 1e-12); if (r > rc) rc = r; }
    good = ok && rc < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; }
  memcpy(out, y, sizeof y); return good; }

/* whole-number exponents: the derivatives of log u by log x at the centre, rounded */
static int exponents(const cplx yc[NU], const double al[3], int E[NU][3]) {
  double h = 1e-5, p[3]; phys(al, p); cplx F0[NU], J[NU][NU]; equations(yc, p[0], p[1] * p[1], p[2], F0, J);
  for (int k = 0; k < 3; k++) {
    cplx f[2][NU]; for (int sg = 0; sg < 2; sg++) { double x[3] = {1, 1, 1}, xt[3], q[3]; x[k] += sg == 0 ? h : -h; for (int l = 0; l < 3; l++) xt[l] = al[l] * x[l]; phys(xt, q); equations(yc, q[0], q[1] * q[1], q[2], f[sg], NULL); }
    cplx A[NU][NU], b[NU]; memcpy(A, J, sizeof A); for (int i = 0; i < NU; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!solve(A, b, 1)) return 0;
    for (int i = 0; i < NU; i++) { double v = NUL[i] ? 0 : creal(over(b[i], yc[i])), r = nearbyint(v); if (r > 60) r = 60; if (r < -60) r = -60; E[i][k] = NUL[i] ? 0 : (int)r; } }
  return 1; }

/* on an axis that begins at 0 the exponents are the powers at that end: the solution is followed to 2^-20 and 2^-28 of the centre; if both places give the same whole numbers, they are taken */
static void end_exponents(const cplx yc[NU], const double B[3][2], const double al[3], int E[NU][3]) {
  for (int k = 0; k < 3; k++) { if (B[k][0] != 0) continue;
    double A[3], P[3]; phys(al, A); int Ek[2][NU], ok = 1; cplx y[NU]; memcpy(y, yc, sizeof y);
    for (int q = 0; q < 2 && ok; q++) { double xf[3] = {al[0], al[1], al[2]}; xf[k] = al[k] * ldexp(1.0, q == 0 ? (NEAR ? -5 : -20) : (NEAR ? -7 : -28));
      phys(xf, P); cplx yf[NU]; int Ef[NU][3]; if (!geometric_steps(y, A, P, NEAR ? 2400 : 400, yf) || !exponents(yf, xf, Ef)) { ok = 0; break; }
      for (int j = 0; j < NU; j++) Ek[q][j] = Ef[j][k];
      memcpy(y, yf, sizeof y); memcpy(A, P, sizeof P); }
    for (int j = 0; j < NU && ok; j++) if (Ek[0][j] != Ek[1][j]) ok = 0;
    if (ok) for (int j = 0; j < NU; j++) E[j][k] = Ek[1][j]; } }

/* large powers make the factor x^(-M) of a pair row too large or too small for an inverse kept with 32 binary digits: then the powers on narrow axes are set to 0, the narrowest axis first, or halved */
static double pair_factor(const double al[3], int E[NU][3]) {
  double T = 0;
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q; double s = 0;
    for (int k = 0; k < 3; k++) { int g = G[1][k] - G[2][k], e = E[i][k] + E[j][k] + (i == 3 ? g : 0) + (j == 3 ? g : 0), m = e < 0 ? e : 0, n = 3 * E[r][k] + 2 * m; if (n < 0) s += -n * log(al[k]); }
    if (fabs(s) > fabs(T)) T = s; }
  return T; }
static void trim_exponents(const double B[3][2], const double al[3], const double be[3], int E[NU][3]) {
  double T = pair_factor(al, E), HI = 5.5, LO = -14; if (T <= HI && T >= LO) return;
  for (int pass = 0; pass < 2; pass++) { int done[3] = {0, 0, 0}; for (int c = 0; c < 3 && (T > HI || T < LO); c++) {
    int k = -1; double br = 0; for (int l = 0; l < 3; l++) if (!done[l] && B[l][0] > 0) { double r = be[l] / al[l]; if (k < 0 || r < br) { k = l; br = r; } }
    if (k < 0) break; done[k] = 1;
    int g = G[1][k] - G[2][k], sv[NU], me = 0; for (int j = 0; j < NU; j++) { sv[j] = E[j][k]; int e = abs(sv[j] + (j == 3 ? g : 0)); if (e > me) me = e; }
    if (!me || br * me * (pass ? .5 : 1) > .5) continue;
    for (int j = 0; j < NU; j++) { int e = sv[j] + (j == 3 ? g : 0); e = pass ? e / 2 : 0; E[j][k] = e - (j == 3 ? g : 0); }
    double T2 = pair_factor(al, E); if (fabs(T2) < fabs(T)) T = T2; else for (int j = 0; j < NU; j++) E[j][k] = sv[j]; } } }

/* the equations in the scaled unknowns eta, u_j = uc_j x^Eu_j eta_j, every row divided by its smallest power and its largest factor */
typedef struct { int Eu[NU][3]; cplx uc[NU], cP[6], cR3[6]; int nP[6][3], m[6][3], n[6][3], M[6][3], nt[4], nx[4][6][3], ui[4][6], uq[4][6]; cplx c[4][6]; } Rows;
static void vmin(const int a[3], const int b[3], int o[3]) { for (int k = 0; k < 3; k++) o[k] = a[k] < b[k] ? a[k] : b[k]; }
static void rows(const cplx sc[NU], const int E[NU][3], Rows *D) {
  for (int j = 0; j < NU; j++) { D->uc[j] = sc[j]; memcpy(D->Eu[j], E[j], sizeof(int[3])); }
  D->uc[3] = sc[3] * (RHO[1] / RHO[2]); for (int l = 0; l < 3; l++) D->Eu[3][l] += G[1][l] - G[2][l];
  int Z[3] = {0, 0, 0};
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q;
    D->cP[q] = D->uc[i] * D->uc[j]; for (int k = 0; k < 3; k++) D->nP[q][k] = D->Eu[i][k] + D->Eu[j][k];
    vmin(Z, D->nP[q], D->m[q]); D->cR3[q] = D->uc[r] * D->uc[r] * D->uc[r];
    for (int k = 0; k < 3; k++) D->n[q][k] = 3 * D->Eu[r][k] + 2 * D->m[q][k];
    vmin(Z, D->n[q], D->M[q]); }
  double wc[4] = {1, RHO[0], RHO[1], RHO[2]}; int wn[4][3] = {{0, 0, 0}, {G[0][0], G[0][1], G[0][2]}, {G[1][0], G[1][1], G[1][2]}, {G[2][0], G[2][1], G[2][2]}};
  cplx c[6]; int nx[6][3], ui[6], uq[6];
  for (int t = 0; t < 4; t++) { c[t] = wc[t] * D->uc[t]; for (int k = 0; k < 3; k++) nx[t][k] = wn[t][k] + D->Eu[t][k]; ui[t] = t; uq[t] = -1; }
  int nt = 4;
  for (int row = 0; row < 4; row++) {
    if (row > 0) { int k = TR[row - 1][0], l = TR[row - 1][1], m = TR[row - 1][2];
      int tt[6][3] = {{1, 0, Qp(0, k)}, {-1, k, Qp(0, k)}, {1, l, Qp(k, l)}, {-1, l, Qp(0, l)}, {1, m, Qp(k, m)}, {-1, m, Qp(0, m)}};
      nt = 6; for (int t = 0; t < 6; t++) { int sg = tt[t][0], i = tt[t][1], q = tt[t][2];
        c[t] = sg * wc[i] * D->uc[i] * D->uc[4 + q]; for (int kk = 0; kk < 3; kk++) nx[t][kk] = wn[i][kk] + D->Eu[i][kk] + D->Eu[4 + q][kk]; ui[t] = i; uq[t] = 4 + q; } }
    int Mn[3] = {nx[0][0], nx[0][1], nx[0][2]}; double g = 0; for (int t = 0; t < nt; t++) { vmin(Mn, nx[t], Mn); if (length(c[t]) > g) g = length(c[t]); }
    D->nt[row] = nt;
    for (int t = 0; t < nt; t++) { D->c[row][t] = c[t] / g; for (int k = 0; k < 3; k++) D->nx[row][t][k] = nx[t][k] - Mn[k]; D->ui[row][t] = ui[t]; D->uq[row][t] = uq[t]; } } }
#define XP(n) (pow(xv[0], (n)[0]) * pow(xv[1], (n)[1]) * pow(xv[2], (n)[2]))
static void jacobian(const Rows *D, const cplx e[NU], const double xv[3], cplx J[NU][NU]) {
  memset(J, 0, sizeof(cplx[NU][NU]));
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q, nm[3], mm[3], nM[3];
    for (int k = 0; k < 3; k++) { nm[k] = D->nP[q][k] - D->m[q][k]; mm[k] = -D->m[q][k]; nM[k] = D->n[q][k] - D->M[q][k]; }
    cplx a = D->cP[q] * XP(nm), O = XP(mm) + a * (e[i] * e[j]), b = D->cR3[q] * XP(nM), R2 = e[r] * e[r];
    cplx g = 2.0 * (b * ((R2 * e[r]) * O) * a); J[1 + q][i] = g * e[j]; J[1 + q][j] = g * e[i]; J[1 + q][r] = 3.0 * (b * (R2 * (O * O))); }
  for (int rr = 0; rr < 4; rr++) { int row = rr ? 6 + rr : 0;
    for (int t = 0; t < D->nt[rr]; t++) { cplx x = D->c[rr][t] * XP(D->nx[rr][t]); int u0 = D->ui[rr][t], u1 = D->uq[rr][t];
      if (u1 < 0) J[row][u0] += x; else { J[row][u0] += x * e[u1]; J[row][u1] += x * e[u0]; } } } }

/* the certificate of one box, from the state yc at its centre; 0 if a step fails */
static int certificate(int node, const cplx yc[NU], const double B[3][2]) {
  static cplx U[NG][NU], et[NG][NU], Cc[NM][NU], Ji[NG][NU * NU], Y[NU][NU][NY]; Rows D; int E[NU][3]; double al[3], be[3], C[3]; cplx sc[NU];
  for (int k = 0; k < 3; k++) { al[k] = .5 * (B[k][0] + B[k][1]); be[k] = .5 * (B[k][1] - B[k][0]); }
  int far = 0; for (int k = 0; k < 3; k++) if ((B[k][1] > 0 ? B[k][0] / B[k][1] : 1) < .125) far = 1;
  centre(B, C);
  for (int g = 0; g < NG; g++) { double P[3]; at(B, GX[g], P); int Ks[3] = {6, 24, 96}, Kg[3] = {16, LARGE ? 160 : 64, LARGE ? 1600 : 256}, ok = 0;
    if (far) for (int r = 0; r < 3 && !ok; r++) ok = geometric_steps(yc, C, P, Kg[r], U[g]);
    for (int r = 0; r < 3 && !ok; r++) ok = steps(yc, C, P, Ks[r], U[g]);
    if (!ok) return 0; }
  if (!exponents(yc, al, E)) return 0;
  end_exponents(yc, B, al, E); if (TRIM) trim_exponents(B, al, be, E);
  for (int j = 0; j < NU; j++) sc[j] = NUL[j] ? .1 : yc[j];
  for (int j = 0; j < NU; j++) if (!NUL[j]) { double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(al[k], (double)E[j][k]); sc[j] = yc[j] / xv; }
  rows(sc, E, &D);
  for (int g = 0; g < NG; g++) for (int j = 0; j < NU; j++) { double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(al[k] + be[k] * GX[g][k], (double)E[j][k]); et[g][j] = over(U[g][j], sc[j] * xv); }
  for (int i = 0; i < NM; i++) for (int j = 0; j < NU; j++) { cplx s = 0; for (int g = 0; g < NG; g++) s += P6[i][g] * et[g][j]; Cc[i][j] = s; }
  for (int g = 0; g < NG; g++) { double xv[3]; for (int k = 0; k < 3; k++) xv[k] = al[k] + be[k] * GX[g][k];
    cplx J[NU][NU]; jacobian(&D, et[g], xv, J); for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) Ji[g][a * NU + b] = a == b; if (!solve(J, Ji[g], NU)) return 0; }
  for (int m = 0; m < NY; m++) for (int k = 0; k < NU * NU; k++) { cplx s = 0; for (int g = 0; g < NG; g++) s += P1[m][g] * Ji[g][k]; Y[k / NU][k % NU][m] = s; }
  /* the row factors 1 / largest term and the shifts of the pairs, from the values rounded to 2^-64 */
  cplx uc[NU]; double lam[4]; int kp[6]; for (int j = 0; j < NU; j++) uc[j] = ldexp(nearbyint(ldexp(creal(D.uc[j]), 64)), -64) + I * ldexp(nearbyint(ldexp(cimag(D.uc[j]), 64)), -64);
  for (int r = 0; r < 4; r++) { double mx = 0; for (int t = 0; t < (r ? 6 : 4); t++) {
      int u = t, q = -1; if (r) { int k = TR[r - 1][0], l = TR[r - 1][1], m = TR[r - 1][2]; int tt[6][2] = {{0, Qp(0, k)}, {k, Qp(0, k)}, {l, Qp(k, l)}, {l, Qp(0, l)}, {m, Qp(k, m)}, {m, Qp(0, m)}}; u = tt[t][0]; q = tt[t][1]; }
      cplx v = 1; if (u) v *= RHO[u - 1]; v *= uc[u]; if (q >= 0) v *= uc[4 + q]; if (length(v) > mx) mx = length(v); }
    lam[r] = 1.0 / mx; }
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; double a = length2(ldexp(creal(uc[i]), 64), ldexp(cimag(uc[i]), 64)) / 18446744073709551616.0, b = length2(ldexp(creal(uc[j]), 64), ldexp(cimag(uc[j]), 64)) / 18446744073709551616.0, cp = a * b;
    if (TRIM) { double x1 = 1, x2 = 1; for (int k = 0; k < 3; k++) { int e = D.Eu[i][k] + D.Eu[j][k], m = e < 0 ? e : 0; x1 *= pow(al[k], (double)-m); x2 *= pow(al[k], (double)(e - m)); } cp *= x2; if (x1 > cp) cp = x1; }
    kp[q] = 0; if (cp > 1) { double r = nearbyint(log2(cp)); kp[q] = r < 0 ? 0 : r > 64 ? 64 : (int)r; } }
  int head[37]; head[0] = node; for (int j = 0; j < NU; j++) for (int k = 0; k < 3; k++) head[1 + 3 * j + k] = D.Eu[j][k]; for (int q = 0; q < 6; q++) head[31 + q] = kp[q];
  fwrite(head, 4, 37, stdout); fwrite(al, 8, 3, stdout); fwrite(be, 8, 3, stdout); fwrite(D.uc, 16, NU, stdout); fwrite(lam, 8, 4, stdout); fwrite(Cc, 16, NM * NU, stdout); fwrite(Y, 16, NU * NU * NY, stdout); return 1; }

/* the tree: numbers of the nodes, their halves; a node is worked on only if a wanted one stands below it */
typedef struct { int par, ch, ax, straight, need, leaf, reached, from; double B[3][2]; cplx y[NU]; } Node;
static Node *N; static int used, cap;
static void grow(int n) { if (n > cap) { cap = 2 * n + 1000; N = realloc(N, cap * sizeof(Node)); if (!N) exit(4); } }
static int number(int k, int root, int base) { return k ? base + k - 1 : root; }
static int plant(const char *t, int root) {      /* the nodes of one string: 0 is the node root, the others follow behind all nodes there are */
  int n = strlen(t), base = used, ns = 1, next = 1, *st = malloc((n + 2) * sizeof(int)); st[0] = 0; grow(used + n + 2); N[root].ax = -1;
  for (int k = 0; k < n; k++) { if (!ns) return 0; int id = number(st[--ns], root, base); N[id].ax = t[k] >= '0' && t[k] <= '2' ? t[k] - '0' : -1;
    if (N[id].ax >= 0) { N[id].ch = number(next, root, base); for (int q = 0; q < 2; q++) { int c = number(next + q, root, base); memset(&N[c], 0, sizeof(Node)); N[c].par = id; N[c].ax = -1; st[ns++] = next + q; } next += 2; } }
  used = base + next - 1; free(st); return ns == 0; }
/* the second way to a half: from a point of the wall between the halves, in the region m3 >= LEAST */
static double LEAST;
static double m3(const double x[3]) { double r = RHO[2]; for (int l = 0; l < 3; l++) if (G[2][l]) r *= pow(x[l], (double)G[2][l]); return r; }
static int outside(const double B[3][2]) { double x[3]; for (int l = 0; l < 3; l++) x[l] = G[2][l] < 0 ? B[l][0] : B[l][1]; return m3(x) < LEAST; }
static int wall(const Node *a, double P[3], cplx yt[NU]) {
  static const double part[5] = {.5, .25, 1. / 16, 1. / 64, 1. / 1024}; double x[3], C[3]; if (outside(N[a->ch].B) || outside(N[a->ch + 1].B)) return 0;
  for (int q = 0; q < 5; q++) { int in = 1;
    for (int l = 0; l < 3; l++) { double lo = a->B[l][0], hi = a->B[l][1]; if (l == a->ax) { x[l] = .5 * (lo + hi); continue; }
      x[l] = G[2][l] < 0 ? lo + part[q] * (hi - lo) : G[2][l] > 0 ? hi - part[q] * (hi - lo) : .5 * (lo + hi); if (!(x[l] > lo && x[l] < hi)) in = 0; }
    if (in && !(m3(x) < LEAST)) { centre(a->B, C); phys(x, P); return follow(a->y, C, P, yt); } }
  return 0; }
static double shifted(double x, long k) { long b; memcpy(&b, &x, 8); b += k; memcpy(&x, &b, 8); return x; }
static double *numbers(char *s, int n) { static double v[64]; for (int k = 0; k < n; k++) { char *q; v[k] = strtod(s, &q); if (q == s) exit(3); s = q; } return v; }
int main(void) {
  init(); char *L = NULL; size_t c = 0;
  while (getline(&L, &c, stdin) > 0) {
    double *v = numbers(L, 43), A[3], C0[3], root[3][2]; cplx y[NU]; int bad = 0; SAFE = (int)v[0] & 1; TRIM = (int)v[0] & 2; LARGE = (int)v[0] & 4; NEAR = (int)v[0] & 8; for (int k = 0; k < 9; k++) G[k / 3][k % 3] = (int)v[1 + k];
    for (int k = 0; k < 3; k++) { RHO[k] = v[10 + k]; root[k][0] = v[13 + 2 * k]; root[k][1] = v[14 + 2 * k]; A[k] = v[19 + k]; } for (int j = 0; j < NU; j++) y[j] = v[22 + 2 * j] + I * v[23 + 2 * j]; LEAST = v[42];
    if (getline(&L, &c, stdin) <= 0) return 3; L[strcspn(L, "\r\n")] = 0; used = 1; grow(1); memset(&N[0], 0, sizeof(Node)); N[0].par = -1; if (!plant(L, 0)) return 3;
    if (getline(&L, &c, stdin) <= 0) return 3; { char *p = strtok(L, " \r\n"); int n = atoi(p); for (int k = 0; k < n; k++) { int id = atoi(strtok(NULL, " \r\n")); char *t = strtok(NULL, " \r\n"); if (!t || !plant(t, id)) return 3; N[id].straight = 1; } }
    if (getline(&L, &c, stdin) <= 0) return 3; { char *p = strtok(L, " \r\n"); int n = atoi(p); for (int k = 0; k < n; k++) { int id = atoi(strtok(NULL, " \r\n")); if (id < 0 || id >= used) return 3; N[id].leaf = 1;
        for (int q = id; q >= 0 && !N[q].need; q = N[q].par) { N[q].need = 1; if (N[q].straight) break; } } }
    memcpy(N[0].B, root, sizeof root); centre(root, C0);
    for (int id = 0; id < used; id++) if (N[id].ax >= 0) { int ax = N[id].ax; double mid = .5 * (N[id].B[ax][0] + N[id].B[ax][1]); for (int q = 0; q < 2; q++) { Node *k = &N[N[id].ch + q]; memcpy(k->B, N[id].B, sizeof k->B); k->B[ax][1 - q] = mid; } }
    if (!newton(y, A[0], A[1] * A[1], A[2], 12) || !follow(y, A, C0, N[0].y)) { fprintf(stderr, "the start does not reach the root centre\n"); return 5; }
    N[0].reached = 1; for (int j = 0; j < NU; j++) NUL[j] = (j < 4 || !LARGE) && length(N[0].y[j]) < 1e-12;
    for (int id = 0; id < used; id++) { if (!N[id].need) continue; double C[3]; centre(N[id].B, C);
      if (N[id].straight) N[id].reached = follow(N[0].y, C0, C, N[id].y);
      if (N[id].leaf) { if (!N[id].reached || !certificate(id, N[id].y, N[id].B)) bad = 1; continue; }
      if (N[id].ax < 0) return 3;
      int a = N[id].reached ? id : N[id].from; double P[3]; cplx yt[NU]; centre(N[a].B, C);          /* a box that was not reached is halved all the same: its halves start where it started */
      for (int q = 0; q < 2; q++) { Node *k = &N[N[id].ch + q]; if (!k->need || k->straight) continue; double Q[3]; centre(k->B, Q); k->from = a;
        k->reached = follow(N[a].y, C, Q, k->y) || (wall(&N[a], P, yt) && follow(yt, P, Q, k->y)); } }
    if (getline(&L, &c, stdin) <= 0) return 3;
    { char *p = strtok(L, " \r\n"); int n = atoi(p); for (int k = 0; k < n; k++) { int id = atoi(strtok(NULL, " \r\n")); double B[3][2], C[3]; cplx u[NU];
        for (int l = 0; l < 6; l++) B[l / 2][l % 2] = strtod(strtok(NULL, " \r\n"), NULL);
        centre(B, C); if (!follow(N[0].y, C0, C, u)) bad = 1;
        for (int j = 0; j < NU; j++) { long a = atol(strtok(NULL, " \r\n")), b = atol(strtok(NULL, " \r\n")); u[j] = CMPLX(shifted(creal(u[j]), a), shifted(cimag(u[j]), b)); }
        if (!bad && !certificate(id, u, B)) bad = 1; } }
    if (bad) { fprintf(stderr, "a box centre was not reached\n"); return 5; } fflush(stdout); }
  return 0; }
