/* certificate.h: the numbers of one certificate out of a box of masses and the solution in its centre.

   Unknowns: y = (d0 d1 d2 d3 R01 R02 R03 R12 R13 R23), ten complex numbers.
   Equations (s = m1^(-1/2), a = m1/m2, w = m2/m3, W = weight times d):
     W0 + W1 + W2 + W3 = 0,   R_ij^3 (1 + d_i d_j)^2 = 1 (six),   and three linear balances of the W with the R.
   Chart: m_k = rho_k x1^G[k][1] x2^G[k][2] x3^G[k][3]; the box is a product of intervals in x; x_k = alpha_k + beta_k t_k, |t_k| <= 1.
   The solution is followed from the centre to the 343 points of a 7 x 7 x 7 Chebyshev grid; u_j = u_c,j x^E_j eta_j.
   Out come: the polynomials of degree 6 (in some certificates 4) in t for the ten eta_j (least squares), polynomials of degree 1 or 2 for the inverse of the Jacobian,
   four scale factors of rows.  All in double precision; the order of the operations is part of the result, so nothing here may be rearranged,
   and the compiler may not fuse multiplications and additions by itself (-ffp-contract=off); where a fused operation belongs to it, fma is written.
   Decisions (pivots, ends of iterations) are taken with squares, and with the exact modulus where it is close; that changes no number. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <stdint.h>
typedef double complex cplx;
#define NU 10
#define NM 84
#define NG 343
static int MON[NM][3];                 /* monomials t1^a t2^b t3^c, a + b + c <= 6 */
static double GX[NG][3], P6[NM][NG], P4[NM][NG], PL[4][NG], PQ[10][NG]; static int DEG = 6;   /* degree of the polynomials, 6 or 4 (84 or 35 coefficients) */
static double QQ[NM][NG], RR[NM][NM];
static void projector(int nm, int (*ex)[3], double (*P)[NG]) {   /* pseudo-inverse of the matrix of the monomials at the grid points (Gram-Schmidt, twice) */
  memset(RR, 0, sizeof RR);
  for (int i = 0; i < nm; i++) {
    for (int g = 0; g < NG; g++) { double v = 1; for (int k = 0; k < 3; k++) for (int r = 0; r < ex[i][k]; r++) v *= GX[g][k]; QQ[i][g] = v; }
    for (int pass = 0; pass < 2; pass++)
      for (int j = 0; j < i; j++) { double d = 0; for (int g = 0; g < NG; g++) d += QQ[j][g] * QQ[i][g]; RR[j][i] += d; for (int g = 0; g < NG; g++) QQ[i][g] -= d * QQ[j][g]; }
    double nr = 0; for (int g = 0; g < NG; g++) nr += QQ[i][g] * QQ[i][g]; nr = sqrt(nr); RR[i][i] = nr; for (int g = 0; g < NG; g++) QQ[i][g] /= nr; }
  for (int g = 0; g < NG; g++)
    for (int i = nm - 1; i >= 0; i--) { double v = QQ[i][g]; for (int j = i + 1; j < nm; j++) v -= RR[i][j] * P[j][g]; P[i][g] = v / RR[i][i]; } }
static void start(void) {
  double ch[7]; for (int k = 0; k < 7; k++) ch[k] = cos((2 * k + 1) * M_PI / 14.0);
  int g = 0; for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) { GX[g][0] = ch[a]; GX[g][1] = ch[b]; GX[g][2] = ch[c]; g++; }
  int n = 0; for (int s = 0; s <= 6; s++) for (int a = 0; a <= s; a++) for (int b = 0; b <= s - a; b++) { MON[n][0] = a; MON[n][1] = b; MON[n][2] = s - a - b; n++; }
  int ex[10][3] = {{0,0,0},{0,0,1},{0,1,0},{1,0,0},{0,0,2},{0,1,1},{0,2,0},{1,0,1},{1,1,0},{2,0,0}};
  projector(NM, MON, P6); projector(35, MON, P4); projector(4, ex, PL); projector(10, ex, PQ); }

/* ------------------------------------------------------------------ modulus and logarithm of complex numbers: in a file of their own, under its own licence */
#include "complex_from_glibc.h"

/* ------------------------------------------------------------------ chart */
static int GG[3][3]; static double RHO[3], LO[3], HI[3]; static int NUL[NU]; static int SAFE; static double STEP;
static void masses(const double x[3], double *s, double *nu, double *w) {
  if (x[0] == 0 || x[1] == 0 || x[2] == 0) {   /* an end of the box at x_l = 0 (a mass ratio at infinity) */
    double r0 = RHO[0], a = RHO[0] / RHO[1], ww = RHO[1] / RHO[2];
    for (int l = 0; l < 3; l++) { int d1 = GG[0][l] - GG[1][l], d2 = GG[1][l] - GG[2][l];
      if (GG[0][l]) r0 *= pow(x[l], (double)GG[0][l]); if (d1) a *= pow(x[l], (double)d1); if (d2) ww *= pow(x[l], (double)d2); }
    *s = 1 / sqrt(r0); *nu = sqrt(a); *w = ww; return; }
  double r[3]; for (int k = 0; k < 3; k++) { r[k] = RHO[k]; for (int l = 0; l < 3; l++) if (GG[k][l]) r[k] *= pow(x[l], (double)GG[k][l]); }
  *s = 1 / sqrt(r[0]); *nu = sqrt(r[0] / r[1]); *w = r[1] / r[2]; }
static void point(const double X[3], double *s, double *nu, double *w) {
  double x[3]; for (int k = 0; k < 3; k++) x[k] = .5 * (LO[k] + HI[k]) + .5 * (HI[k] - LO[k]) * X[k]; masses(x, s, nu, w); }

/* ------------------------------------------------------------------ equations, linear solver, Newton steps */
static const int PAIRS[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static int Qp(int x, int z) { int a = x < z ? x : z, b = x < z ? z : x; for (int q = 0; q < 6; q++) if (PAIRS[q][0] == a && PAIRS[q][1] == b) return q; return -1; }
static void FJ(const cplx y[NU], double s, double a, double w, cplx F[NU], cplx J[NU][NU]) {
  const cplx *d = y, *R = y + 4; double cw[4] = {a * s * s, a, 1, 1}, cq[6] = {1, 1, w, 1, w, w}; cplx W[4];
  for (int i = 0; i < 4; i++) W[i] = cw[i] * d[i];
  if (J) memset(J, 0, sizeof(cplx[NU][NU]));
  F[0] = W[0] + W[1] + W[2] + W[3]; if (J) for (int i = 0; i < 4; i++) J[0][i] = cw[i];
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx o = 1 + cq[q] * d[i] * d[j], r = R[q];
    F[1 + q] = r * r * r * o * o - 1;
    if (J) { cplx g = 2 * r * r * r * o * cq[q]; J[1 + q][i] = g * d[j]; J[1 + q][j] = g * d[i]; J[1 + q][4 + q] = 3 * r * r * o * o; } }
  int TR[3][3] = {{1,2,3},{2,1,3},{3,1,2}};
  for (int row = 0; row < 3; row++) { int k = TR[row][0], l = TR[row][1], m = TR[row][2], i = 7 + row;
    int q0 = Qp(0, k), ql = Qp(k, l), ql0 = Qp(0, l), qm = Qp(k, m), qm0 = Qp(0, m);
    F[i] = (W[0] - W[k]) * R[q0] + W[l] * (R[ql] - R[ql0]) + W[m] * (R[qm] - R[qm0]);
    if (J) { J[i][0] = cw[0] * R[q0]; J[i][k] = -cw[k] * R[q0]; J[i][l] = cw[l] * (R[ql] - R[ql0]); J[i][m] = cw[m] * (R[qm] - R[qm0]);
      J[i][4 + q0] = W[0] - W[k]; J[i][4 + ql] = W[l]; J[i][4 + ql0] = -W[l]; J[i][4 + qm] = W[m]; J[i][4 + qm0] = -W[m]; } } }
/* the quotient p / q: Smith's formula (Algorithm 116, Communications of the ACM 5, 1962) with fused operations; den prepares q for many quotients */
typedef struct { double r, d; int s; } Den;
static inline Den den(cplx q) { double c = creal(q), d = cimag(q); Den z; if (fabs(c) < fabs(d)) { z.r = c / d; z.d = fma(c, z.r, d); z.s = 1; } else { z.r = d / c; z.d = fma(d, z.r, c); z.s = 0; } return z; }
static inline cplx over(cplx p, Den z) { double a = creal(p), b = cimag(p); return z.s ? CMPLX(fma(a, z.r, b) / z.d, fma(b, z.r, -a) / z.d) : CMPLX(fma(b, z.r, a) / z.d, fma(-a, z.r, b) / z.d); }
static inline cplx cdiv(cplx p, cplx q) { return over(p, den(q)); }
static inline double sq(cplx z) { double a = creal(z), b = cimag(z); return a * a + b * b; }
static inline int larger(cplx p, cplx q) { double a = sq(p), b = sq(q); if (a > 1e-280 && b > 1e-280 && a < 1e280 && b < 1e280) { if (a > b * (1 + 1e-12)) return 1; if (a < b * (1 - 1e-12)) return 0; } return modulus(p) > modulus(q); }
static int solve(int n, cplx A[NU][NU], cplx *B, int nrhs) {
  for (int c = 0; c < n; c++) {
    int p = c; for (int r = c + 1; r < n; r++) if (larger(A[r][c], A[p][c])) p = r;
    double best = sq(A[p][c]); if (!(best > 1e-280 && best < 1e280)) { best = modulus(A[p][c]); if (!(best > 0) || !isfinite(best)) return 0; }
    if (p != c) { for (int k = 0; k < n; k++) { cplx t = A[c][k]; A[c][k] = A[p][k]; A[p][k] = t; } for (int k = 0; k < nrhs; k++) { cplx t = B[c * nrhs + k]; B[c * nrhs + k] = B[p * nrhs + k]; B[p * nrhs + k] = t; } }
    Den z = den(A[c][c]);
    for (int r = c + 1; r < n; r++) { if (A[r][c] == 0) continue; cplx f = over(A[r][c], z); if (f == 0) continue; double fr = creal(f), fi = cimag(f); double *restrict x = (double *)&A[r][0]; const double *restrict y = (const double *)&A[c][0];
      for (int k = c; k < n; k++) { double u = y[2 * k], v = y[2 * k + 1]; x[2 * k] -= fr * u - fi * v; x[2 * k + 1] -= fr * v + fi * u; }
      double *restrict xb = (double *)&B[r * nrhs]; const double *restrict yb = (const double *)&B[c * nrhs]; for (int k = 0; k < nrhs; k++) { double u = yb[2 * k], v = yb[2 * k + 1]; xb[2 * k] -= fr * u - fi * v; xb[2 * k + 1] -= fr * v + fi * u; } } }
  for (int c = n - 1; c >= 0; c--) { Den z = den(A[c][c]); double *restrict xb = (double *)&B[c * nrhs]; for (int j = c + 1; j < n; j++) { double fr = creal(A[c][j]), fi = cimag(A[c][j]); const double *restrict yb = (const double *)&B[j * nrhs]; for (int k = 0; k < nrhs; k++) { double u = yb[2 * k], v = yb[2 * k + 1]; xb[2 * k] -= fr * u - fi * v; xb[2 * k + 1] -= fr * v + fi * u; } }
    for (int k = 0; k < nrhs; k++) B[c * nrhs + k] = over(B[c * nrhs + k], z); }
  return 1; }
static inline double ab(cplx z) { return sqrt(sq(z)); }
static int settled(const cplx F[NU], const cplx y[NU], double tol) {   /* max |F_i| / (|y_i| + 1e-9 max |y| + 1e-12) < tol, by square roots unless it is a close call */
  double ym = 0; for (int i = 0; i < NU; i++) { double v = ab(y[i]); if (v > ym) ym = v; }
  double mr = 0; for (int i = 0; i < NU; i++) { double r = ab(F[i]) / (ab(y[i]) + 1e-9 * ym + 1e-12); if (r > mr) mr = r; }
  if (!(fabs(mr / tol - 1) < 1e-6) && ym < 1e140 && ym > 1e-140) return mr < tol;
  ym = 0; mr = 0; for (int i = 0; i < NU; i++) if (modulus(y[i]) > ym) ym = modulus(y[i]);
  for (int i = 0; i < NU; i++) { double r = modulus(F[i]) / (modulus(y[i]) + 1e-9 * ym + 1e-12); if (r > mr) mr = r; } return mr < tol; }
static int newton(cplx y[NU], double s, double a, double w, int it) {
  int ok = 0; cplx F[NU], J[NU][NU];
  for (int k = 0; k < it; k++) {
    FJ(y, s, a, w, F, J); for (int i = 0; i < NU; i++) F[i] = -F[i];
    if (!solve(NU, J, F, 1)) return 0;
    int bad = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; }
    if (bad) { for (int i = 0; i < NU; i++) y[i] = 1.0; return 0; }
    ok = settled(F, y, 1e-11); if (ok) break; }
  return ok; }
/* the same with the pair equations solved for 1 + d_i d_j on the branch of the last point */
static void pair_o(const cplx y[NU], double w, cplx o[6]) { double cq[6] = {1, 1, w, 1, w, w}; for (int q = 0; q < 6; q++) o[q] = 1 + cq[q] * y[PAIRS[q][0]] * y[PAIRS[q][1]]; }
static int newton_branch(const cplx op[6], const cplx Rp[6], cplx y[NU], double s, double a, double w, int it) {
  int ok = 0; cplx F[NU], J[NU][NU]; double cq[6] = {1, 1, w, 1, w, w};
  for (int z = 0; z < it; z++) {
    FJ(y, s, a, w, F, J);
    for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx R = y[4 + q]; if (modulus(R) < 1e-300) R = 1e-300;
      cplx qq = op[q] * cexp(-1.5 * logarithm(cdiv(R, Rp[q]))), o = 1 + cq[q] * y[i] * y[j];
      F[1 + q] = o - qq; for (int l = 0; l < NU; l++) J[1 + q][l] = 0;
      J[1 + q][i] = cq[q] * y[j]; J[1 + q][j] = cq[q] * y[i]; J[1 + q][4 + q] = cdiv(1.5 * qq, R); }
    for (int i = 0; i < NU; i++) F[i] = -F[i];
    if (!solve(NU, J, F, 1)) return 0;
    int bad = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; }
    if (bad) { for (int i = 0; i < NU; i++) y[i] = 1.0; return 0; }
    ok = settled(F, y, z < it - 4 ? 1e-11 : 1e-7); if (ok) break; }
  if (!ok) return 0;
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx R = y[4 + q]; if (modulus(R) < 1e-300) R = 1e-300;
    cplx qq = op[q] * cexp(-1.5 * logarithm(cdiv(R, Rp[q]))), o = 1 + cq[q] * y[i] * y[j]; if (!(modulus(o - qq) / (modulus(qq) + 1e-13) < 1e-3)) return 0; }
  return 1; }
static double logratio(const cplx *yn, const cplx *Rp) { double m = 0; for (int q = 0; q < 6; q++) { double a = fabs(log(modulus(yn[4 + q]) / modulus(Rp[q]))); if (!isfinite(a)) return 1e9; if (a > m) m = a; } return m; }
static int near(const cplx *yn, const cplx *pr, const cplx *y, double tol) {   /* max |yn - pr| / (|y| + 1e-3 max |y_1..4| + 1e-3) < tol */
  double m4 = 0; for (int i = 0; i < 4; i++) { double v = ab(y[i]); if (v > m4) m4 = v; }
  double mr = 0; for (int i = 0; i < NU; i++) { double r = ab(yn[i] - pr[i]) / (ab(y[i]) + 1e-3 * m4 + 1e-3); if (r > mr) mr = r; }
  if (!(fabs(mr / tol - 1) < 1e-6)) return mr < tol;
  m4 = 0; for (int i = 0; i < 4; i++) if (modulus(y[i]) > m4) m4 = modulus(y[i]);
  mr = 0; for (int i = 0; i < NU; i++) { double r = modulus(yn[i] - pr[i]) / (modulus(y[i]) + 1e-3 * m4 + 1e-3); if (r > mr) mr = r; } return mr < tol; }
/* ------------------------------------------------------------------ from the centre to a grid point */
static int path_a(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]) {   /* K equal steps, prediction by the last two points */
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int good = 1, have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s = A[0] + t * (B[0] - A[0]), nu = A[1] + t * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < NU; i++) pr[i] = have ? 2 * y[i] - yo[i] : y[i];
    memcpy(yn, pr, sizeof yn); int ok;
    if (SAFE) { cplx op[6], Rp[6]; pair_o(y, wl, op); for (int q = 0; q < 6; q++) Rp[q] = modulus(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q];
      ok = newton_branch(op, Rp, yn, s, nu * nu, w, 14) && logratio(yn, Rp) < .7; }
    else ok = newton(yn, s, nu * nu, w, 12);
    good = good && ok && near(yn, pr, y, .2);
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return good; }
static double end_ratio(int k) { return HI[k] > 0 ? LO[k] / HI[k] : 1; }
static int long_box(void) { for (int k = 0; k < 3; k++) if (end_ratio(k) < .125) return 1; return 0; }
static int newton_scaled(cplx y[NU], double s, double a, double w, int it) {   /* columns scaled by |y_i|, rows by their largest entry */
  int ok = 0; cplx F[NU], J[NU][NU];
  for (int k = 0; k < it; k++) {
    FJ(y, s, a, w, F, J); double cs[NU];
    for (int i = 0; i < NU; i++) { cs[i] = modulus(y[i]); if (!(cs[i] > 1e-300)) cs[i] = 1; }
    for (int r = 0; r < NU; r++) { double m = 0; for (int c = 0; c < NU; c++) { J[r][c] *= cs[c]; if (modulus(J[r][c]) > m) m = modulus(J[r][c]); }
      double rs = m > 0 ? 1 / m : 1; for (int c = 0; c < NU; c++) J[r][c] *= rs; F[r] = -F[r] * rs; }
    if (!solve(NU, J, F, 1)) return 0;
    int bad = 0; double mr = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i] * cs[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; double q = modulus(F[i]); if (q > mr) mr = q; }
    if (bad) return 0;
    ok = mr < 1e-11; if (ok) break; }
  return ok; }
static int path_g(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]) {   /* K steps with equal ratios, prediction by ratios */
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int good = 1, have = 0; memcpy(y, y0, sizeof y);
  for (int k = 1; k <= K && good; k++) {
    double t = (double)k / K, s = A[0] * pow(B[0] / A[0], t), nu = A[1] * pow(B[1] / A[1], t), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < NU; i++) { if (!have) { pr[i] = y[i]; continue; }
      cplx q = modulus(yo[i]) > 1e-300 ? cdiv(y[i], yo[i]) : 1; double m = modulus(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok = newton_scaled(yn, s, nu * nu, w, 14);
    double rc = 0; for (int i = 0; i < NU; i++) { double r = modulus(yn[i] - pr[i]) / (modulus(pr[i]) + 1e-12); if (r > rc) rc = r; }
    good = ok && rc < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; }
  memcpy(out, y, sizeof y); return good; }
static int slopes(const cplx yc[NU], const double C[3], cplx D[3][NU]) {   /* d log y / d log (s, nu, w) in the centre */
  double h = 1e-5; cplx F0[NU], J[NU][NU]; FJ(yc, C[0], C[1] * C[1], C[2], F0, J);
  for (int q = 0; q < 3; q++) { cplx f[2][NU];
    for (int sg = 0; sg < 2; sg++) { double P[3] = {C[0], C[1], C[2]}; P[q] *= exp(sg == 0 ? h : -h); FJ(yc, P[0], P[1] * P[1], P[2], f[sg], NULL); }
    cplx A[NU][NU], b[NU]; memcpy(A, J, sizeof A); for (int i = 0; i < NU; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!solve(NU, A, b, 1)) return 0;
    for (int i = 0; i < NU; i++) { D[q][i] = modulus(yc[i]) < 1e-300 || NUL[i] ? 0 : cdiv(b[i], yc[i]); if (!isfinite(creal(D[q][i])) || !isfinite(cimag(D[q][i]))) return 0; } }
  return 1; }
static int path_d(const cplx y0[NU], const double A[3], const double B[3], int K, int geom, const cplx D[3][NU], double thr, cplx out[NU]) {   /* first step predicted by the slopes; every step within thr of its prediction */
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s, nu, w = A[2] * pow(B[2] / A[2], t);
    if (geom) { s = A[0] * pow(B[0] / A[0], t); nu = A[1] * pow(B[1] / A[1], t); } else { s = A[0] + t * (B[0] - A[0]); nu = A[1] + t * (B[1] - A[1]); }
    if (!have) { double l0 = log(s / A[0]), l1 = log(nu / A[1]), l2 = log(w / A[2]); for (int i = 0; i < NU; i++) pr[i] = y[i] * cexp(D[0][i] * l0 + D[1][i] * l1 + D[2][i] * l2); }
    else for (int i = 0; i < NU; i++) { if (!geom) { pr[i] = 2 * y[i] - yo[i]; continue; } cplx q = modulus(yo[i]) > 1e-300 ? cdiv(y[i], yo[i]) : 1; double m = modulus(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok;
    if (geom) ok = newton_scaled(yn, s, nu * nu, w, 14);
    else if (SAFE) { cplx op[6], Rp[6]; pair_o(y, wl, op); for (int q = 0; q < 6; q++) Rp[q] = modulus(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q]; ok = newton_branch(op, Rp, yn, s, nu * nu, w, 14) && logratio(yn, Rp) < .7; }
    else ok = newton(yn, s, nu * nu, w, 12);
    if (!ok) return 0;
    for (int i = 0; i < NU; i++) { if (NUL[i]) continue; { double u = ab(yn[i] - pr[i]), v = thr * ab(pr[i]) + 1e-14; if (fabs(u / v - 1) < 1e-6) { if (!(modulus(yn[i] - pr[i]) < thr * modulus(pr[i]) + 1e-14)) return 0; } else if (!(u < v)) return 0; } }
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return 1; }
static int to_grid(const cplx yc[NU], cplx Us[NG][NU]) {
  double C[3], X0[3] = {0, 0, 0}; point(X0, &C[0], &C[1], &C[2]); int lng = long_box(); cplx D[3][NU];
  int hd = STEP > 0 && slopes(yc, C, D);
  for (int g = 0; g < NG; g++) { double P[3]; point(GX[g], &P[0], &P[1], &P[2]);
    int Ks[3] = {6, 24, 96}, Kg[3] = {16, 64, 256}, ok = 0;
    if (hd) { if (lng) for (int r = 0; r < 3 && !ok; r++) ok = path_d(yc, C, P, Kg[r], 1, D, STEP, Us[g]); for (int r = 0; r < 3 && !ok; r++) ok = path_d(yc, C, P, Ks[r], 0, D, STEP, Us[g]); }
    if (!ok) { if (lng) for (int r = 0; r < 3 && !ok; r++) ok = path_g(yc, C, P, Kg[r], Us[g]);
      for (int r = 0; r < 3 && !ok; r++) ok = path_a(yc, C, P, Ks[r], Us[g]); }
    if (!ok) return 0; }
  return 1; }

/* ------------------------------------------------------------------ equations for eta, their Jacobian */
typedef struct {
  int Eu[NU][3]; cplx uc[NU]; int pi[6], pj[6], pr[6]; cplx cP[6], cR3[6]; int nP[6][3], m[6][3], n[6][3], M[6][3];
  int nt[4]; cplx c[4][6]; int nx[4][6][3], ui[4][6], uq[4][6];
} Rows;
static const int ROWOF[4] = {0, 7, 8, 9};
static void vmin3(const int a[3], const int b[3], int o[3]) { for (int k = 0; k < 3; k++) o[k] = a[k] < b[k] ? a[k] : b[k]; }
static void rows(const cplx sc[NU], int E[NU][3], Rows *D) {
  for (int j = 0; j < NU; j++) { D->uc[j] = sc[j]; memcpy(D->Eu[j], E[j], sizeof(int[3])); }
  D->uc[3] = sc[3] * (RHO[1] / RHO[2]); for (int l = 0; l < 3; l++) D->Eu[3][l] += GG[1][l] - GG[2][l];
  int Z[3] = {0, 0, 0};
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q; D->pi[q] = i; D->pj[q] = j; D->pr[q] = r;
    D->cP[q] = D->uc[i] * D->uc[j]; for (int k = 0; k < 3; k++) D->nP[q][k] = D->Eu[i][k] + D->Eu[j][k];
    vmin3(Z, D->nP[q], D->m[q]); D->cR3[q] = D->uc[r] * D->uc[r] * D->uc[r];
    for (int k = 0; k < 3; k++) D->n[q][k] = 3 * D->Eu[r][k] + 2 * D->m[q][k];
    vmin3(Z, D->n[q], D->M[q]); }
  double wc[4] = {1, RHO[0], RHO[1], RHO[2]}; int wn[4][3] = {{0,0,0},{GG[0][0],GG[0][1],GG[0][2]},{GG[1][0],GG[1][1],GG[1][2]},{GG[2][0],GG[2][1],GG[2][2]}};
  cplx c[6]; int nx[6][3], ui[6], uq[6];
  for (int t = 0; t < 4; t++) { c[t] = wc[t] * D->uc[t]; for (int k = 0; k < 3; k++) nx[t][k] = wn[t][k] + D->Eu[t][k]; ui[t] = t; uq[t] = -1; }
  int nt = 4;
  for (int row = 0; row < 4; row++) {
    if (row > 0) { int TR[3][3] = {{1,2,3},{2,1,3},{3,1,2}}; int k = TR[row - 1][0], l = TR[row - 1][1], m = TR[row - 1][2];
      int tt[6][3] = {{1, 0, Qp(0, k)}, {-1, k, Qp(0, k)}, {1, l, Qp(k, l)}, {-1, l, Qp(0, l)}, {1, m, Qp(k, m)}, {-1, m, Qp(0, m)}};
      nt = 6; for (int t = 0; t < 6; t++) { int sg = tt[t][0], i = tt[t][1], q = tt[t][2];
        c[t] = sg * wc[i] * D->uc[i] * D->uc[4 + q]; for (int kk = 0; kk < 3; kk++) nx[t][kk] = wn[i][kk] + D->Eu[i][kk] + D->Eu[4 + q][kk]; ui[t] = i; uq[t] = 4 + q; } }
    int Mn[3] = {nx[0][0], nx[0][1], nx[0][2]}; double g = 0;
    for (int t = 0; t < nt; t++) { vmin3(Mn, nx[t], Mn); if (modulus(c[t]) > g) g = modulus(c[t]); }
    D->nt[row] = nt;
    for (int t = 0; t < nt; t++) { D->c[row][t] = c[t] / g; for (int k = 0; k < 3; k++) D->nx[row][t][k] = nx[t][k] - Mn[k]; D->ui[row][t] = ui[t]; D->uq[row][t] = uq[t]; } } }
static void jacobian(const Rows *D, const cplx e[NU], const double xv[3], cplx J[NU][NU]) {
  #define XP(n) (pow(xv[0], (n)[0]) * pow(xv[1], (n)[1]) * pow(xv[2], (n)[2]))
  memset(J, 0, sizeof(cplx[NU][NU]));
  for (int q = 0; q < 6; q++) { int i = D->pi[q], j = D->pj[q], r = D->pr[q], nm[3], mm[3], nM[3];
    for (int k = 0; k < 3; k++) { nm[k] = D->nP[q][k] - D->m[q][k]; mm[k] = -D->m[q][k]; nM[k] = D->n[q][k] - D->M[q][k]; }
    cplx a = D->cP[q] * XP(nm), O = XP(mm) + a * (e[i] * e[j]), b = D->cR3[q] * XP(nM), R2 = e[r] * e[r];
    cplx g = 2.0 * (b * ((R2 * e[r]) * O) * a); J[1 + q][i] = g * e[j]; J[1 + q][j] = g * e[i]; J[1 + q][r] = 3.0 * (b * (R2 * (O * O))); }
  for (int rr = 0; rr < 4; rr++) { int row = ROWOF[rr];
    for (int t = 0; t < D->nt[rr]; t++) { cplx x = D->c[rr][t] * XP(D->nx[rr][t]); int u0 = D->ui[rr][t], u1 = D->uq[rr][t];
      if (u1 < 0) J[row][u0] += x; else { J[row][u0] += x * e[u1]; J[row][u1] += x * e[u0]; } } }
  #undef XP
}
static double fix(double x, int s) { return nearbyint(ldexp(x, s)); }   /* x in units of 2^-s, rounded */

/* ------------------------------------------------------------------ one certificate */
typedef struct { int32_t way, degY, nul, deg, G[9], E[30], pad; double rho[3], lo[3], hi[3], y[20]; } In;     /* way: 1 = branch form of the pair equations, 2 = slopes; nul: unknowns that are 0; deg: 4 or 0 (= 6) */
typedef struct { double uc[20], lam[4], P[20][NM], Y[200][10]; } Out;
static cplx US[NG][NU], ET[NG][NU], JI[NG][NU * NU];
static int E0[NU][3]; static double AL[3], BE[3];
static void setup(const In *r) {
  for (int k = 0; k < 9; k++) GG[k / 3][k % 3] = r->G[k];
  for (int k = 0; k < 3; k++) { RHO[k] = r->rho[k]; LO[k] = r->lo[k]; HI[k] = r->hi[k]; AL[k] = .5 * (LO[k] + HI[k]); BE[k] = .5 * (HI[k] - LO[k]); }
  for (int j = 0; j < NU; j++) { NUL[j] = r->nul >> j & 1; for (int k = 0; k < 3; k++) E0[j][k] = r->E[3 * j + k] - (j == 3 ? GG[1][k] - GG[2][k] : 0); }
  DEG = r->deg == 4 ? 4 : 6; SAFE = r->way & 1; STEP = r->way & 2 ? .01 : 0; }
static void scales(const cplx yc[NU], cplx sc[NU]) {
  for (int j = 0; j < NU; j++) { sc[j] = .1; if (NUL[j]) continue; double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(AL[k], (double)E0[j][k]); sc[j] = yc[j] / xv; } }
static void etas(const cplx sc[NU]) {
  for (int g = 0; g < NG; g++) for (int j = 0; j < NU; j++) {
    double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(AL[k] + BE[k] * GX[g][k], (double)E0[j][k]);
    ET[g][j] = cdiv(US[g][j], sc[j] * xv); } }
static cplx coefficient(int i, int j) { cplx s = 0; for (int g = 0; g < NG; g++) s += (DEG == 4 ? P4 : P6)[i][g] * ET[g][j]; return s; }
static const struct { int mass, u[2]; } TERM[4][6] = {
  {{0,{0,-1}},{1,{1,-1}},{2,{2,-1}},{3,{3,-1}}}, {{0,{0,4}},{2,{2,7}},{3,{3,8}},{1,{1,4}},{2,{2,5}},{3,{3,6}}},
  {{0,{0,5}},{1,{1,7}},{3,{3,9}},{1,{1,4}},{2,{2,5}},{3,{3,6}}}, {{0,{0,6}},{1,{1,8}},{2,{2,9}},{1,{1,4}},{2,{2,5}},{3,{3,6}}}};
static int numbers(const In *r, Out *o) {
  cplx yc[NU], sc[NU]; for (int j = 0; j < NU; j++) yc[j] = r->y[2 * j] + I * r->y[2 * j + 1];
  setup(r); if (!to_grid(yc, US)) return 0;
  scales(yc, sc); Rows D; rows(sc, E0, &D); etas(sc);
  for (int j = 0; j < NU; j++) { o->uc[j] = fix(creal(D.uc[j]), 64); o->uc[10 + j] = fix(cimag(D.uc[j]), 64); }
  cplx uc[NU]; for (int j = 0; j < NU; j++) uc[j] = ldexp(o->uc[j], -64) + I * ldexp(o->uc[10 + j], -64);
  for (int q = 0; q < 4; q++) { double mx = 0; for (int k = 0; k < (q ? 6 : 4); k++) { cplx v = 1; if (TERM[q][k].mass) v *= RHO[TERM[q][k].mass - 1]; for (int z = 0; z < 2; z++) if (TERM[q][k].u[z] >= 0) v *= uc[TERM[q][k].u[z]]; if (modulus(v) > mx) mx = modulus(v); }
    o->lam[q] = fix(1.0 / mx, 64); }
  memset(o->P, 0, sizeof o->P); for (int i = 0; i < (DEG == 4 ? 35 : NM); i++) for (int j = 0; j < NU; j++) { cplx c = coefficient(i, j); o->P[2 * j][i] = fix(creal(c), 64); o->P[2 * j + 1][i] = fix(cimag(c), 64); }
  for (int g = 0; g < NG; g++) { double xv[3]; for (int k = 0; k < 3; k++) xv[k] = AL[k] + BE[k] * GX[g][k];
    cplx J[NU][NU], Iv[NU * NU]; jacobian(&D, ET[g], xv, J);
    for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) Iv[a * NU + b] = a == b;
    if (!solve(NU, J, Iv, NU)) return 0;
    memcpy(JI[g], Iv, sizeof Iv); }
  int ny = r->degY == 2 ? 10 : 4; memset(o->Y, 0, sizeof o->Y);
  for (int m = 0; m < ny; m++) for (int k = 0; k < NU * NU; k++) { cplx s = 0; for (int g = 0; g < NG; g++) s += (ny > 4 ? PQ : PL)[m][g] * JI[g][k]; o->Y[2 * k][m] = fix(creal(s), 32); o->Y[2 * k + 1][m] = fix(cimag(s), 32); }
  return 1; }
