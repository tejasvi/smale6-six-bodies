/* numbers.c: certificates of zeros of the ten equations on boxes of three parameters, plain arithmetic (letters p and s in data/trees.tsv), and the exact test and the radii for pairs of zeros.
   It reads lines and answers each with one line: 'chart' (nine powers, three numbers), 'single' (box, unknowns that vanish, start values: Newton's method, then the certificate),
   'centre' (the same from the exact centre, without Newton's method), 'pair' (are the fitted polynomials of a pair good enough), 'radii' (the radii of a pair).  Compile with -ffp-contract=off. */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <complex.h>
#include <time.h>
typedef double complex cplx;
#define NU 10
#define MAXD 8
#define NMX 165
#define NG 343
#define NY1 4
typedef struct {
  int D, NM;
  int e[NMX][3], dg[NMX];
  int idx[MAXD + 1][MAXD + 1][MAXD + 1];
  int np; int *pi, *pj, *pk;
  int npy; int *qi, *qj, *qk;
  double (*P)[NG];
} Lay;
static Lay LAY[MAXD + 1];
static double GX[NG][3];
static double PY1[NY1][NG];
static void lsq_projector(int nm, int (*ex)[3], double (*P)[NG]) {
  static double Q[NMX][NG]; static double R[NMX][NMX];
  memset(R, 0, sizeof R);
  for (int i = 0; i < nm; i++) {
    for (int g = 0; g < NG; g++) { double v = 1; for (int k = 0; k < 3; k++) for (int r = 0; r < ex[i][k]; r++) v *= GX[g][k]; Q[i][g] = v; }
    for (int pass = 0; pass < 2; pass++)
      for (int j = 0; j < i; j++) { double d = 0; for (int g = 0; g < NG; g++) d += Q[j][g] * Q[i][g]; R[j][i] += d; for (int g = 0; g < NG; g++) Q[i][g] -= d * Q[j][g]; }
    double nr = 0; for (int g = 0; g < NG; g++) nr += Q[i][g] * Q[i][g]; nr = sqrt(nr); R[i][i] = nr; for (int g = 0; g < NG; g++) Q[i][g] /= nr;
  }
  for (int g = 0; g < NG; g++)
    for (int i = nm - 1; i >= 0; i--) { double v = Q[i][g]; for (int j = i + 1; j < nm; j++) v -= R[i][j] * P[j][g]; P[i][g] = v / R[i][i]; }
}
static void lay_init(Lay *L, int D) {
  L->D = D; int n = 0;
  memset(L->idx, -1, sizeof L->idx);
  for (int s = 0; s <= D; s++) for (int a = 0; a <= s; a++) for (int b = 0; b <= s - a; b++) {
    int c = s - a - b; L->e[n][0] = a; L->e[n][1] = b; L->e[n][2] = c; L->dg[n] = s; L->idx[a][b][c] = n; n++; }
  L->NM = n;
  int cnt = 0, cy = 0;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (L->dg[i] + L->dg[j] <= D) { cnt++; if (L->dg[i] <= 2) cy++; }
  L->pi = malloc(cnt * sizeof(int)); L->pj = malloc(cnt * sizeof(int)); L->pk = malloc(cnt * sizeof(int));
  L->qi = malloc(cy * sizeof(int)); L->qj = malloc(cy * sizeof(int)); L->qk = malloc(cy * sizeof(int));
  cnt = 0; cy = 0;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (L->dg[i] + L->dg[j] <= D) {
    int k = L->idx[L->e[i][0] + L->e[j][0]][L->e[i][1] + L->e[j][1]][L->e[i][2] + L->e[j][2]];
    L->pi[cnt] = i; L->pj[cnt] = j; L->pk[cnt] = k; cnt++;
    if (L->dg[i] <= 2) { L->qi[cy] = i; L->qj[cy] = j; L->qk[cy] = k; cy++; if (L->dg[i] <= 1) L->npy = cy; } }
  L->np = cnt;
  L->P = malloc(sizeof(double[NMX][NG]));
  lsq_projector(n, L->e, L->P);
}
static void init_all(void) {
  double ch[7]; for (int k = 0; k < 7; k++) ch[k] = cos((2 * k + 1) * M_PI / 14.0);
  int g = 0; for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) { GX[g][0] = ch[a]; GX[g][1] = ch[b]; GX[g][2] = ch[c]; g++; }
  for (int d = 1; d <= MAXD; d++) lay_init(&LAY[d], d);
  static double Pt[NMX][NG]; int ex[NY1][3] = {{0,0,0},{0,0,1},{0,1,0},{1,0,0}};
  lsq_projector(4, ex, Pt); memcpy(PY1, Pt, sizeof PY1);
}
typedef struct { double re[NMX], im[NMX], er, ei; } TM;
static void tm_zero(const Lay *L, TM *o) { memset(o->re, 0, L->NM * sizeof(double)); memset(o->im, 0, L->NM * sizeof(double)); o->er = o->ei = 0; }
static void tm_const(const Lay *L, cplx c, TM *o) { tm_zero(L, o); o->re[0] = creal(c); o->im[0] = cimag(c); }
static void tm_copy(const Lay *L, const TM *a, TM *o) { memcpy(o->re, a->re, L->NM * sizeof(double)); memcpy(o->im, a->im, L->NM * sizeof(double)); o->er = a->er; o->ei = a->ei; }
static void tm_add(const Lay *L, const TM *a, const TM *b, TM *o) {
  for (int i = 0; i < L->NM; i++) { o->re[i] = a->re[i] + b->re[i]; o->im[i] = a->im[i] + b->im[i]; } o->er = a->er + b->er; o->ei = a->ei + b->ei; }
static void tm_sub(const Lay *L, const TM *a, const TM *b, TM *o) {
  for (int i = 0; i < L->NM; i++) { o->re[i] = a->re[i] - b->re[i]; o->im[i] = a->im[i] - b->im[i]; } o->er = a->er + b->er; o->ei = a->ei + b->ei; }
static void tm_kc(const Lay *L, cplx c, const TM *t, TM *o) {
  double cr = creal(c), ci = cimag(c), er = t->er, ei = t->ei;
  for (int i = 0; i < L->NM; i++) { double a = t->re[i], b = t->im[i]; o->re[i] = cr * a - ci * b; o->im[i] = cr * b + ci * a; }
  o->er = fabs(cr) * er + fabs(ci) * ei; o->ei = fabs(cr) * ei + fabs(ci) * er; }
static void tm_mul(const Lay *L, const TM *a, const TM *b, TM *o) {
  double rr[NMX], ii[NMX], ri[NMX], ir[NMX];
  double axr[MAXD + 1] = {0}, axi[MAXD + 1] = {0}, ayr[MAXD + 1] = {0}, ayi[MAXD + 1] = {0};
  int NM = L->NM, D = L->D;
  for (int i = 0; i < NM; i++) { rr[i] = ii[i] = ri[i] = ir[i] = 0; axr[L->dg[i]] += fabs(a->re[i]); axi[L->dg[i]] += fabs(a->im[i]); ayr[L->dg[i]] += fabs(b->re[i]); ayi[L->dg[i]] += fabs(b->im[i]); }
  for (int p = 0; p < L->np; p++) { int i = L->pi[p], j = L->pj[p], k = L->pk[p];
    double xr = a->re[i], xi = a->im[i], yr = b->re[j], yi = b->im[j];
    rr[k] += xr * yr; ii[k] += xi * yi; ri[k] += xr * yi; ir[k] += xi * yr; }
  double t1 = 0, t2 = 0, t3 = 0, t4 = 0, sxr = 0, sxi = 0, syr = 0, syi = 0;
  for (int d = 0; d <= D; d++) { sxr += axr[d]; sxi += axi[d]; syr += ayr[d]; syi += ayi[d];
    for (int e = D - d + 1; e <= D; e++) { t1 += axr[d] * ayr[e]; t2 += axi[d] * ayi[e]; t3 += axr[d] * ayi[e]; t4 += axi[d] * ayr[e]; } }
  double aer = a->er, aei = a->ei, ber = b->er, bei = b->ei;
  double e1 = t1 + sxr * ber + syr * aer + aer * ber;
  double e2 = t2 + sxi * bei + syi * aei + aei * bei;
  double e3 = t3 + sxr * bei + syi * aer + aer * bei;
  double e4 = t4 + sxi * ber + syr * aei + aei * ber;
  for (int i = 0; i < NM; i++) { o->re[i] = rr[i] - ii[i]; o->im[i] = ri[i] + ir[i]; }
  o->er = e1 + e2; o->ei = e3 + e4; }
static double tm_mr(const Lay *L, const TM *a) { double s = 0; for (int i = 0; i < L->NM; i++) s += fabs(a->re[i]); return s + a->er; }
static double tm_mi(const Lay *L, const TM *a) { double s = 0; for (int i = 0; i < L->NM; i++) s += fabs(a->im[i]); return s + a->ei; }
typedef struct { double x[3][2]; } Box;
static int GG[3][3];
static double TRHO[3];
static int TNUL[NU];
static void phys_from_x(const double x[3], double *s, double *nu, double *w) {
  if (x[0] == 0 || x[1] == 0 || x[2] == 0) {
    double r0 = TRHO[0], a = TRHO[0] / TRHO[1], ww = TRHO[1] / TRHO[2];
    for (int l = 0; l < 3; l++) { int d1 = GG[0][l] - GG[1][l], d2 = GG[1][l] - GG[2][l];
      if (GG[0][l]) r0 *= pow(x[l], (double)GG[0][l]); if (d1) a *= pow(x[l], (double)d1); if (d2) ww *= pow(x[l], (double)d2); }
    *s = 1 / sqrt(r0); *nu = sqrt(a); *w = ww; return; }
  double r[3]; for (int k = 0; k < 3; k++) { r[k] = TRHO[k]; for (int l = 0; l < 3; l++) if (GG[k][l]) r[k] *= pow(x[l], (double)GG[k][l]); }
  *s = 1 / sqrt(r[0]); *nu = sqrt(r[0] / r[1]); *w = r[1] / r[2]; }
static void geo(const Box *B, const double X[3], double *s, double *nu, double *w) {
  double x[3]; for (int k = 0; k < 3; k++) x[k] = .5 * (B->x[k][0] + B->x[k][1]) + .5 * (B->x[k][1] - B->x[k][0]) * X[k]; phys_from_x(x, s, nu, w); }
typedef struct { double al[3], be[3], lo[3], hi[3]; } XG;
static void xg_init(const Box *B, XG *X) {
  for (int k = 0; k < 3; k++) { X->lo[k] = B->x[k][0]; X->hi[k] = B->x[k][1]; X->al[k] = .5 * (X->lo[k] + X->hi[k]); X->be[k] = .5 * (X->hi[k] - X->lo[k]); } }
#define MAXC 1024
typedef struct { const Lay *L; const XG *X; int n; int key[MAXC][3]; TM *v[MAXC]; } XC;
static void xc_init(XC *c, const Lay *L, const XG *X) { c->L = L; c->X = X; c->n = 0; }
static void xc_free(XC *c) { for (int i = 0; i < c->n; i++) free(c->v[i]); c->n = 0; }
static const TM *xc_get(XC *c, const int n[3]) {
  for (int i = 0; i < c->n; i++) if (c->key[i][0] == n[0] && c->key[i][1] == n[1] && c->key[i][2] == n[2]) return c->v[i];
  if (n[0] < 0 || n[1] < 0 || n[2] < 0) { fprintf(stderr, "negative exponent\n"); exit(5); }
  if (c->n >= MAXC) { fprintf(stderr, "monomial cache full\n"); exit(5); }
  const Lay *L = c->L; TM *t = malloc(sizeof(TM)), xk;
  tm_const(L, 1.0, t);
  for (int k = 0; k < 3; k++) {
    tm_const(L, c->X->al[k], &xk); int u[3] = {0, 0, 0}; u[k] = 1; xk.re[L->idx[u[0]][u[1]][u[2]]] = c->X->be[k];
    for (int r = 0; r < n[k]; r++) tm_mul(L, t, &xk, t); }
  memcpy(c->key[c->n], n, 3 * sizeof(int)); c->v[c->n] = t; c->n++; return t; }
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
static int csolve(int n, cplx A[NU][NU], cplx *B, int nrhs) {
  for (int c = 0; c < n; c++) {
    int p = c; double best = cabs(A[c][c]); for (int r = c + 1; r < n; r++) if (cabs(A[r][c]) > best) { best = cabs(A[r][c]); p = r; }
    if (!(best > 0) || !isfinite(best)) return 0;
    if (p != c) { for (int k = 0; k < n; k++) { cplx t = A[c][k]; A[c][k] = A[p][k]; A[p][k] = t; } for (int k = 0; k < nrhs; k++) { cplx t = B[c * nrhs + k]; B[c * nrhs + k] = B[p * nrhs + k]; B[p * nrhs + k] = t; } }
    for (int r = c + 1; r < n; r++) { cplx f = A[r][c] / A[c][c]; if (f == 0) continue; for (int k = c; k < n; k++) A[r][k] -= f * A[c][k]; for (int k = 0; k < nrhs; k++) B[r * nrhs + k] -= f * B[c * nrhs + k]; } }
  for (int c = n - 1; c >= 0; c--) for (int k = 0; k < nrhs; k++) { cplx v = B[c * nrhs + k]; for (int j = c + 1; j < n; j++) v -= A[c][j] * B[j * nrhs + k]; B[c * nrhs + k] = v / A[c][c]; }
  return 1; }
static int newt(cplx y[NU], double s, double a, double w, int it) {
  int ok = 0; cplx F[NU], J[NU][NU];
  for (int k = 0; k < it; k++) {
    FJ(y, s, a, w, F, J); for (int i = 0; i < NU; i++) F[i] = -F[i];
    if (!csolve(NU, J, F, 1)) return 0;
    double ym = 0; int bad = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; }
    if (bad) { for (int i = 0; i < NU; i++) y[i] = 1.0; return 0; }
    for (int i = 0; i < NU; i++) if (cabs(y[i]) > ym) ym = cabs(y[i]);
    double mr = 0; for (int i = 0; i < NU; i++) { double r = cabs(F[i]) / (cabs(y[i]) + 1e-9 * ym + 1e-12); if (r > mr) mr = r; }
    ok = mr < 1e-11; if (ok) break; }
  return ok; }
static int SAFE = 0;
static void pair_o(const cplx y[NU], double w, cplx o[6]) { double cq[6] = {1, 1, w, 1, w, w}; for (int q = 0; q < 6; q++) o[q] = 1 + cq[q] * y[PAIRS[q][0]] * y[PAIRS[q][1]]; }
static int newt_safe(const cplx op[6], const cplx Rp[6], cplx y[NU], double s, double a, double w, int it) {
  int ok = 0; cplx F[NU], J[NU][NU]; double cq[6] = {1, 1, w, 1, w, w};
  for (int z = 0; z < it; z++) {
    FJ(y, s, a, w, F, J);
    for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx R = y[4 + q]; if (cabs(R) < 1e-300) R = 1e-300;
      cplx qq = op[q] * cexp(-1.5 * clog(R / Rp[q])), o = 1 + cq[q] * y[i] * y[j];
      F[1 + q] = o - qq; for (int l = 0; l < NU; l++) J[1 + q][l] = 0;
      J[1 + q][i] = cq[q] * y[j]; J[1 + q][j] = cq[q] * y[i]; J[1 + q][4 + q] = 1.5 * qq / R; }
    for (int i = 0; i < NU; i++) F[i] = -F[i];
    if (!csolve(NU, J, F, 1)) return 0;
    double ym = 0; int bad = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; }
    if (bad) { for (int i = 0; i < NU; i++) y[i] = 1.0; return 0; }
    for (int i = 0; i < NU; i++) if (cabs(y[i]) > ym) ym = cabs(y[i]);
    double mr = 0; for (int i = 0; i < NU; i++) { double r = cabs(F[i]) / (cabs(y[i]) + 1e-9 * ym + 1e-12); if (r > mr) mr = r; }
    ok = mr < (z < it - 4 ? 1e-11 : 1e-7); if (ok) break; }
  if (!ok) return 0;
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1]; cplx R = y[4 + q]; if (cabs(R) < 1e-300) R = 1e-300;
    cplx qq = op[q] * cexp(-1.5 * clog(R / Rp[q])), o = 1 + cq[q] * y[i] * y[j]; if (!(cabs(o - qq) / (cabs(qq) + 1e-13) < 1e-3)) return 0; }
  return 1; }
static double logratioR(const cplx *yn, const cplx *Rp) { double m = 0; for (int q = 0; q < 6; q++) { double a = fabs(log(cabs(yn[4 + q]) / cabs(Rp[q]))); if (!isfinite(a)) return 1e9; if (a > m) m = a; } return m; }
static double relchg(const cplx *yn, const cplx *pr, const cplx *y) {
  double m4 = 0; for (int i = 0; i < 4; i++) if (cabs(y[i]) > m4) m4 = cabs(y[i]);
  double mr = 0; for (int i = 0; i < NU; i++) { double r = cabs(yn[i] - pr[i]) / (cabs(y[i]) + 1e-3 * m4 + 1e-3); if (r > mr) mr = r; } return mr; }
static int path1(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]) {
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int good = 1, have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s = A[0] + t * (B[0] - A[0]), nu = A[1] + t * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < NU; i++) pr[i] = have ? 2 * y[i] - yo[i] : y[i];
    memcpy(yn, pr, sizeof yn); int ok;
    if (SAFE) { cplx op[6], Rp[6]; pair_o(y, wl, op); for (int q = 0; q < 6; q++) Rp[q] = cabs(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q];
      ok = newt_safe(op, Rp, yn, s, nu * nu, w, 14) && logratioR(yn, Rp) < .7; }
    else ok = newt(yn, s, nu * nu, w, 12);
    good = good && ok && relchg(yn, pr, y) < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return good; }
static void ctr3(const Box *B, double P[3]) { double X[3] = {0, 0, 0}, s, nu, w; geo(B, X, &s, &nu, &w); P[0] = s; P[1] = nu; P[2] = w; }
static double axis_ratio(const Box *B, int k) { return B->x[k][1] > 0 ? B->x[k][0] / B->x[k][1] : 1; }
static int box_long(const Box *B) { for (int k = 0; k < 3; k++) if (axis_ratio(B, k) < .125) return 1; return 0; }
static int newt_sc(cplx y[NU], double s, double a, double w, int it) {
  int ok = 0; cplx F[NU], J[NU][NU];
  for (int k = 0; k < it; k++) {
    FJ(y, s, a, w, F, J); double cs[NU];
    for (int i = 0; i < NU; i++) { cs[i] = cabs(y[i]); if (!(cs[i] > 1e-300)) cs[i] = 1; }
    for (int r = 0; r < NU; r++) { double m = 0; for (int c = 0; c < NU; c++) { J[r][c] *= cs[c]; if (cabs(J[r][c]) > m) m = cabs(J[r][c]); }
      double rs = m > 0 ? 1 / m : 1; for (int c = 0; c < NU; c++) J[r][c] *= rs; F[r] = -F[r] * rs; }
    if (!csolve(NU, J, F, 1)) return 0;
    int bad = 0; double mr = 0;
    for (int i = 0; i < NU; i++) { y[i] += F[i] * cs[i]; if (!isfinite(creal(y[i])) || !isfinite(cimag(y[i]))) bad = 1; double q = cabs(F[i]); if (q > mr) mr = q; }
    if (bad) return 0;
    ok = mr < 1e-11; if (ok) break; }
  return ok; }
static int path1g(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]) {
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int good = 1, have = 0; memcpy(y, y0, sizeof y);
  for (int k = 1; k <= K && good; k++) {
    double t = (double)k / K, s = A[0] * pow(B[0] / A[0], t), nu = A[1] * pow(B[1] / A[1], t), w = A[2] * pow(B[2] / A[2], t);
    for (int i = 0; i < NU; i++) { if (!have) { pr[i] = y[i]; continue; }
      cplx q = cabs(yo[i]) > 1e-300 ? y[i] / yo[i] : 1; double m = cabs(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok = newt_sc(yn, s, nu * nu, w, 14);
    double rc = 0; for (int i = 0; i < NU; i++) { double r = cabs(yn[i] - pr[i]) / (cabs(pr[i]) + 1e-12); if (r > rc) rc = r; }
    good = ok && rc < .2;
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; }
  memcpy(out, y, sizeof y); return good; }
/* another way to the nodes (letter s): the first step is predicted with the logarithmic derivatives of the unknowns at the centre, and a step counts only when Newton's method moves the prediction by less than 1 percent */
static int PREDICT = 0;
static int log_grad(const cplx yc[NU], const double C[3], cplx D[3][NU]) {
  double h = 1e-5; cplx F0[NU], J[NU][NU]; FJ(yc, C[0], C[1] * C[1], C[2], F0, J);
  for (int q = 0; q < 3; q++) { cplx f[2][NU];
    for (int sg = 0; sg < 2; sg++) { double P[3] = {C[0], C[1], C[2]}; P[q] *= exp(sg == 0 ? h : -h); FJ(yc, P[0], P[1] * P[1], P[2], f[sg], NULL); }
    cplx A[NU][NU], b[NU]; memcpy(A, J, sizeof A); for (int i = 0; i < NU; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!csolve(NU, A, b, 1)) return 0;
    for (int i = 0; i < NU; i++) { D[q][i] = cabs(yc[i]) < 1e-300 || TNUL[i] ? 0 : b[i] / yc[i]; if (!isfinite(creal(D[q][i])) || !isfinite(cimag(D[q][i]))) return 0; } }
  return 1; }
static int path_p(const cplx y0[NU], const double A[3], const double B[3], int K, int geom, const cplx D[3][NU], double thr, cplx out[NU]) {
  cplx y[NU], yo[NU], pr[NU], yn[NU]; int have = 0; memcpy(y, y0, sizeof y); double wl = A[2];
  for (int k = 1; k <= K; k++) {
    double t = (double)k / K, s, nu, w = A[2] * pow(B[2] / A[2], t);
    if (geom) { s = A[0] * pow(B[0] / A[0], t); nu = A[1] * pow(B[1] / A[1], t); } else { s = A[0] + t * (B[0] - A[0]); nu = A[1] + t * (B[1] - A[1]); }
    if (!have) { double l0 = log(s / A[0]), l1 = log(nu / A[1]), l2 = log(w / A[2]); for (int i = 0; i < NU; i++) pr[i] = y[i] * cexp(D[0][i] * l0 + D[1][i] * l1 + D[2][i] * l2); }
    else for (int i = 0; i < NU; i++) { if (!geom) { pr[i] = 2 * y[i] - yo[i]; continue; } cplx q = cabs(yo[i]) > 1e-300 ? y[i] / yo[i] : 1; double m = cabs(q); pr[i] = (m > .125 && m < 8) ? y[i] * q : 2 * y[i] - yo[i]; }
    memcpy(yn, pr, sizeof yn); int ok;
    if (geom) ok = newt_sc(yn, s, nu * nu, w, 14);
    else if (SAFE) { cplx op[6], Rp[6]; pair_o(y, wl, op); for (int q = 0; q < 6; q++) Rp[q] = cabs(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q]; ok = newt_safe(op, Rp, yn, s, nu * nu, w, 14) && logratioR(yn, Rp) < .7; }
    else ok = newt(yn, s, nu * nu, w, 12);
    if (!ok) return 0;
    for (int i = 0; i < NU; i++) { if (TNUL[i]) continue; if (!(cabs(yn[i] - pr[i]) < thr * cabs(pr[i]) + 1e-14)) return 0; }
    memcpy(yo, y, sizeof yo); memcpy(y, yn, sizeof y); have = 1; wl = w; }
  memcpy(out, y, sizeof y); return 1; }
static int to_nodes(const cplx yc[NU], const Box *B, cplx Us[NG][NU]) {
  double C[3]; ctr3(B, C); int lng = box_long(B); cplx D[3][NU]; int hd = PREDICT && log_grad(yc, C, D);
  for (int g = 0; g < NG; g++) { double P[3]; geo(B, GX[g], &P[0], &P[1], &P[2]);
    int Ks[3] = {6, 24, 96}, Kg[3] = {16, 64, 256}, ok = 0;
    if (hd) { if (lng) for (int r = 0; r < 3 && !ok; r++) ok = path_p(yc, C, P, Kg[r], 1, D, .01, Us[g]); for (int r = 0; r < 3 && !ok; r++) ok = path_p(yc, C, P, Ks[r], 0, D, .01, Us[g]); }
    if (lng) for (int r = 0; r < 3 && !ok; r++) ok = path1g(yc, C, P, Kg[r], Us[g]);
    for (int r = 0; r < 3 && !ok; r++) ok = path1(yc, C, P, Ks[r], Us[g]);
    if (!ok) return 0; }
  return 1; }
static int expo(const cplx yc[NU], const XG *X, int E[NU][3]) {
  double h = 1e-5, s, nu, w; phys_from_x(X->al, &s, &nu, &w);
  double a = nu * nu; cplx F0[NU], J[NU][NU];
  FJ(yc, s, a, w, F0, J);
  for (int k = 0; k < 3; k++) {
    cplx f[2][NU];
    for (int sg = 0; sg < 2; sg++) { double x[3] = {1, 1, 1}; x[k] += sg == 0 ? h : -h;
      double xt[3], ps, pn, pw; for (int l = 0; l < 3; l++) xt[l] = X->al[l] * x[l]; phys_from_x(xt, &ps, &pn, &pw); FJ(yc, ps, pn * pn, pw, f[sg], NULL); }
    cplx A[NU][NU], b[NU]; memcpy(A, J, sizeof A);
    for (int i = 0; i < NU; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!csolve(NU, A, b, 1)) return 0;
    for (int i = 0; i < NU; i++) {
      int nul = TNUL[i]; double v = nul ? 0 : creal(b[i] / yc[i]);
      double r = nearbyint(v); if (r > 60) r = 60; if (r < -60) r = -60; E[i][k] = nul ? 0 : (int)r; } }
  return 1; }
static void end_exponents(const cplx yc[NU], const XG *X, int E[NU][3]) {
  for (int k = 0; k < 3; k++) { if (X->lo[k] != 0) continue;
    double xb[3] = {X->al[0], X->al[1], X->al[2]}, A[3], P[3]; phys_from_x(xb, &A[0], &A[1], &A[2]);
    int Ek[2][NU], okk = 1; cplx y[NU]; memcpy(y, yc, sizeof y);
    for (int q = 0; q < 2 && okk; q++) { double xf[3] = {xb[0], xb[1], xb[2]}; xf[k] = xb[k] * ldexp(1.0, q == 0 ? -20 : -28);
      phys_from_x(xf, &P[0], &P[1], &P[2]); cplx yf[NU];
      if (!path1g(y, A, P, 400, yf)) { okk = 0; break; }
      XG Xf = *X; for (int l = 0; l < 3; l++) Xf.al[l] = xf[l]; int Ef[NU][3];
      if (!expo(yf, &Xf, Ef)) { okk = 0; break; }
      for (int j = 0; j < NU; j++) Ek[q][j] = Ef[j][k];
      memcpy(y, yf, sizeof y); memcpy(A, P, sizeof P); }
    if (!okk) continue;
    int same = 1; for (int j = 0; j < NU; j++) if (Ek[0][j] != Ek[1][j]) same = 0;
    if (!same) continue;
    for (int j = 0; j < NU; j++) E[j][k] = Ek[1][j]; } }
static double pair_lf(const XG *X, int E[NU][3]) { double T = 0;
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q; double s = 0;
    for (int k = 0; k < 3; k++) { int g = GG[1][k] - GG[2][k], e = E[i][k] + E[j][k] + (i == 3 ? g : 0) + (j == 3 ? g : 0), m = e < 0 ? e : 0, n = 3 * E[r][k] + 2 * m; if (n < 0) s += -n * log(X->al[k]); }
    if (fabs(s) > fabs(T)) T = s; }
  return T; }
static void trim_exponents(const XG *X, int E[NU][3]) {
  double T = pair_lf(X, E), HI = 5.5, LO = -14; if (T <= HI && T >= LO) return;
  for (int pass = 0; pass < 2; pass++) { int done[3] = {0, 0, 0}; for (int c = 0; c < 3 && (T > HI || T < LO); c++) {
    int k = -1; double br = 0; for (int l = 0; l < 3; l++) if (!done[l] && X->lo[l] > 0) { double r = X->be[l] / X->al[l]; if (k < 0 || r < br) { k = l; br = r; } }
    if (k < 0) break; done[k] = 1;
    int g = GG[1][k] - GG[2][k], sv[NU], me = 0; for (int j = 0; j < NU; j++) { sv[j] = E[j][k]; int e = abs(sv[j] + (j == 3 ? g : 0)); if (e > me) me = e; }
    if (!me || br * me * (pass ? .5 : 1) > .5) continue;
    for (int j = 0; j < NU; j++) { int e = sv[j] + (j == 3 ? g : 0); e = pass ? e / 2 : 0; E[j][k] = e - (j == 3 ? g : 0); }
    double T2 = pair_lf(X, E); if (fabs(T2) < fabs(T)) T = T2; else for (int j = 0; j < NU; j++) E[j][k] = sv[j]; } } }
typedef struct {
  int G[3][3], Eu[NU][3]; double rhoc[3]; cplx uc[NU];
  int pi[6], pj[6], pr[6]; cplx cP[6], cR3[6]; int nP[6][3], m[6][3], n[6][3], M[6][3];
  int nt[4]; cplx c[4][6]; int nx[4][6][3], ui[4][6], uq[4][6];
} RowData;
static const int ROWOF[4] = {0, 7, 8, 9};
static void vmin3(const int a[3], const int b[3], int o[3]) { for (int k = 0; k < 3; k++) o[k] = a[k] < b[k] ? a[k] : b[k]; }
static void rowdata(const cplx sc[NU], const int E[NU][3], const XG *X, RowData *D) {
  memcpy(D->G, GG, sizeof(int[3][3]));
  (void)X; for (int k = 0; k < 3; k++) D->rhoc[k] = TRHO[k];
  for (int j = 0; j < NU; j++) { D->uc[j] = sc[j]; memcpy(D->Eu[j], E[j], sizeof(int[3])); }
  D->uc[3] = sc[3] * (D->rhoc[1] / D->rhoc[2]); for (int l = 0; l < 3; l++) D->Eu[3][l] += GG[1][l] - GG[2][l];
  int Z[3] = {0, 0, 0};
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q; D->pi[q] = i; D->pj[q] = j; D->pr[q] = r;
    D->cP[q] = D->uc[i] * D->uc[j]; for (int k = 0; k < 3; k++) D->nP[q][k] = D->Eu[i][k] + D->Eu[j][k];
    vmin3(Z, D->nP[q], D->m[q]); D->cR3[q] = D->uc[r] * D->uc[r] * D->uc[r];
    for (int k = 0; k < 3; k++) D->n[q][k] = 3 * D->Eu[r][k] + 2 * D->m[q][k];
    vmin3(Z, D->n[q], D->M[q]); }
  double wc[4] = {1, D->rhoc[0], D->rhoc[1], D->rhoc[2]}; int wn[4][3] = {{0,0,0},{GG[0][0],GG[0][1],GG[0][2]},{GG[1][0],GG[1][1],GG[1][2]},{GG[2][0],GG[2][1],GG[2][2]}};
  cplx c[6]; int nx[6][3], ui[6], uq[6];
  for (int t = 0; t < 4; t++) { c[t] = wc[t] * D->uc[t]; for (int k = 0; k < 3; k++) nx[t][k] = wn[t][k] + D->Eu[t][k]; ui[t] = t; uq[t] = -1; }
  int nt = 4;
  for (int row = 0; row < 4; row++) {
    if (row > 0) { int TR[3][3] = {{1,2,3},{2,1,3},{3,1,2}}; int k = TR[row - 1][0], l = TR[row - 1][1], m = TR[row - 1][2];
      int tt[6][3] = {{1, 0, Qp(0, k)}, {-1, k, Qp(0, k)}, {1, l, Qp(k, l)}, {-1, l, Qp(0, l)}, {1, m, Qp(k, m)}, {-1, m, Qp(0, m)}};
      nt = 6; for (int t = 0; t < 6; t++) { int sg = tt[t][0], i = tt[t][1], q = tt[t][2];
        c[t] = sg * wc[i] * D->uc[i] * D->uc[4 + q]; for (int kk = 0; kk < 3; kk++) nx[t][kk] = wn[i][kk] + D->Eu[i][kk] + D->Eu[4 + q][kk]; ui[t] = i; uq[t] = 4 + q; } }
    int Mn[3] = {nx[0][0], nx[0][1], nx[0][2]}; double g = 0;
    for (int t = 0; t < nt; t++) { vmin3(Mn, nx[t], Mn); if (cabs(c[t]) > g) g = cabs(c[t]); }
    D->nt[row] = nt;
    for (int t = 0; t < nt; t++) { D->c[row][t] = c[t] / g; for (int k = 0; k < 3; k++) D->nx[row][t][k] = nx[t][k] - Mn[k]; D->ui[row][t] = ui[t]; D->uq[row][t] = uq[t]; } }
}
static void rows_tm(const RowData *D, const TM e[NU], XC *xc, int jac, TM *F, TM (*J)[NU], int Jset[NU][NU]) {
  const Lay *L = xc->L; TM a, O, b, R2, t1, t2, t3, t4, x;
  if (jac) memset(Jset, 0, sizeof(int[NU][NU]));
  for (int q = 0; q < 6; q++) {
    int i = D->pi[q], j = D->pj[q], r = D->pr[q], nm[3], mm[3], nM[3], mM[3];
    for (int k = 0; k < 3; k++) { nm[k] = D->nP[q][k] - D->m[q][k]; mm[k] = -D->m[q][k]; nM[k] = D->n[q][k] - D->M[q][k]; mM[k] = -D->M[q][k]; }
    tm_kc(L, D->cP[q], xc_get(xc, nm), &a);
    tm_mul(L, &e[i], &e[j], &t1); tm_mul(L, &a, &t1, &t2); tm_add(L, xc_get(xc, mm), &t2, &O);
    tm_kc(L, D->cR3[q], xc_get(xc, nM), &b); tm_mul(L, &e[r], &e[r], &R2);
    if (!jac) { tm_mul(L, &R2, &e[r], &t1); tm_mul(L, &O, &O, &t2); tm_mul(L, &t1, &t2, &t3); tm_mul(L, &b, &t3, &t4); tm_sub(L, &t4, xc_get(xc, mM), &F[1 + q]); continue; }
    tm_mul(L, &R2, &e[r], &t1); tm_mul(L, &t1, &O, &t2); tm_mul(L, &b, &t2, &t3); tm_mul(L, &t3, &a, &t4); tm_kc(L, 2.0, &t4, &x);
    tm_mul(L, &x, &e[j], &J[1 + q][i]); Jset[1 + q][i] = 1; tm_mul(L, &x, &e[i], &J[1 + q][j]); Jset[1 + q][j] = 1;
    tm_mul(L, &O, &O, &t1); tm_mul(L, &R2, &t1, &t2); tm_mul(L, &b, &t2, &t3); tm_kc(L, 3.0, &t3, &J[1 + q][r]); Jset[1 + q][r] = 1; }
  for (int rr = 0; rr < 4; rr++) { int row = ROWOF[rr], first = 1;
    for (int t = 0; t < D->nt[rr]; t++) {
      tm_kc(L, D->c[rr][t], xc_get(xc, D->nx[rr][t]), &x); int u0 = D->ui[rr][t], u1 = D->uq[rr][t];
      if (!jac) { tm_mul(L, &x, &e[u0], &t1); if (u1 >= 0) { tm_mul(L, &t1, &e[u1], &t2); tm_copy(L, &t2, &t1); }
        if (first) tm_copy(L, &t1, &F[row]); else tm_add(L, &F[row], &t1, &F[row]); first = 0; continue; }
      if (u1 < 0) { if (Jset[row][u0]) tm_add(L, &J[row][u0], &x, &J[row][u0]); else { tm_copy(L, &x, &J[row][u0]); Jset[row][u0] = 1; } continue; }
      tm_mul(L, &x, &e[u1], &t1); if (Jset[row][u0]) tm_add(L, &J[row][u0], &t1, &J[row][u0]); else { tm_copy(L, &t1, &J[row][u0]); Jset[row][u0] = 1; }
      tm_mul(L, &x, &e[u0], &t1); if (Jset[row][u1]) tm_add(L, &J[row][u1], &t1, &J[row][u1]); else { tm_copy(L, &t1, &J[row][u1]); Jset[row][u1] = 1; } } }
}
static void rows_pt_jac(const RowData *D, const cplx e[NU], const double xv[3], cplx J[NU][NU]) {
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
static int rsolve(int n, double A[NU][NU], double *b) {
  for (int c = 0; c < n; c++) { int p = c; for (int r = c + 1; r < n; r++) if (fabs(A[r][c]) > fabs(A[p][c])) p = r;
    if (!(fabs(A[p][c]) > 0)) return 0;
    if (p != c) { for (int k = 0; k < n; k++) { double t = A[c][k]; A[c][k] = A[p][k]; A[p][k] = t; } double t = b[c]; b[c] = b[p]; b[p] = t; }
    for (int r = c + 1; r < n; r++) { double f = A[r][c] / A[c][c]; for (int k = c; k < n; k++) A[r][k] -= f * A[c][k]; b[r] -= f * b[c]; } }
  for (int c = n - 1; c >= 0; c--) { double v = b[c]; for (int j = c + 1; j < n; j++) v -= A[c][j] * b[j]; b[c] = v / A[c][c]; }
  return 1; }
static double spec_rad(double M[NU][NU]) {
  double x[NU], y[NU], ub = 0; for (int i = 0; i < NU; i++) x[i] = 1;
  for (int it = 0; it < 3000; it++) {
    double lb = 1e300; ub = 0; double mx = 0;
    for (int i = 0; i < NU; i++) { double s = 0; for (int j = 0; j < NU; j++) s += (M[i][j] + 1e-300) * x[j]; y[i] = s; double q = s / x[i]; if (q > ub) ub = q; if (q < lb) lb = q; if (s > mx) mx = s; }
    if (!isfinite(ub)) return 9e9;
    if (ub - lb <= 1e-10 * ub) break;
    for (int i = 0; i < NU; i++) x[i] = y[i] / mx + 1e-300; }
  return ub; }
typedef struct {
  double sp, y0[NU], r[NU], fr[NU], fi[NU];
  int E[NU][3]; cplx sc[NU]; RowData D; XG X;
  cplx Cc[NMX][NU]; int DF, DJ; cplx Y[NU][NU][NY1];
} CheckOut;
static int matrixM(const Lay *L, const cplx Y[NU][NU][NY1], TM (*B)[NU], int Bset[NU][NU], double M[NU][NU]) {
  static double ayr[NU][NU][3], ayi[NU][NU][3], nr[NU][NU], ni[NU][NU];
  static const int YDG[NY1] = {0, 1, 1, 1}; int dY = 1;
  for (int a = 0; a < NU; a++) for (int j = 0; j < NU; j++) {
    for (int d = 0; d < 3; d++) ayr[a][j][d] = ayi[a][j][d] = 0;
    for (int m = 0; m < NY1; m++) { ayr[a][j][YDG[m]] += fabs(creal(Y[a][j][m])); ayi[a][j][YDG[m]] += fabs(cimag(Y[a][j][m])); }
    nr[a][j] = ayr[a][j][0] + ayr[a][j][1] + ayr[a][j][2]; ni[a][j] = ayi[a][j][0] + ayi[a][j][1] + ayi[a][j][2]; }
  int D = L->D, npy = L->npy;
  static double br[NU][NU][MAXD + 1], bi[NU][NU][MAXD + 1];
  for (int j = 0; j < NU; j++) for (int l = 0; l < NU; l++) { for (int d = 0; d <= D; d++) br[j][l][d] = bi[j][l][d] = 0;
    if (!Bset[j][l]) continue; for (int i = 0; i < L->NM; i++) { br[j][l][L->dg[i]] += fabs(B[j][l].re[i]); bi[j][l][L->dg[i]] += fabs(B[j][l].im[i]); } }
  for (int a = 0; a < NU; a++) for (int l = 0; l < NU; l++) {
    double cr[NMX], ci[NMX]; for (int i = 0; i < L->NM; i++) cr[i] = ci[i] = 0; double er = 0, ei = 0;
    for (int j = 0; j < NU; j++) { if (!Bset[j][l]) continue; const TM *b = &B[j][l];
      for (int p = 0; p < npy; p++) { int i = L->qi[p], jj = L->qj[p], k = L->qk[p]; cplx y = Y[a][j][i];
        double yr = creal(y), yi = cimag(y), xr = b->re[jj], xi = b->im[jj]; cr[k] += yr * xr - yi * xi; ci[k] += yr * xi + yi * xr; }
      double tr = 0, ti = 0;
      for (int d = 1; d <= dY; d++) for (int e = D - d + 1; e <= D; e++) { if (e < 0) continue;
        tr += ayr[a][j][d] * br[j][l][e] + ayi[a][j][d] * bi[j][l][e]; ti += ayr[a][j][d] * bi[j][l][e] + ayi[a][j][d] * br[j][l][e]; }
      er += tr + nr[a][j] * b->er + ni[a][j] * b->ei; ei += ti + nr[a][j] * b->ei + ni[a][j] * b->er; }
    for (int i = 0; i < L->NM; i++) { cr[i] = -cr[i]; ci[i] = -ci[i]; }
    if (a == l) cr[0] += 1;
    double s = er + ei; for (int i = 0; i < L->NM; i++) s += fabs(cr[i]) + fabs(ci[i]);
    if (!isfinite(s)) return 0; M[a][l] = s; }
  return 1; }
static int check_box(const cplx yc[NU], const Box *B, CheckOut *o) {
  memset(o, 0, sizeof *o); o->DF = 6; o->DJ = 3; o->sp = 9e9;
  static cplx Us[NG][NU], et[NG][NU];
  xg_init(B, &o->X); XG *X = &o->X;
  if (!to_nodes(yc, B, Us)) return 0;
  if (!expo(yc, X, o->E)) return 0;
  end_exponents(yc, X, o->E); trim_exponents(X, o->E);
  for (int j = 0; j < NU; j++) o->sc[j] = TNUL[j] ? .1 : yc[j];
  for (int j = 0; j < NU; j++) if (!TNUL[j]) {
    double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(X->al[k], (double)o->E[j][k]); o->sc[j] = yc[j] / xv; }
  rowdata(o->sc, o->E, X, &o->D);
  for (int g = 0; g < NG; g++) for (int j = 0; j < NU; j++) {
    double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(X->al[k] + X->be[k] * GX[g][k], (double)o->E[j][k]);
    et[g][j] = Us[g][j] / (o->sc[j] * xv); }
  const Lay *LF = &LAY[o->DF], *LJ = &LAY[o->DJ];
  for (int i = 0; i < LF->NM; i++) for (int j = 0; j < NU; j++) {
    cplx s = 0; for (int g = 0; g < NG; g++) s += LF->P[i][g] * et[g][j]; o->Cc[i][j] = s; }
  static TM cen[NU], F[NU]; XC xf; xc_init(&xf, LF, X);
  for (int j = 0; j < NU; j++) { tm_zero(LF, &cen[j]); for (int i = 0; i < LF->NM; i++) { cen[j].re[i] = creal(o->Cc[i][j]); cen[j].im[i] = cimag(o->Cc[i][j]); } }
  rows_tm(&o->D, cen, &xf, 0, F, NULL, NULL); xc_free(&xf);
  for (int j = 0; j < NU; j++) { o->fr[j] = tm_mr(LF, &F[j]); o->fi[j] = tm_mi(LF, &F[j]); }
  {
    static cplx Ji[NG][NU * NU];
    for (int g = 0; g < NG; g++) { double xv[3]; for (int k = 0; k < 3; k++) xv[k] = X->al[k] + X->be[k] * GX[g][k];
      cplx J[NU][NU], Iv[NU * NU]; rows_pt_jac(&o->D, et[g], xv, J);
      for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) Iv[a * NU + b] = a == b;
      if (!csolve(NU, J, Iv, NU)) return 0;
      for (int k = 0; k < NU * NU; k++) { if (!isfinite(creal(Iv[k])) || !isfinite(cimag(Iv[k]))) return 0; Ji[g][k] = Iv[k]; }
    }
    memset(o->Y, 0, sizeof o->Y);
    for (int m = 0; m < NY1; m++) for (int k = 0; k < NU * NU; k++) { cplx s = 0; for (int g = 0; g < NG; g++) s += PY1[m][g] * Ji[g][k]; o->Y[k / NU][k % NU][m] = s; } }
  for (int a = 0; a < NU; a++) { double A1 = 0, A2 = 0;
    for (int b = 0; b < NU; b++) { double nr = 0, ni = 0; for (int m = 0; m < NY1; m++) { nr += fabs(creal(o->Y[a][b][m])); ni += fabs(cimag(o->Y[a][b][m])); }
      A1 += nr * o->fr[b] + ni * o->fi[b]; A2 += ni * o->fr[b] + nr * o->fi[b]; }
    o->y0[a] = A1 > A2 ? A1 : A2; }
  static TM cj[NU], cb[NU], Jb[NU][NU]; int Jset[NU][NU];
  for (int j = 0; j < NU; j++) { tm_zero(LJ, &cj[j]);
    for (int i = 0; i < LF->NM; i++) { const int *e = LF->e[i];
      if (LF->dg[i] <= o->DJ) { int k = LJ->idx[e[0]][e[1]][e[2]]; cj[j].re[k] = creal(o->Cc[i][j]); cj[j].im[k] = cimag(o->Cc[i][j]); }
      else { cj[j].er += fabs(creal(o->Cc[i][j])); cj[j].ei += fabs(cimag(o->Cc[i][j])); } } }
  XC xj; xc_init(&xj, LJ, X);
  double r[NU], M[NU][NU]; for (int a = 0; a < NU; a++) r[a] = 1.5 * o->y0[a] + 1e-300;
  int ok = 0;
  for (int it = 0; it < 16; it++) {
    for (int j = 0; j < NU; j++) { tm_copy(LJ, &cj[j], &cb[j]); cb[j].er += r[j]; cb[j].ei += r[j]; }
    rows_tm(&o->D, cb, &xj, 1, NULL, Jb, Jset);
    if (!matrixM(LJ, (const cplx (*)[NU][NY1])o->Y, Jb, Jset, M)) { o->sp = 9e9; break; }
    o->sp = spec_rad(M);
    if (o->sp >= .9) break;
    int all = 1; for (int a = 0; a < NU; a++) { double s = o->y0[a]; for (int l = 0; l < NU; l++) s += M[a][l] * r[l]; if (!(s <= .97 * r[a])) all = 0; }
    if (all) { ok = 1; break; }
    double A[NU][NU], rn[NU]; for (int a = 0; a < NU; a++) { for (int l = 0; l < NU; l++) A[a][l] = (a == l ? .9 : 0) - M[a][l]; rn[a] = o->y0[a]; }
    if (!rsolve(NU, A, rn)) break;
    int neg = 0; for (int a = 0; a < NU; a++) if (!(rn[a] > 0)) neg = 1; if (neg) break;
    for (int a = 0; a < NU; a++) r[a] = (rn[a] > r[a] ? rn[a] : r[a]) * 1.02; }
  xc_free(&xj);
  memcpy(o->r, r, sizeof r); return ok; }
static const char *jkey(const char *s, const char *key) { char pat[160]; snprintf(pat, sizeof pat, "\"%s\":", key); const char *p = strstr(s, pat); return p ? p + strlen(pat) : NULL; }
#include <gmp.h>
/* whole-number polynomials in three variables, as in the Lean test: value = (p - m) / 2^s, coefficient by coefficient, |error| <= e / 2^s, every coefficient below bd.
   Lean packs the coefficients into one long number with 256 bits for each; here they are an array of 256-bit numbers: the same whole numbers, but only the
   84 (degree 6) or 20 (degree 3) slots that are in use are touched.  A product drops what is above the degree and adds its size to e. */
typedef unsigned long long u64; typedef unsigned __int128 u128;
typedef struct { int D, nm; mpz_t glim; } PLx;
typedef struct { int n; u64 p[84][4], m[84][4]; mpz_t e, bd; unsigned long s; int ok; } PM;      /* n: slots from n on are 0 */
typedef struct { PM r, i; } CPM;
static PLx XL6, XL2;
static int XMON[NMX][3], XDEG[84], XSUM[84][84], XUPTO[7];      /* monomials by degree, their products, how many have degree <= d */
#define SI 80
#define S_Q 16
static int nmonD(int D) { return (D + 1) * (D + 2) * (D + 3) / 6; }
static void plx_init(PLx *L, int D) { L->D = D; L->nm = nmonD(D); mpz_init(L->glim); mpz_ui_pow_ui(L->glim, 2, 240); }
static void exact_init(void) {
  int n = 0, at[7][7][7]; for (int g = 0; g <= 6; g++) { for (int a = 0; a <= g; a++) for (int b = 0; b <= g - a; b++) { XMON[n][0] = a; XMON[n][1] = b; XMON[n][2] = g - a - b; XDEG[n] = g; at[a][b][g - a - b] = n; n++; } XUPTO[g] = n; }
  for (int i = 0; i < 84; i++) for (int j = 0; j < 84; j++) XSUM[i][j] = XDEG[i] + XDEG[j] <= 6 ? at[XMON[i][0] + XMON[j][0]][XMON[i][1] + XMON[j][1]][XMON[i][2] + XMON[j][2]] : -1;
  plx_init(&XL6, 6); plx_init(&XL2, 3); }
/* 256-bit numbers, everything modulo 2^256 (the bounds bd make sure that nothing is cut off) */
static inline int size4(const u64 *a) { return a[3] ? 4 : a[2] ? 3 : a[1] ? 2 : a[0] ? 1 : 0; }
static inline void add4(u64 *o, const u64 *a, const u64 *b) { u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a[i] + b[i]; o[i] = (u64)c; c >>= 64; } }
static inline int less4(const u64 *a, const u64 *b) { for (int i = 3; i >= 0; i--) if (a[i] != b[i]) return a[i] < b[i]; return 0; }
static inline void sub4(u64 *o, const u64 *a, const u64 *b) { u64 w = 0; for (int i = 0; i < 4; i++) { u128 d = (u128)a[i] - b[i] - w; o[i] = (u64)d; w = (u64)(d >> 64) & 1; } }
static inline void shl4(u64 *o, const u64 *a, unsigned long k) { unsigned long q = k / 64, r = k % 64; for (int i = 3; i >= 0; i--) { u64 v = 0; if (i >= (int)q) { v = a[i - q] << r; if (r && i > (int)q) v |= a[i - q - 1] >> (64 - r); } o[i] = v; } }
static inline void shr4(u64 *o, const u64 *a, unsigned long k) { unsigned long q = k / 64, r = k % 64; for (int i = 0; i < 4; i++) { u64 v = 0; if (i + q < 4) { v = a[i + q] >> r; if (r && i + q + 1 < 4) v |= a[i + q + 1] << (64 - r); } o[i] = v; } }
static inline void addmul4(u64 *o, const u64 *a, int na, const u64 *b, int nb) { for (int i = 0; i < na; i++) { u64 c = 0; int k = i; for (int j = 0; j < nb && k < 4; j++, k++) { u128 t = (u128)a[i] * b[j] + o[k] + c; o[k] = (u64)t; c = (u64)(t >> 64); } for (; c && k < 4; k++) { u128 t = (u128)o[k] + c; o[k] = (u64)t; c = (u64)(t >> 64); } } }
static inline void sum5(u64 *s, const u64 *a) { u128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)s[i] + a[i]; s[i] = (u64)c; c >>= 64; } s[4] += (u64)c; }
static void to_mpz(mpz_t o, const u64 *a, int n) { mpz_import(o, n, -1, 8, 0, 0, a); }
static void from_mpz(u64 *o, const mpz_t a) { size_t n = 0; u64 t[8] = {0}; if (mpz_sizeinbase(a, 2) <= 512) mpz_export(t, &n, -1, 8, 0, 0, a); memcpy(o, t, 32); }
static void sizes(const PM *x, mpz_t o) { u64 s[5] = {0}; for (int i = 0; i < x->n; i++) { sum5(s, x->p[i]); sum5(s, x->m[i]); } to_mpz(o, s, 5); }      /* sum of all slots */
static void pm_init(PM *x) { x->n = 0; mpz_inits(x->e, x->bd, NULL); x->s = 0; x->ok = 1; }
static void pm_clear(PM *x) { mpz_clears(x->e, x->bd, NULL); }
static void slots(PM *o, const PM *x) { o->n = x->n; memcpy(o->p, x->p, 32 * (size_t)x->n); memcpy(o->m, x->m, 32 * (size_t)x->n); }
static void pm_copy(PM *o, const PM *x) { if (o == x) return; slots(o, x); mpz_set(o->e, x->e); mpz_set(o->bd, x->bd); o->s = x->s; o->ok = x->ok; }
static void pm_zero(PM *o) { o->n = 0; mpz_set_ui(o->e, 0); mpz_set_ui(o->bd, 0); o->s = 0; o->ok = 1; }
static void cpm_init(CPM *x) { pm_init(&x->r); pm_init(&x->i); }
static void cpm_clear(CPM *x) { pm_clear(&x->r); pm_clear(&x->i); }
static void cpm_copy(CPM *o, const CPM *x) { pm_copy(&o->r, &x->r); pm_copy(&o->i, &x->i); }
static void cpm_zero(CPM *o) { pm_zero(&o->r); pm_zero(&o->i); }
static int cpm_ok(const CPM *x) { return x->r.ok && x->i.ok; }
static int nothing(const PM *x) { for (int i = 0; i < x->n; i++) if (size4(x->p[i]) || size4(x->m[i])) return 0; return !mpz_sgn(x->e); }
static int xguard(const PLx *L, const mpz_t b) { return mpz_cmp(b, L->glim) < 0; }
static void pm_shiftTo(const PLx *L, unsigned long sig, const PM *x, PM *o) {      /* the same polynomial with the larger scale sig */
  unsigned long k = sig > x->s ? sig - x->s : 0; int xok = x->ok; if (k == 0) { if (o != x) { slots(o, x); mpz_set(o->e, x->e); mpz_set(o->bd, x->bd); } }
  else { o->n = x->n; for (int i = 0; i < x->n; i++) { shl4(o->p[i], x->p[i], k); shl4(o->m[i], x->m[i], k); } mpz_mul_2exp(o->e, x->e, k); mpz_mul_2exp(o->bd, x->bd, k); }
  o->s = sig; o->ok = xok && xguard(L, o->bd); }
static void pm_addsub(const PLx *L, const PM *x, const PM *y, int minus, PM *o) {
  unsigned long sig = x->s > y->s ? x->s : y->s; static PM a, b; static int ready = 0; if (!ready) { ready = 1; pm_init(&a); pm_init(&b); }
  pm_shiftTo(L, sig, x, &a); pm_shiftTo(L, sig, y, &b); int n = a.n > b.n ? a.n : b.n; static const u64 z[4] = {0, 0, 0, 0};
  for (int i = 0; i < n; i++) { const u64 *bp = i < b.n ? b.p[i] : z, *bm = i < b.n ? b.m[i] : z, *ap = i < a.n ? a.p[i] : z, *am = i < a.n ? a.m[i] : z; u64 q[4]; add4(q, ap, minus ? bm : bp); add4(o->m[i], am, minus ? bp : bm); memcpy(o->p[i], q, 32); }
  o->n = n; mpz_add(o->e, a.e, b.e); mpz_add(o->bd, a.bd, b.bd); o->s = sig; o->ok = a.ok && b.ok && xguard(L, o->bd); }
static void pm_add(const PLx *L, const PM *x, const PM *y, PM *o) { pm_addsub(L, x, y, 0, o); }
static void pm_sub(const PLx *L, const PM *x, const PM *y, PM *o) { pm_addsub(L, x, y, 1, o); }
static void pm_neg(const PM *x, PM *o) {
  o->n = x->n; for (int i = 0; i < x->n; i++) { u64 q[4]; memcpy(q, x->p[i], 32); memcpy(o->p[i], x->m[i], 32); memcpy(o->m[i], q, 32); }
  if (o != x) { mpz_set(o->e, x->e); mpz_set(o->bd, x->bd); o->s = x->s; o->ok = x->ok; } }
static void pm_mul(const PLx *L, const PM *x, const PM *y, PM *o) {      /* o is neither x nor y */
  static mpz_t ax, ay, e, t; static int ready = 0; if (!ready) { ready = 1; mpz_inits(ax, ay, e, t, NULL); }
  int nx = x->n < L->nm ? x->n : L->nm, ny = y->n < L->nm ? y->n : L->nm, yp[84], ym[84], n = 0; for (int j = 0; j < ny; j++) { yp[j] = size4(y->p[j]); ym[j] = size4(y->m[j]); }
  if (nx && ny) { int d = XDEG[nx - 1] + XDEG[ny - 1]; n = XUPTO[d < L->D ? d : L->D]; } memset(o->p, 0, 32 * (size_t)n); memset(o->m, 0, 32 * (size_t)n); o->n = n;
  for (int i = 0; i < nx; i++) { int a = size4(x->p[i]), b = size4(x->m[i]), up = XUPTO[L->D - XDEG[i]]; if (up > ny) up = ny; const int *to = XSUM[i];
    if (a) for (int j = 0; j < up; j++) { if (yp[j]) addmul4(o->p[to[j]], x->p[i], a, y->p[j], yp[j]); if (ym[j]) addmul4(o->m[to[j]], x->p[i], a, y->m[j], ym[j]); }
    if (b) for (int j = 0; j < up; j++) { if (ym[j]) addmul4(o->p[to[j]], x->m[i], b, y->m[j], ym[j]); if (yp[j]) addmul4(o->m[to[j]], x->m[i], b, y->p[j], yp[j]); } }
  sizes(x, ax); sizes(y, ay); mpz_mul(e, ax, y->e); mpz_mul(t, ay, x->e); mpz_add(e, e, t); mpz_mul(t, x->e, y->e); mpz_add(e, e, t);
  mpz_mul(t, ax, ay); mpz_add(e, e, t); sizes(o, t); mpz_sub(e, e, t);      /* all products less those that are kept */
  mpz_mul(o->bd, x->bd, y->bd); mpz_mul_ui(o->bd, o->bd, 2UL * (unsigned long)L->nm); mpz_set(o->e, e); o->s = x->s + y->s; o->ok = x->ok && y->ok && xguard(L, o->bd); }
static void pm_mulSmall(const PLx *L, unsigned long k, const PM *x, PM *o) {
  int xok = x->ok; u64 f[1] = {k}; o->n = x->n; for (int i = 0; i < x->n; i++) { u64 q[4] = {0}, r[4] = {0}; addmul4(q, x->p[i], 4, f, 1); addmul4(r, x->m[i], 4, f, 1); memcpy(o->p[i], q, 32); memcpy(o->m[i], r, 32); }
  mpz_mul_ui(o->e, x->e, k); mpz_mul_ui(o->bd, x->bd, k); o->s = x->s; o->ok = xok && xguard(L, o->bd); }
static void pm_norm(const PLx *L, unsigned long St, const PM *x, PM *o) {      /* down to the scale St: p and m are cancelled, coefficients cut off, one unit for each goes into e */
  if (!x->ok) { pm_zero(o); o->s = St; o->ok = 0; return; }
  if (x->s <= St) { pm_shiftTo(L, St, x, o); return; }
  unsigned long sh = x->s - St; int n = x->n, last = 0;
  for (int i = 0; i < n; i++) { u64 d[4]; int neg = less4(x->p[i], x->m[i]); if (neg) sub4(d, x->m[i], x->p[i]); else sub4(d, x->p[i], x->m[i]); shr4(d, d, sh); memcpy(neg ? o->m[i] : o->p[i], d, 32); memset(neg ? o->p[i] : o->m[i], 0, 32); if (size4(d)) last = i + 1; }
  o->n = last; static mpz_t t; static int ready = 0; if (!ready) { ready = 1; mpz_init(t); }
  mpz_set_ui(t, 1); mpz_mul_2exp(t, t, sh); mpz_sub_ui(t, t, 1); mpz_add(t, x->e, t); mpz_tdiv_q_2exp(t, t, sh); mpz_add_ui(o->e, t, (unsigned long)L->nm); sizes(o, o->bd); o->s = St; o->ok = xguard(L, o->bd); }
static void mag_round(const mpz_t m, unsigned long s, unsigned long St, mpz_t out) {
  if (St <= s) { unsigned long sh = s - St; mpz_t t; mpz_init(t); mpz_set_ui(t, 1); mpz_mul_2exp(t, t, sh); mpz_sub_ui(t, t, 1); mpz_add(out, m, t); mpz_tdiv_q_2exp(out, out, sh); mpz_clear(t); }
  else mpz_mul_2exp(out, m, St - s); }
static void pm_magAt(const PLx *L, unsigned long St, const PM *x, mpz_t out) {      /* sum of |coefficients| and the error, at the scale St */
  u64 s[5] = {0}; for (int i = 0; i < x->n && i < L->nm; i++) { u64 d[4]; if (less4(x->p[i], x->m[i])) sub4(d, x->m[i], x->p[i]); else sub4(d, x->p[i], x->m[i]); sum5(s, d); }
  mpz_t t; mpz_init(t); to_mpz(t, s, 5); mpz_add(t, t, x->e); mag_round(t, x->s, St, out); mpz_clear(t); }
static void cpm_add(const PLx *L, const CPM *x, const CPM *y, CPM *o) { pm_add(L, &x->r, &y->r, &o->r); pm_add(L, &x->i, &y->i, &o->i); }
static void cpm_sub(const PLx *L, const CPM *x, const CPM *y, CPM *o) { pm_sub(L, &x->r, &y->r, &o->r); pm_sub(L, &x->i, &y->i, &o->i); }
static void cpm_neg(const CPM *x, CPM *o) { pm_neg(&x->r, &o->r); pm_neg(&x->i, &o->i); }
static void cpm_mulR(const PLx *L, const PM *r, const CPM *x, CPM *o) { static PM a, b; static int ready = 0; if (!ready) { ready = 1; pm_init(&a); pm_init(&b); } pm_mul(L, r, &x->r, &a); pm_mul(L, r, &x->i, &b); pm_copy(&o->r, &a); pm_copy(&o->i, &b); }
static void cpm_mul(const PLx *L, const CPM *x, const CPM *y, CPM *o) {
  static PM rr, ii, ri, ir; static int ready = 0; if (!ready) { ready = 1; pm_init(&rr); pm_init(&ii); pm_init(&ri); pm_init(&ir); }
  pm_mul(L, &x->r, &y->r, &rr); pm_mul(L, &x->i, &y->i, &ii); pm_mul(L, &x->r, &y->i, &ri); pm_mul(L, &x->i, &y->r, &ir); pm_sub(L, &rr, &ii, &o->r); pm_add(L, &ri, &ir, &o->i); }
static void cpm_mulSmall(const PLx *L, unsigned long k, const CPM *x, CPM *o) { pm_mulSmall(L, k, &x->r, &o->r); pm_mulSmall(L, k, &x->i, &o->i); }
static void pm_constInt(unsigned long S, const mpz_t v, PM *o) {
  mpz_abs(o->bd, v); o->n = 1; from_mpz(mpz_sgn(v) < 0 ? o->m[0] : o->p[0], o->bd); memset(mpz_sgn(v) < 0 ? o->p[0] : o->m[0], 0, 32); mpz_set_ui(o->e, 0); o->s = S; o->ok = 1; }
static void pm_packLin(const PLx *L, unsigned long S, const mpz_t pc, const mpz_t h, int axis, PM *o) {      /* pc + h t_axis */
  o->n = 4; memset(o->p, 0, 4 * 32); memset(o->m, 0, 4 * 32); from_mpz(o->p[0], pc); int k = 0; for (int i = 1; i < 4; i++) if (XMON[i][axis] == 1) k = i; from_mpz(o->p[k], h); mpz_set_ui(o->e, 0);
  mpz_set(o->bd, mpz_cmp(pc, h) < 0 ? h : pc); o->s = S; o->ok = xguard(L, o->bd); }
static void pm_packOne(const PLx *L, unsigned long S, PM *o) { mpz_t v; mpz_init(v); mpz_ui_pow_ui(v, 2, S); pm_constInt(S, v, o); o->ok = xguard(L, o->bd); mpz_clear(v); }
static void ln_nrm(const PLx *L, const CPM *x, CPM *o) { pm_norm(L, SI, &x->r, &o->r); pm_norm(L, SI, &x->i, &o->i); }
static void ln_mul(const PLx *L, const CPM *x, const CPM *y, CPM *o) { static CPM t; static int ready = 0; if (!ready) { ready = 1; cpm_init(&t); } cpm_mul(L, x, y, &t); ln_nrm(L, &t, o); }
static void ln_mulR(const PLx *L, const PM *r, const CPM *x, CPM *o) { static CPM t; static int ready = 0; if (!ready) { ready = 1; cpm_init(&t); } cpm_mulR(L, r, x, &t); ln_nrm(L, &t, o); }
static void ln_pmulN(const PLx *L, const PM *x, const PM *y, PM *o) { static PM t; static int ready = 0; if (!ready) { ready = 1; pm_init(&t); } pm_mul(L, x, y, &t); pm_norm(L, SI, &t, o); }
static void fields(const PLx *L, const mpz_t chunk, int nf, int narrow, int box, const mpz_t rd, unsigned long S, PM *o) {      /* the fields of a packed polynomial of the certificate: lowest bit = sign; with box: terms above the degree and the radius go into e */
  mpz_t cur, fld; mpz_inits(cur, fld, NULL); mpz_set(cur, chunk); o->n = L->nm < nf ? L->nm : nf; memset(o->p, 0, 32 * (size_t)o->n); memset(o->m, 0, 32 * (size_t)o->n); mpz_set_ui(o->bd, 0); if (box) mpz_set(o->e, rd); else mpz_set_ui(o->e, 0);
  for (int k = 0; k < nf; k++) { int bw = narrow ? 64 : XDEG[k] <= 1 ? 96 : 80; mpz_fdiv_r_2exp(fld, cur, bw); mpz_tdiv_q_2exp(cur, cur, bw); int sgn = mpz_tstbit(fld, 0); mpz_tdiv_q_2exp(fld, fld, 1);
    if (k < o->n) { if (mpz_cmp(o->bd, fld) < 0) mpz_set(o->bd, fld); from_mpz(sgn ? o->m[k] : o->p[k], fld); } else mpz_add(o->e, o->e, fld); }
  o->s = S; o->ok = xguard(L, o->bd); mpz_clears(cur, fld, NULL); }
static void unpack_cen(const PLx *L, int degUsed, const mpz_t chunk, int box, const mpz_t rd, PM *o) { fields(L, chunk, degUsed <= 4 ? 35 : 84, 0, box, rd, 64, o); }
static void unpack_y3n(const mpz_t chunk, int nf, PM *o) { fields(&XL2, chunk, nf, 1, 0, NULL, 32, o); }
typedef struct {
  long G[9], E[30]; mpz_t rhoC[3], ucR[10], ucI[10], xA[3], xB[3], lam[4], rd[10], ell[10]; int degUsed; mpz_t uPolys[20], ys[200];
  long kP[6];
} NKCert;
static void cert_init(NKCert *c) {
  for (int k = 0; k < 3; k++) mpz_inits(c->rhoC[k], c->xA[k], c->xB[k], NULL); for (int j = 0; j < 10; j++) mpz_inits(c->ucR[j], c->ucI[j], c->rd[j], c->ell[j], NULL);
  for (int r = 0; r < 4; r++) mpz_init(c->lam[r]); for (int k = 0; k < 20; k++) mpz_init(c->uPolys[k]); for (int k = 0; k < 200; k++) mpz_init(c->ys[k]); c->degUsed = 6; for (int q = 0; q < 6; q++) c->kP[q] = 0; }
static void cert_clear(NKCert *c) {
  for (int k = 0; k < 3; k++) mpz_clears(c->rhoC[k], c->xA[k], c->xB[k], NULL); for (int j = 0; j < 10; j++) mpz_clears(c->ucR[j], c->ucI[j], c->rd[j], c->ell[j], NULL);
  for (int r = 0; r < 4; r++) mpz_clear(c->lam[r]); for (int k = 0; k < 20; k++) mpz_clear(c->uPolys[k]); for (int k = 0; k < 200; k++) mpz_clear(c->ys[k]); }
typedef struct { long a[3]; } Z3;
static Z3 z3(long x, long y, long z) { Z3 r = {{x, y, z}}; return r; }
static Z3 z3add(Z3 a, Z3 b) { return z3(a.a[0] + b.a[0], a.a[1] + b.a[1], a.a[2] + b.a[2]); }
static Z3 z3sub(Z3 a, Z3 b) { return z3(a.a[0] - b.a[0], a.a[1] - b.a[1], a.a[2] - b.a[2]); }
static Z3 z3smul(long c, Z3 a) { return z3(c * a.a[0], c * a.a[1], c * a.a[2]); }
static Z3 z3mn(Z3 a, Z3 b) { return z3(a.a[0] < b.a[0] ? a.a[0] : b.a[0], a.a[1] < b.a[1] ? a.a[1] : b.a[1], a.a[2] < b.a[2] ? a.a[2] : b.a[2]); }
static Z3 z3nat(Z3 a) { return z3(a.a[0] > 0 ? a.a[0] : 0, a.a[1] > 0 ? a.a[1] : 0, a.a[2] > 0 ? a.a[2] : 0); }
static Z3 z3mx(Z3 a, Z3 b) { return z3(a.a[0] > b.a[0] ? a.a[0] : b.a[0], a.a[1] > b.a[1] ? a.a[1] : b.a[1], a.a[2] > b.a[2] ? a.a[2] : b.a[2]); }
static Z3 rowZ3(const long *l, int n, int j) { return z3(3 * j < n ? l[3 * j] : 0, 3 * j + 1 < n ? l[3 * j + 1] : 0, 3 * j + 2 < n ? l[3 * j + 2] : 0); }
static const int XPAIRS[6][3] = {{0,1,4},{0,2,5},{0,3,6},{1,2,7},{1,3,8},{2,3,9}};
typedef struct { int neg, mass, nu, u[2]; } Term;
static const Term ROWT[4][6] = {
  {{0,0,1,{0,0}},{0,1,1,{1,0}},{0,2,1,{2,0}},{0,3,1,{3,0}}},
  {{0,0,2,{0,4}},{0,2,2,{2,7}},{0,3,2,{3,8}},{1,1,2,{1,4}},{1,2,2,{2,5}},{1,3,2,{3,6}}},
  {{0,0,2,{0,5}},{0,1,2,{1,7}},{0,3,2,{3,9}},{1,1,2,{1,4}},{1,2,2,{2,5}},{1,3,2,{3,6}}},
  {{0,0,2,{0,6}},{0,1,2,{1,8}},{0,2,2,{2,9}},{1,1,2,{1,4}},{1,2,2,{2,5}},{1,3,2,{3,6}}}};
static const int ROWTN[4] = {4, 6, 6, 6};
static void pairExp(const long *E, int i, int j, int R, Z3 out[4]) {
  Z3 nP = z3add(rowZ3(E, 30, i), rowZ3(E, 30, j)), m = z3mn(z3(0,0,0), nP), n = z3add(z3smul(3, rowZ3(E, 30, R)), z3smul(2, m)), M = z3mn(z3(0,0,0), n);
  out[0] = z3nat(z3sub(z3(0,0,0), m)); out[1] = z3nat(z3sub(nP, m)); out[2] = z3nat(z3sub(n, M)); out[3] = z3nat(z3sub(z3(0,0,0), M)); }
static Z3 termExp(const long *G, const long *E, const Term *t) {
  Z3 acc = t->mass == 0 ? z3(0,0,0) : rowZ3(G, 9, t->mass - 1); for (int k = 0; k < t->nu; k++) acc = z3add(acc, rowZ3(E, 30, t->u[k])); return acc; }
static Z3 minExp(const long *G, const long *E, int r) {
  Z3 m = termExp(G, E, &ROWT[r][ROWTN[r] - 1]); for (int k = ROWTN[r] - 2; k >= 0; k--) m = z3mn(termExp(G, E, &ROWT[r][k]), m); return m; }
static Z3 termShift(const long *G, const long *E, int r, int k) { return z3nat(z3sub(termExp(G, E, &ROWT[r][k]), minExp(G, E, r))); }
static Z3 expMax(const long *G, const long *E) {
  Z3 a = z3(0,0,0); for (int q = 0; q < 6; q++) { Z3 e[4]; pairExp(E, XPAIRS[q][0], XPAIRS[q][1], XPAIRS[q][2], e); a = z3mx(a, z3mx(z3mx(e[0], e[1]), z3mx(e[2], e[3]))); }
  Z3 s[4]; for (int r = 0; r < 4; r++) { s[r] = z3(0,0,0); for (int k = 0; k < ROWTN[r]; k++) s[r] = z3mx(s[r], termShift(G, E, r, k)); }
  return z3mx(a, z3mx(z3mx(s[0], s[1]), z3mx(s[2], s[3]))); }
static void ucC(const NKCert *c, int j, CPM *o) { pm_constInt(64, c->ucR[j], &o->r); pm_constInt(64, c->ucI[j], &o->i); }
static void oneC(CPM *o) { mpz_t v; mpz_init(v); mpz_ui_pow_ui(v, 2, SI); pm_constInt(SI, v, &o->r); pm_zero(&o->i); mpz_clear(v); }
typedef struct { int n[3]; PM *t[3]; } PowTab;
static void powtab_build(const PLx *L, const NKCert *c, Z3 mx, PowTab *P) {
  for (int k = 0; k < 3; k++) { P->n[k] = (int)mx.a[k] + 1; P->t[k] = malloc(sizeof(PM) * P->n[k]);
    PM x; pm_init(&x); pm_packLin(L, 64, c->xA[k], c->xB[k], k, &x);
    mpz_t v; mpz_init(v); mpz_ui_pow_ui(v, 2, SI); pm_init(&P->t[k][0]); pm_constInt(SI, v, &P->t[k][0]); mpz_clear(v);
    for (int e = 1; e < P->n[k]; e++) { pm_init(&P->t[k][e]); ln_pmulN(L, &P->t[k][e - 1], &x, &P->t[k][e]); }
    pm_clear(&x); } }
static void powtab_free(PowTab *P) { for (int k = 0; k < 3; k++) { for (int e = 0; e < P->n[k]; e++) pm_clear(&P->t[k][e]); free(P->t[k]); } }
static void xmon(const PLx *L, const PowTab *P, Z3 s, PM *o) {
  PM z, t; pm_init(&z); pm_init(&t);
  const PM *a = s.a[0] < P->n[0] ? &P->t[0][s.a[0]] : &z, *b = s.a[1] < P->n[1] ? &P->t[1][s.a[1]] : &z, *cc = s.a[2] < P->n[2] ? &P->t[2][s.a[2]] : &z;
  ln_pmulN(L, a, b, &t); ln_pmulN(L, &t, cc, o); pm_clear(&z); pm_clear(&t); }
static void pairO(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, int i, int j, Z3 a, Z3 b, CPM *o) {
  CPM ui, uj, cP, ee, t1, t2, xa; PM xb; cpm_init(&ui); cpm_init(&uj); cpm_init(&cP); cpm_init(&ee); cpm_init(&t1); cpm_init(&t2); cpm_init(&xa); pm_init(&xb);
  ucC(c, i, &ui); ucC(c, j, &uj); ln_mul(L, &ui, &uj, &cP); ln_mul(L, &eta[i], &eta[j], &ee); ln_mul(L, &cP, &ee, &t1);
  xmon(L, P, b, &xb); ln_mulR(L, &xb, &t1, &t2); xmon(L, P, a, &xa.r); pm_zero(&xa.i);
  cpm_add(L, &xa, &t2, o);
  cpm_clear(&ui); cpm_clear(&uj); cpm_clear(&cP); cpm_clear(&ee); cpm_clear(&t1); cpm_clear(&t2); cpm_clear(&xa); pm_clear(&xb); }
static void p2cC(long k, PM *o) { mpz_t v; mpz_init_set_ui(v, 2); pm_constInt((unsigned long)(k + 1), v, o); mpz_clear(v); }
static void cancC(const PLx *L, const CPM *x, CPM *o) { PM r; pm_init(&r); mpz_t v; mpz_init_set_ui(v, 2); pm_constInt(1, v, &r); ln_mulR(L, &r, x, o); mpz_clear(v); pm_clear(&r); }
static void ucS(const NKCert *c, int j, long k, CPM *o) { pm_constInt((unsigned long)(64 - k), c->ucR[j], &o->r); pm_constInt((unsigned long)(64 - k), c->ucI[j], &o->i); }
static void pairO2(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, int i, int j, Z3 a, Z3 b, long k, CPM *o) {
  CPM O; cpm_init(&O); pairO(L, c, P, eta, i, j, a, b, &O); PM t; pm_init(&t); p2cC(k, &t); ln_mulR(L, &t, &O, o); pm_clear(&t); cpm_clear(&O); }
static void pairQ2(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, int R, Z3 cc, long k, CPM *o) {
  CPM s1, s2, u, t1, cR3, ee, t2; PM xc; cpm_init(&s1); cpm_init(&s2); cpm_init(&u); cpm_init(&t1); cpm_init(&cR3); cpm_init(&ee); cpm_init(&t2); pm_init(&xc);
  ucS(c, R, k, &s1); ucS(c, R, k, &s2); ucC(c, R, &u); ln_mul(L, &s1, &s2, &t1); ln_mul(L, &t1, &u, &cR3);
  ln_mul(L, &eta[R], &eta[R], &ee); ln_mul(L, &cR3, &ee, &t2); xmon(L, P, cc, &xc); ln_mulR(L, &xc, &t2, o);
  cpm_clear(&s1); cpm_clear(&s2); cpm_clear(&u); cpm_clear(&t1); cpm_clear(&cR3); cpm_clear(&ee); cpm_clear(&t2); pm_clear(&xc); }
static void termCoef(const PLx *L, const NKCert *c, int r, const Term *t, CPM *o) {
  CPM pu, u, tmp; PM rp; cpm_init(&pu); cpm_init(&u); cpm_init(&tmp); pm_init(&rp);
  oneC(&pu); for (int k = 0; k < t->nu; k++) { ucC(c, t->u[k], &u); ln_mul(L, &pu, &u, &tmp); cpm_copy(&pu, &tmp); }
  if (t->mass) { pm_constInt(64, c->rhoC[t->mass - 1], &rp); ln_mulR(L, &rp, &pu, &tmp); cpm_copy(&pu, &tmp); }
  pm_constInt(64, c->lam[r], &rp); ln_mulR(L, &rp, &pu, &tmp);
  if (t->neg) cpm_neg(&tmp, o); else cpm_copy(o, &tmp);
  cpm_clear(&pu); cpm_clear(&u); cpm_clear(&tmp); pm_clear(&rp); }
static void etaProd(const PLx *L, const CPM *eta, const Term *t, int skip, CPM *o) {
  CPM acc, tmp; cpm_init(&acc); cpm_init(&tmp); oneC(&acc);
  for (int k = 0; k < t->nu; k++) { if (t->u[k] == skip) continue; ln_mul(L, &acc, &eta[t->u[k]], &tmp); cpm_copy(&acc, &tmp); }
  cpm_copy(o, &acc); cpm_clear(&acc); cpm_clear(&tmp); }
static int termHas(const Term *t, int l) { for (int k = 0; k < t->nu; k++) if (t->u[k] == l) return 1; return 0; }
static void rowsP(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, CPM *F) {
  CPM tc, te, tv, tmp, acc; PM xs; cpm_init(&tc); cpm_init(&te); cpm_init(&tv); cpm_init(&tmp); cpm_init(&acc); pm_init(&xs);
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr; cpm_zero(&acc);
    for (int k = 0; k < ROWTN[rr]; k++) { const Term *t = &ROWT[rr][k]; termCoef(L, c, rr, t, &tc); etaProd(L, eta, t, -1, &te); ln_mul(L, &tc, &te, &tmp);
      xmon(L, P, termShift(c->G, c->E, rr, k), &xs); ln_mulR(L, &xs, &tmp, &tv); cpm_add(L, &acc, &tv, &acc); }
    cpm_copy(&F[row], &acc); }
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1], R = XPAIRS[q][2]; Z3 e[4]; pairExp(c->E, i, j, R, e);
    CPM O, Q, a, b, d; cpm_init(&O); cpm_init(&Q); cpm_init(&a); cpm_init(&b); cpm_init(&d);
    pairO2(L, c, P, eta, i, j, e[0], e[1], c->kP[q], &O); pairQ2(L, c, P, eta, R, e[2], c->kP[q], &Q);
    ln_mul(L, &Q, &eta[R], &a); ln_mul(L, &O, &O, &b); ln_mul(L, &a, &b, &d); xmon(L, P, e[3], &tmp.r); pm_zero(&tmp.i); cpm_sub(L, &d, &tmp, &F[1 + q]);
    cpm_clear(&O); cpm_clear(&Q); cpm_clear(&a); cpm_clear(&b); cpm_clear(&d); }
  cpm_clear(&tc); cpm_clear(&te); cpm_clear(&tv); cpm_clear(&tmp); cpm_clear(&acc); pm_clear(&xs); }
static void jacP(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, CPM J[10][10]) {
  CPM tc, te, tv, tmp; PM xs; cpm_init(&tc); cpm_init(&te); cpm_init(&tv); cpm_init(&tmp); pm_init(&xs);
  for (int a = 0; a < 10; a++) for (int l = 0; l < 10; l++) cpm_zero(&J[a][l]);
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr;
    for (int l = 0; l < 10; l++) {
      for (int k = 0; k < ROWTN[rr]; k++) { const Term *t = &ROWT[rr][k]; if (!termHas(t, l)) continue;
        termCoef(L, c, rr, t, &tc); etaProd(L, eta, t, l, &te); ln_mul(L, &tc, &te, &tmp);
        xmon(L, P, termShift(c->G, c->E, rr, k), &xs); ln_mulR(L, &xs, &tmp, &tv); cpm_add(L, &J[row][l], &tv, &J[row][l]); } } }
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1], R = XPAIRS[q][2]; Z3 e[4]; pairExp(c->E, i, j, R, e);
    CPM O, Q, a, b, d, ui, uj, cP, f, g; cpm_init(&O); cpm_init(&Q); cpm_init(&a); cpm_init(&b); cpm_init(&d); cpm_init(&ui); cpm_init(&uj); cpm_init(&cP); cpm_init(&f); cpm_init(&g);
    pairO2(L, c, P, eta, i, j, e[0], e[1], c->kP[q], &O); pairQ2(L, c, P, eta, R, e[2], c->kP[q], &Q);
    ln_mul(L, &O, &O, &a); ln_mul(L, &Q, &a, &b); cpm_mulSmall(L, 3, &b, &J[1 + q][R]);
    ucC(c, i, &ui); ucC(c, j, &uj); ln_mul(L, &ui, &uj, &cP);
    for (int s = 0; s < 2; s++) { int l = s == 0 ? i : j, other = s == 0 ? j : i;
      ln_mul(L, &Q, &eta[R], &a); ln_mul(L, &a, &O, &b);
      ln_mul(L, &cP, &eta[other], &d); xmon(L, P, e[1], &xs); ln_mulR(L, &xs, &d, &f);
      { PM t2c; pm_init(&t2c); p2cC(c->kP[q], &t2c); CPM f2; cpm_init(&f2); ln_mulR(L, &t2c, &f, &f2); cpm_copy(&f, &f2); cpm_clear(&f2); pm_clear(&t2c); }
      ln_mul(L, &b, &f, &g); cpm_mulSmall(L, 2, &g, &J[1 + q][l]); }
    cpm_clear(&O); cpm_clear(&Q); cpm_clear(&a); cpm_clear(&b); cpm_clear(&d); cpm_clear(&ui); cpm_clear(&uj); cpm_clear(&cP); cpm_clear(&f); cpm_clear(&g); }
  { const int SR[4] = {0, 7, 8, 9}; CPM t; cpm_init(&t); for (int r = 0; r < 4; r++) for (int l = 0; l < 10; l++) { cancC(L, &J[SR[r]][l], &t); cpm_copy(&J[SR[r]][l], &t); } cpm_clear(&t); }
  cpm_clear(&tc); cpm_clear(&te); cpm_clear(&tv); cpm_clear(&tmp); pm_clear(&xs); }
typedef struct { int stage_ok, ok; mpz_t y0[10], qRd[10]; double need_over_rd[10]; double mil[10][10]; int row_ok[10]; } ExactDiag;
static void diag_init(ExactDiag *d) { for (int i = 0; i < 10; i++) mpz_inits(d->y0[i], d->qRd[i], NULL); }
static void diag_clear(ExactDiag *d) { for (int i = 0; i < 10; i++) mpz_clears(d->y0[i], d->qRd[i], NULL); }
static int XRES_VALID = 0, XRES_OK = 0;
static int is_zero(const CPM *x) { return nothing(&x->r) && nothing(&x->i) && x->r.ok && x->i.ok; }
static int exact_check(const NKCert *c, ExactDiag *dg) {
  dg->stage_ok = 0; dg->ok = 0;
  mpz_t bnd; mpz_init(bnd); mpz_ui_pow_ui(bnd, 2, 200); int okd = 1;
  for (int j = 0; j < 10; j++) { if (mpz_cmpabs(c->ucR[j], bnd) >= 0 || mpz_cmpabs(c->ucI[j], bnd) >= 0) okd = 0; }
  for (int k = 0; k < 3; k++) { if (mpz_sgn(c->rhoC[k]) < 0 || mpz_cmp(c->rhoC[k], bnd) >= 0 || mpz_sgn(c->xA[k]) < 0 || mpz_cmp(c->xA[k], bnd) >= 0 || mpz_sgn(c->xB[k]) < 0 || mpz_cmp(c->xB[k], bnd) >= 0) okd = 0;
    PM x; pm_init(&x); pm_packLin(&XL6, 64, c->xA[k], c->xB[k], k, &x); if (!x.ok) okd = 0; pm_packLin(&XL2, 64, c->xA[k], c->xB[k], k, &x); if (!x.ok) okd = 0; pm_clear(&x); }
  for (int r = 0; r < 4; r++) if (mpz_sgn(c->lam[r]) < 0 || mpz_cmp(c->lam[r], bnd) >= 0) okd = 0;
  for (int r = 0; r < 4; r++) if (mpz_sgn(c->lam[r]) <= 0) okd = 0;
  for (int k = 0; k < 3; k++) if (mpz_sgn(c->xB[k]) <= 0 || mpz_sgn(c->rhoC[k]) <= 0) okd = 0;
  for (int j = 0; j < 10; j++) if (mpz_sgn(c->ucR[j]) == 0 && mpz_sgn(c->ucI[j]) == 0) okd = 0;
  for (int q = 0; q < 6; q++) if (c->kP[q] < 0 || c->kP[q] > 64) okd = 0;
  mpz_clear(bnd); if (!okd) return 0;
  static CPM Y[10][10], F[10], eb[10], ec[10], J[10][10]; static int inited = 0;
  if (!inited) { for (int a = 0; a < 10; a++) { cpm_init(&F[a]); cpm_init(&eb[a]); cpm_init(&ec[a]); for (int b = 0; b < 10; b++) { cpm_init(&Y[a][b]); cpm_init(&J[a][b]); } } inited = 1; }
  for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) { unpack_y3n(c->ys[2 * (10 * a + b)], 4, &Y[a][b].r); unpack_y3n(c->ys[2 * (10 * a + b) + 1], 4, &Y[a][b].i); if (!cpm_ok(&Y[a][b])) return 0; }
  Z3 mx = expMax(c->G, c->E);
  mpz_t zr; mpz_init(zr);
  if (!XRES_VALID) {
    for (int j = 0; j < 10; j++) { unpack_cen(&XL6, c->degUsed, c->uPolys[2 * j], 0, zr, &ec[j].r); unpack_cen(&XL6, c->degUsed, c->uPolys[2 * j + 1], 0, zr, &ec[j].i); }
    XRES_OK = 1; for (int j = 0; j < 10; j++) if (!cpm_ok(&ec[j])) XRES_OK = 0;
    if (XRES_OK) { PowTab P6; powtab_build(&XL6, c, mx, &P6); rowsP(&XL6, c, &P6, ec, F); powtab_free(&P6);
      for (int j = 0; j < 10; j++) if (!cpm_ok(&F[j])) XRES_OK = 0; }
    XRES_VALID = 1; }
  if (!XRES_OK) { mpz_clear(zr); return 0; }
  for (int j = 0; j < 10; j++) { unpack_cen(&XL2, c->degUsed, c->uPolys[2 * j], 1, c->rd[j], &eb[j].r); unpack_cen(&XL2, c->degUsed, c->uPolys[2 * j + 1], 1, c->rd[j], &eb[j].i); if (!cpm_ok(&eb[j])) { mpz_clear(zr); return 0; } }
  PowTab P2; powtab_build(&XL2, c, mx, &P2); jacP(&XL2, c, &P2, eb, J); powtab_free(&P2);
  for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) if (!cpm_ok(&J[a][b])) { mpz_clear(zr); return 0; }
  dg->stage_ok = 1;
  mpz_t fRe[10], fIm[10], m, ar, ai, yr, yi, t, y0, qRd, mil, lim; for (int j = 0; j < 10; j++) mpz_inits(fRe[j], fIm[j], NULL); mpz_inits(m, ar, ai, yr, yi, t, y0, qRd, mil, lim, NULL);
  for (int j = 0; j < 10; j++) {
    pm_magAt(&XL6, SI, &F[j].r, m); mag_round(m, SI, 64, fRe[j]); pm_magAt(&XL6, SI, &F[j].i, m); mag_round(m, SI, 64, fIm[j]); }
  CPM prod, pr, Mil, one; cpm_init(&prod); cpm_init(&pr); cpm_init(&Mil); cpm_init(&one); pm_packOne(&XL2, 64, &one.r); pm_zero(&one.i);
  int all = 1, zero[10][10]; for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) zero[a][b] = is_zero(&J[a][b]);      /* zero entries add nothing */
  for (int i = 0; i < 10; i++) {
    mpz_set_ui(ar, 0); mpz_set_ui(ai, 0);
    for (int j = 0; j < 10; j++) { pm_magAt(&XL2, 64, &Y[i][j].r, yr); pm_magAt(&XL2, 64, &Y[i][j].i, yi);
      mpz_mul(t, yr, fRe[j]); mpz_add(ar, ar, t); mpz_mul(t, yi, fIm[j]); mpz_add(ar, ar, t);
      mpz_mul(t, yi, fRe[j]); mpz_add(ai, ai, t); mpz_mul(t, yr, fIm[j]); mpz_add(ai, ai, t); }
    if (mpz_cmp(ar, ai) >= 0) mpz_set(y0, ar); else mpz_set(y0, ai);
    mpz_ui_pow_ui(t, 2, 64); mpz_sub_ui(t, t, 1); mpz_add(y0, y0, t); mpz_tdiv_q_2exp(y0, y0, 64);
    mpz_set_ui(qRd, 0); int okM = 1;
    for (int l = 0; l < 10; l++) {
      cpm_zero(&prod);
      for (int j = 0; j < 10; j++) if (!zero[j][l]) { cpm_mul(&XL2, &Y[i][j], &J[j][l], &pr); cpm_add(&XL2, &prod, &pr, &prod); }
      if (i == l) cpm_sub(&XL2, &one, &prod, &Mil); else cpm_neg(&prod, &Mil);
      pm_magAt(&XL2, S_Q, &Mil.r, mil); pm_magAt(&XL2, S_Q, &Mil.i, t); mpz_add(mil, mil, t);
      dg->mil[i][l] = mpz_get_d(mil) / 65536.0;
      mpz_mul(t, mil, c->rd[l]); mpz_add(qRd, qRd, t); okM = okM && cpm_ok(&Mil); }
    mpz_set(dg->y0[i], y0); mpz_set(dg->qRd[i], qRd);
    mpz_mul_2exp(lim, c->rd[i], S_Q); int g1 = mpz_cmp(qRd, lim) < 0;
    mpz_mul_2exp(t, y0, S_Q); mpz_add(t, t, qRd); mpz_mul_2exp(lim, c->ell[i], S_Q); int g2 = mpz_cmp(t, lim) <= 0;
    int g3 = mpz_cmp(c->ell[i], c->rd[i]) < 0;
    mpz_ui_pow_ui(lim, 2, S_Q); mpz_sub_ui(lim, lim, 1); mpz_add(t, qRd, lim); mpz_tdiv_q_2exp(t, t, S_Q); mpz_add(t, t, y0);
    dg->need_over_rd[i] = mpz_sgn(c->rd[i]) > 0 ? mpz_get_d(t) / mpz_get_d(c->rd[i]) : 9e9;
    dg->row_ok[i] = okM; if (!(okM && g1 && g2 && g3)) all = 0; }
  cpm_clear(&prod); cpm_clear(&pr); cpm_clear(&Mil); cpm_clear(&one);
  for (int j = 0; j < 10; j++) mpz_clears(fRe[j], fIm[j], NULL); mpz_clears(m, ar, ai, yr, yi, t, y0, qRd, mil, lim, zr, NULL);
  dg->ok = all; return all; }
/* the comparisons of the test for n unknowns again, with new inner radii ell; everything else is as in the test before */
static int compare_again(int n, const mpz_t *rd, const mpz_t *ell, const mpz_t *y0, const mpz_t *qRd, const int *row_ok) {
  int all = 1; mpz_t a, b; mpz_inits(a, b, NULL);
  for (int i = 0; i < n; i++) { mpz_mul_2exp(a, rd[i], S_Q); int g1 = mpz_cmp(qRd[i], a) < 0; mpz_mul_2exp(a, y0[i], S_Q); mpz_add(a, a, qRd[i]); mpz_mul_2exp(b, ell[i], S_Q); if (!(row_ok[i] && g1 && mpz_cmp(a, b) <= 0 && mpz_cmp(ell[i], rd[i]) < 0)) all = 0; }
  mpz_clears(a, b, NULL); return all; }
static void rnd_mpz(mpz_t o, double x, int S) { double v = nearbyint(ldexp(x, S)); mpz_set_d(o, v); }
static int put_field(mpz_t cur, unsigned long *off, double coef, int S, int bw) {
  mpz_t V, f; mpz_inits(V, f, NULL); rnd_mpz(V, coef, S); int s = mpz_sgn(V) < 0; mpz_abs(V, V);
  int ok = mpz_sizeinbase(V, 2) <= (size_t)(bw - 1) || mpz_sgn(V) == 0;
  mpz_mul_2exp(f, V, 1); if (s) mpz_add_ui(f, f, 1); mpz_mul_2exp(f, f, *off); mpz_ior(cur, cur, f); *off += bw;
  mpz_clears(V, f, NULL); return ok; }
static void kp_auto(NKCert *c) {
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1];
    double a = hypot(mpz_get_d(c->ucR[i]), mpz_get_d(c->ucI[i])) / 18446744073709551616.0, b = hypot(mpz_get_d(c->ucR[j]), mpz_get_d(c->ucI[j])) / 18446744073709551616.0, cp = a * b;
    { double x1 = 1, x2 = 1; for (int kk = 0; kk < 3; kk++) { double xa = mpz_get_d(c->xA[kk]) / 18446744073709551616.0; long e = c->E[3 * i + kk] + c->E[3 * j + kk], m = e < 0 ? e : 0; x1 *= pow(xa, (double)-m); x2 *= pow(xa, (double)(e - m)); } cp *= x2; if (x1 > cp) cp = x1; }
    long k = 0; if (cp > 1) { double r = nearbyint(log2(cp)); k = r < 0 ? 0 : r > 64 ? 64 : (long)r; } c->kP[q] = k; } }
static int mid_exact(double l, double h) {
  mpq_t L, Hh, s, c; mpq_inits(L, Hh, s, c, NULL); mpq_set_d(L, l); mpq_set_d(Hh, h);
  mpq_add(s, L, Hh); mpq_set_d(c, .5 * (l + h)); mpq_mul_2exp(c, c, 1); int r = mpq_equal(s, c);
  mpq_sub(s, Hh, L); mpq_set_d(c, .5 * (h - l)); mpq_mul_2exp(c, c, 1); r = r && mpq_equal(s, c);
  mpq_clears(L, Hh, s, c, NULL); return r; }
static int build_cert_raw(const int G[3][3], const int Eu[NU][3], const double rhoc[3], const cplx uc_in[NU], const double al[3], const double be[3],
                          const Lay *LF, cplx (*Cc)[NU], cplx (*Y)[NU][NY1], int degUsed, NKCert *c) {
  for (int k = 0; k < 9; k++) c->G[k] = G[k / 3][k % 3];
  for (int j = 0; j < 10; j++) for (int k = 0; k < 3; k++) c->E[3 * j + k] = Eu[j][k];
  for (int k = 0; k < 3; k++) { rnd_mpz(c->rhoC[k], rhoc[k], 64); rnd_mpz(c->xA[k], al[k], 64); rnd_mpz(c->xB[k], be[k], 64); }
  for (int j = 0; j < 10; j++) { rnd_mpz(c->ucR[j], creal(uc_in[j]), 64); rnd_mpz(c->ucI[j], cimag(uc_in[j]), 64); }
  cplx uc[10]; double rc[3]; for (int j = 0; j < 10; j++) uc[j] = ldexp(mpz_get_d(c->ucR[j]), -64) + I * ldexp(mpz_get_d(c->ucI[j]), -64);
  for (int k = 0; k < 3; k++) rc[k] = ldexp(mpz_get_d(c->rhoC[k]), -64);
  for (int r = 0; r < 4; r++) { double mx = 0; for (int k = 0; k < ROWTN[r]; k++) { const Term *t = &ROWT[r][k]; cplx v = 1; if (t->mass) v *= rc[t->mass - 1]; for (int q = 0; q < t->nu; q++) v *= uc[t->u[q]]; if (cabs(v) > mx) mx = cabs(v); }
    rnd_mpz(c->lam[r], 1.0 / mx, 64); }
  c->degUsed = degUsed; int nts = degUsed <= 4 ? 35 : 84, ok = 1;
  kp_auto(c);
  for (int j = 0; j < 10; j++) for (int part = 0; part < 2; part++) {
    mpz_t cur; mpz_init(cur); unsigned long off = 0;
    for (int k = 0; k < nts; k++) { const int *t = XMON[k]; int dg = t[0] + t[1] + t[2], bw = dg <= 1 ? 96 : 80;
      double v = 0; if (dg <= LF->D) { int idx = LF->idx[t[0]][t[1]][t[2]]; v = part ? cimag(Cc[idx][j]) : creal(Cc[idx][j]); }
      ok &= put_field(cur, &off, v, 64, bw); }
    mpz_set(c->uPolys[2 * j + part], cur); mpz_clear(cur); }
  for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) for (int part = 0; part < 2; part++) {
    mpz_t cur; mpz_init(cur); unsigned long off = 0;
    for (int m = 0; m < 4; m++) ok &= put_field(cur, &off, part ? cimag(Y[a][b][m]) : creal(Y[a][b][m]), 32, 64);
    mpz_set(c->ys[2 * (10 * a + b) + part], cur); mpz_clear(cur); }
  return ok; }
static int build_cert(const CheckOut *o, NKCert *c) {
  for (int k = 0; k < 3; k++) if (!mid_exact(o->X.lo[k], o->X.hi[k]) || ldexp(o->X.al[k], 64) != floor(ldexp(o->X.al[k], 64)) || ldexp(o->X.be[k], 64) != floor(ldexp(o->X.be[k], 64))) return 0;
  return build_cert_raw((const int (*)[3])o->D.G, (const int (*)[3])o->D.Eu, o->D.rhoc, o->D.uc, o->X.al, o->X.be, &LAY[o->DF], (cplx (*)[NU])o->Cc, (cplx (*)[NU][NY1])o->Y, 6, c); }
static int tune_exact(NKCert *c, const double *r0, ExactDiag *dg) {
  int ok = 0; XRES_VALID = 0; double prev = 9e99;
  for (int j = 0; j < 10; j++) { rnd_mpz(c->rd[j], r0[j], 64); if (mpz_cmp_ui(c->rd[j], 1) < 0) mpz_set_ui(c->rd[j], 1); }
  mpz_t need, t, lim; mpz_inits(need, t, lim, NULL);
  for (int it = 0; it < 12; it++) {
    for (int j = 0; j < 10; j++) { mpz_sub_ui(c->ell[j], c->rd[j], 1); }
    exact_check(c, dg);
    if (!dg->stage_ok) break;
    double mr = 0; for (int j = 0; j < 10; j++) if (dg->need_over_rd[j] > mr) mr = dg->need_over_rd[j];
    if (mr <= 0.85) {
      for (int j = 0; j < 10; j++) { mpz_ui_pow_ui(lim, 2, S_Q); mpz_sub_ui(lim, lim, 1); mpz_add(need, dg->qRd[j], lim); mpz_tdiv_q_2exp(need, need, S_Q); mpz_add(need, need, dg->y0[j]);
        mpz_sub(t, c->rd[j], need); mpz_tdiv_q_ui(t, t, 4); if (mpz_cmp_ui(t, 1) < 0) mpz_set_ui(t, 1); mpz_add(t, t, need);
        mpz_sub_ui(lim, c->rd[j], 1); if (mpz_cmp(t, lim) > 0) mpz_set(t, lim); mpz_set(c->ell[j], t); }
      ok = compare_again(10, (const mpz_t *)c->rd, (const mpz_t *)c->ell, (const mpz_t *)dg->y0, (const mpz_t *)dg->qRd, dg->row_ok); break; }
    for (int j = 0; j < 10; j++) { mpz_ui_pow_ui(lim, 2, S_Q); mpz_sub_ui(lim, lim, 1); mpz_add(need, dg->qRd[j], lim); mpz_tdiv_q_2exp(need, need, S_Q); mpz_add(need, need, dg->y0[j]);
      mpz_mul_ui(t, need, 13); mpz_tdiv_q_ui(t, t, 10); mpz_add_ui(t, t, 1); if (mpz_cmp(t, c->rd[j]) > 0) mpz_set(c->rd[j], t); }
    if ((mr > 50 && it >= 3) || (it >= 3 && mr > 1.05 * prev)) break;
    prev = mr; }
  mpz_clears(need, t, lim, NULL); return ok; }
static void wr_list_l(FILE *f, const long *v, int n) { fputc('[', f); for (int i = 0; i < n; i++) fprintf(f, "%s%ld", i ? ", " : "", v[i]); fputc(']', f); }
static void wr_list_z(FILE *f, mpz_t *v, int n) { fputc('[', f); for (int i = 0; i < n; i++) { if (i) fputs(", ", f); mpz_out_str(f, 10, v[i]); } fputc(']', f); }
static int jzlist(const char *s, const char *key, mpz_t *out, int max) {
  const char *p = jkey(s, key); if (!p) return -1; while (*p == ' ') p++;
  if (*p != '[') { char buf[4096]; int n = 0; while ((*p == '-' || (*p >= '0' && *p <= '9')) && n < 4095) buf[n++] = *p++; buf[n] = 0; if (max > 0) mpz_set_str(out[0], buf, 10); return 1; }
  p++; int n = 0;
  while (*p && *p != ']') { while (*p == ' ' || *p == ',') p++; if (*p == ']') break;
    const char *q = p; while (*q == '-' || (*q >= '0' && *q <= '9')) q++;
    if (q == p) return -2; size_t len = q - p; char *buf = malloc(len + 1); memcpy(buf, p, len); buf[len] = 0; if (n < max) mpz_set_str(out[n], buf, 10); free(buf); n++; p = q; }
  return n; }
typedef struct { CPM a, b; } RNG;
typedef struct { RNG v, d; } DRG;
typedef struct { NKCert c; mpz_t up[40], ys[800], rd[20], ell[20], wR[10], wI[10], D0R, D0I; int J; } PCert;
static void rg_init(RNG *x) { cpm_init(&x->a); cpm_init(&x->b); }
static void rg_clear(RNG *x) { cpm_clear(&x->a); cpm_clear(&x->b); }
static void rg_copy(RNG *o, const RNG *x) { cpm_copy(&o->a, &x->a); cpm_copy(&o->b, &x->b); }
static void rg_zero(RNG *o) { cpm_zero(&o->a); cpm_zero(&o->b); }
static void rg_add(const PLx *L, const RNG *x, const RNG *y, RNG *o) { cpm_add(L, &x->a, &y->a, &o->a); cpm_add(L, &x->b, &y->b, &o->b); }
static void rg_sub(const PLx *L, const RNG *x, const RNG *y, RNG *o) { cpm_sub(L, &x->a, &y->a, &o->a); cpm_sub(L, &x->b, &y->b, &o->b); }
static void rg_mul(const PLx *L, const CPM *D, const RNG *x, const RNG *y, RNG *o) {
  CPM t1, t2, t3, s, ra; cpm_init(&t1); cpm_init(&t2); cpm_init(&t3); cpm_init(&s); cpm_init(&ra);
  ln_mul(L, &x->a, &y->a, &t1); ln_mul(L, &x->b, &y->b, &t2); ln_mul(L, D, &t2, &t3); cpm_add(L, &t1, &t3, &s); cancC(L, &s, &ra);
  ln_mul(L, &x->a, &y->b, &t1); ln_mul(L, &x->b, &y->a, &t2); cpm_add(L, &t1, &t2, &s); cancC(L, &s, &o->b); cpm_copy(&o->a, &ra);
  cpm_clear(&t1); cpm_clear(&t2); cpm_clear(&t3); cpm_clear(&s); cpm_clear(&ra); }
static void rg_mulC(const PLx *L, const CPM *k, const RNG *x, RNG *o) { ln_mul(L, k, &x->a, &o->a); ln_mul(L, k, &x->b, &o->b); }
static void rg_mulR(const PLx *L, const PM *r, const RNG *x, RNG *o) { ln_mulR(L, r, &x->a, &o->a); ln_mulR(L, r, &x->b, &o->b); }
static void rg_small(const PLx *L, unsigned long k, const RNG *x, RNG *o) { cpm_mulSmall(L, k, &x->a, &o->a); cpm_mulSmall(L, k, &x->b, &o->b); }
static void rg_one(RNG *o) { oneC(&o->a); cpm_zero(&o->b); }
static void rg_ofpm(const PM *x, RNG *o) { rg_zero(o); pm_copy(&o->a.r, x); }
static int rg_ok(const RNG *x) { return cpm_ok(&x->a) && cpm_ok(&x->b); }
static void dr_init(DRG *x) { rg_init(&x->v); rg_init(&x->d); }
static void dr_clear(DRG *x) { rg_clear(&x->v); rg_clear(&x->d); }
static void dr_copy(DRG *o, const DRG *x) { rg_copy(&o->v, &x->v); rg_copy(&o->d, &x->d); }
static void dr_mul(const PLx *L, const CPM *D, const DRG *x, const DRG *y, DRG *o) {
  RNG v, t1, t2, s, z; rg_init(&v); rg_init(&t1); rg_init(&t2); rg_init(&s); rg_init(&z); CPM q; cpm_init(&q);
  rg_mul(L, D, &x->v, &y->v, &v); rg_mul(L, D, &x->d, &y->v, &t1); rg_mul(L, D, &x->v, &y->d, &t2); rg_add(L, &t1, &t2, &s);
  ln_mul(L, &x->v.b, &y->v.b, &q); cancC(L, &q, &z.a); cpm_zero(&z.b); rg_add(L, &s, &z, &o->d); rg_copy(&o->v, &v);
  rg_clear(&v); rg_clear(&t1); rg_clear(&t2); rg_clear(&s); rg_clear(&z); cpm_clear(&q); }
static void dr_mulC(const PLx *L, const CPM *k, const DRG *x, DRG *o) { rg_mulC(L, k, &x->v, &o->v); rg_mulC(L, k, &x->d, &o->d); }
static void dr_mulR(const PLx *L, const PM *r, const DRG *x, DRG *o) { rg_mulR(L, r, &x->v, &o->v); rg_mulR(L, r, &x->d, &o->d); }
static void dr_add(const PLx *L, const DRG *x, const DRG *y, DRG *o) { rg_add(L, &x->v, &y->v, &o->v); rg_add(L, &x->d, &y->d, &o->d); }
static void dr_sub(const PLx *L, const DRG *x, const DRG *y, DRG *o) { rg_sub(L, &x->v, &y->v, &o->v); rg_sub(L, &x->d, &y->d, &o->d); }
static void dr_ofrg(const RNG *x, DRG *o) { rg_copy(&o->v, x); rg_zero(&o->d); }
static void ringvars(const PLx *L, const PCert *p, const CPM u[20], RNG et[10], CPM *D) {
  CPM w; cpm_init(&w);
  for (int j = 0; j < 10; j++) { cpm_copy(&et[j].a, &u[j]); pm_constInt(64, p->wR[j], &w.r); pm_constInt(64, p->wI[j], &w.i);
    if (j == p->J) cpm_copy(&et[j].b, &w); else ln_mul(L, &w, &u[j < p->J ? 10 + j : 9 + j], &et[j].b); }
  pm_constInt(64, p->D0R, &w.r); pm_constInt(64, p->D0I, &w.i); ln_mul(L, &w, &u[19], D); cpm_clear(&w); }
static void coefP(const PLx *L, const NKCert *c, int q, CPM *cP, CPM *cR3) {
  CPM a, b, t; cpm_init(&a); cpm_init(&b); cpm_init(&t); ucC(c, XPAIRS[q][0], &a); ucC(c, XPAIRS[q][1], &b); ln_mul(L, &a, &b, cP);
  ucS(c, XPAIRS[q][2], c->kP[q], &a); ln_mul(L, &a, &a, &t); ucC(c, XPAIRS[q][2], &b); ln_mul(L, &t, &b, cR3); cpm_clear(&a); cpm_clear(&b); cpm_clear(&t); }
static void pairOQ(const PLx *L, const NKCert *c, const PowTab *P, const CPM *D, const RNG et[10], int q, const Z3 e[4], const CPM *cP, const CPM *cR3, RNG *O, RNG *Q) {
  int i = XPAIRS[q][0], j = XPAIRS[q][1], R = XPAIRS[q][2]; RNG t, s; rg_init(&t); rg_init(&s); PM x; pm_init(&x);
  rg_mul(L, D, &et[i], &et[j], &t); rg_mulC(L, cP, &t, &t); xmon(L, P, e[1], &x); rg_mulR(L, &x, &t, &t); xmon(L, P, e[0], &x); rg_ofpm(&x, &s); rg_add(L, &s, &t, &s);
  p2cC(c->kP[q], &x); rg_mulR(L, &x, &s, O);
  rg_mul(L, D, &et[R], &et[R], &t); rg_mulC(L, cR3, &t, &t); xmon(L, P, e[2], &x); rg_mulR(L, &x, &t, Q); rg_clear(&t); rg_clear(&s); pm_clear(&x); }
static void rows20(const PLx *L, const NKCert *c, const PowTab *P, const CPM *D, const RNG et[10], RNG F[10]) {
  RNG acc, t, u; rg_init(&acc); rg_init(&t); rg_init(&u); CPM tc; cpm_init(&tc); PM x; pm_init(&x);
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr; rg_zero(&acc);
    for (int k = 0; k < ROWTN[rr]; k++) { const Term *T = &ROWT[rr][k]; rg_one(&t); for (int a = 0; a < T->nu; a++) { rg_mul(L, D, &t, &et[T->u[a]], &u); rg_copy(&t, &u); }
      termCoef(L, c, rr, T, &tc); rg_mulC(L, &tc, &t, &t); xmon(L, P, termShift(c->G, c->E, rr, k), &x); rg_mulR(L, &x, &t, &t); rg_add(L, &acc, &t, &acc); }
    rg_copy(&F[row], &acc); }
  CPM cP, cR3; cpm_init(&cP); cpm_init(&cR3); RNG O, Q; rg_init(&O); rg_init(&Q);
  for (int q = 0; q < 6; q++) { Z3 e[4]; pairExp(c->E, XPAIRS[q][0], XPAIRS[q][1], XPAIRS[q][2], e); coefP(L, c, q, &cP, &cR3); pairOQ(L, c, P, D, et, q, e, &cP, &cR3, &O, &Q);
    rg_mul(L, D, &Q, &et[XPAIRS[q][2]], &t); rg_mul(L, D, &O, &O, &u); rg_mul(L, D, &t, &u, &acc); xmon(L, P, e[3], &x); rg_ofpm(&x, &t); rg_sub(L, &acc, &t, &F[1 + q]); }
  cpm_clear(&cP); cpm_clear(&cR3); rg_clear(&O); rg_clear(&Q); rg_clear(&acc); rg_clear(&t); rg_clear(&u); cpm_clear(&tc); pm_clear(&x); }
static void parts20(const PLx *L, const NKCert *c, const PowTab *P, const CPM *D, const RNG et[10], RNG part[10][10], int nz[10][10]) {
  RNG t, u, v; rg_init(&t); rg_init(&u); rg_init(&v); CPM tc; cpm_init(&tc); PM x; pm_init(&x);
  for (int a = 0; a < 10; a++) for (int l = 0; l < 10; l++) { rg_zero(&part[a][l]); nz[a][l] = 0; }
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr;
    for (int l = 0; l < 10; l++) for (int k = 0; k < ROWTN[rr]; k++) { const Term *T = &ROWT[rr][k]; if (!termHas(T, l)) continue;
      rg_one(&t); for (int a = 0; a < T->nu; a++) if (T->u[a] != l) { rg_mul(L, D, &t, &et[T->u[a]], &u); rg_copy(&t, &u); }
      termCoef(L, c, rr, T, &tc); rg_mulC(L, &tc, &t, &t); xmon(L, P, termShift(c->G, c->E, rr, k), &x); rg_mulR(L, &x, &t, &t); rg_add(L, &part[row][l], &t, &part[row][l]); nz[row][l] = 1; } }
  CPM cP, cR3; cpm_init(&cP); cpm_init(&cR3); RNG O, Q, OO, QR; rg_init(&O); rg_init(&Q); rg_init(&OO); rg_init(&QR);
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1], R = XPAIRS[q][2]; Z3 e[4]; pairExp(c->E, i, j, R, e); coefP(L, c, q, &cP, &cR3); pairOQ(L, c, P, D, et, q, e, &cP, &cR3, &O, &Q);
    rg_mul(L, D, &O, &O, &OO); rg_mul(L, D, &Q, &OO, &t); rg_small(L, 3, &t, &part[1 + q][R]); nz[1 + q][R] = 1;
    rg_mul(L, D, &Q, &et[R], &QR); rg_mul(L, D, &QR, &O, &u);
    for (int s = 0; s < 2; s++) { int l = s ? j : i, o = s ? i : j; rg_mulC(L, &cP, &et[o], &t); xmon(L, P, e[1], &x); rg_mulR(L, &x, &t, &t); p2cC(c->kP[q], &x); rg_mulR(L, &x, &t, &t);
      rg_mul(L, D, &u, &t, &v); rg_small(L, 2, &v, &part[1 + q][l]); nz[1 + q][l] = 1; } }
  cpm_clear(&cP); cpm_clear(&cR3); rg_clear(&O); rg_clear(&Q); rg_clear(&OO); rg_clear(&QR); rg_clear(&t); rg_clear(&u); rg_clear(&v); cpm_clear(&tc); pm_clear(&x); }
static int drows20(const PLx *L, const NKCert *c, const PowTab *P, const CPM *D, const RNG et[10], RNG dD[10]) {
  int ok = 1; DRG dt[10], acc, t, u; for (int j = 0; j < 10; j++) { dr_init(&dt[j]); dr_ofrg(&et[j], &dt[j]); } dr_init(&acc); dr_init(&t); dr_init(&u); CPM tc; cpm_init(&tc); PM x; pm_init(&x); RNG one; rg_init(&one); rg_one(&one);
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr; rg_zero(&acc.v); rg_zero(&acc.d);
    for (int k = 0; k < ROWTN[rr]; k++) { const Term *T = &ROWT[rr][k]; dr_ofrg(&one, &t); for (int a = 0; a < T->nu; a++) { dr_mul(L, D, &t, &dt[T->u[a]], &u); dr_copy(&t, &u); }
      termCoef(L, c, rr, T, &tc); dr_mulC(L, &tc, &t, &t); xmon(L, P, termShift(c->G, c->E, rr, k), &x); dr_mulR(L, &x, &t, &t); dr_add(L, &acc, &t, &acc); }
    ok = ok && rg_ok(&acc.v) && rg_ok(&acc.d); rg_copy(&dD[row], &acc.d); }
  CPM cP, cR3; cpm_init(&cP); cpm_init(&cR3); DRG O, Q, s; dr_init(&O); dr_init(&Q); dr_init(&s); RNG r; rg_init(&r);
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1], R = XPAIRS[q][2]; Z3 e[4]; pairExp(c->E, i, j, R, e); coefP(L, c, q, &cP, &cR3);
    dr_mul(L, D, &dt[i], &dt[j], &t); dr_mulC(L, &cP, &t, &t); xmon(L, P, e[1], &x); dr_mulR(L, &x, &t, &t); xmon(L, P, e[0], &x); rg_ofpm(&x, &r); dr_ofrg(&r, &s); dr_add(L, &s, &t, &s); p2cC(c->kP[q], &x); dr_mulR(L, &x, &s, &O);
    dr_mul(L, D, &dt[R], &dt[R], &t); dr_mulC(L, &cR3, &t, &t); xmon(L, P, e[2], &x); dr_mulR(L, &x, &t, &Q);
    dr_mul(L, D, &Q, &dt[R], &t); dr_mul(L, D, &O, &O, &u); dr_mul(L, D, &t, &u, &acc); xmon(L, P, e[3], &x); rg_ofpm(&x, &r); dr_ofrg(&r, &s); dr_sub(L, &acc, &s, &acc);
    ok = ok && rg_ok(&acc.v) && rg_ok(&acc.d); rg_copy(&dD[1 + q], &acc.d); }
  for (int j = 0; j < 10; j++) dr_clear(&dt[j]); dr_clear(&acc); dr_clear(&t); dr_clear(&u); cpm_clear(&tc); pm_clear(&x); rg_clear(&one); cpm_clear(&cP); cpm_clear(&cR3); dr_clear(&O); dr_clear(&Q); dr_clear(&s); rg_clear(&r); return ok; }
typedef struct { const char *stage; int ok; mpz_t y0[20], qRd[20]; double mil[20][20];  int row_ok[20]; } PDiag;
static int PRES_VALID = 0; static const char *PRES_WHY = ""; static mpz_t PfRe[20], PfIm[20]; static CPM PY[20][20]; static mpz_t PyR[20][20], PyI[20][20];
static int pdata_ok(const PCert *p) { const NKCert *c = &p->c; mpz_t b; mpz_init(b); mpz_ui_pow_ui(b, 2, 200); int ok = 1;
  for (int j = 0; j < 10; j++) { if (mpz_cmpabs(c->ucR[j], b) >= 0 || mpz_cmpabs(c->ucI[j], b) >= 0 || mpz_cmpabs(p->wR[j], b) >= 0 || mpz_cmpabs(p->wI[j], b) >= 0) ok = 0; if (!mpz_sgn(c->ucR[j]) && !mpz_sgn(c->ucI[j])) ok = 0; }
  for (int k = 0; k < 3; k++) { if (mpz_sgn(c->rhoC[k]) <= 0 || mpz_cmp(c->rhoC[k], b) >= 0 || mpz_sgn(c->xA[k]) < 0 || mpz_cmp(c->xA[k], b) >= 0 || mpz_sgn(c->xB[k]) <= 0 || mpz_cmp(c->xB[k], b) >= 0) ok = 0; }
  for (int r = 0; r < 4; r++) if (mpz_sgn(c->lam[r]) <= 0 || mpz_cmp(c->lam[r], b) >= 0) ok = 0; for (int q = 0; q < 6; q++) if (c->kP[q] < 0 || c->kP[q] > 64) ok = 0;
  if (p->J < 0 || p->J > 9 || mpz_cmpabs(p->D0R, b) >= 0 || mpz_cmpabs(p->D0I, b) >= 0) ok = 0; mpz_clear(b); return ok; }
static int is0(const CPM *x) { return nothing(&x->r) && nothing(&x->i); }
static int pair_check(const PCert *p, PDiag *dg) {
  const NKCert *c = &p->c; dg->ok = 0; dg->stage = "ok"; static int inited = 0; static CPM u[20]; static RNG et[10], F[10], part[10][10], dD[10]; static CPM J[20][20]; mpz_t zr; mpz_init(zr);
  if (!inited) { inited = 1; for (int i = 0; i < 20; i++) { cpm_init(&u[i]); mpz_inits(PfRe[i], PfIm[i], NULL); for (int j = 0; j < 20; j++) { cpm_init(&PY[i][j]); mpz_inits(PyR[i][j], PyI[i][j], NULL); cpm_init(&J[i][j]); } }
    for (int j = 0; j < 10; j++) { rg_init(&et[j]); rg_init(&F[j]); rg_init(&dD[j]); for (int l = 0; l < 10; l++) rg_init(&part[j][l]); } }
  CPM D; cpm_init(&D); Z3 mx = expMax(c->G, c->E); int ok = 1;
  if (!PRES_VALID) { PRES_VALID = 1; PRES_WHY = "";
    if (!pdata_ok(p)) PRES_WHY = "dataOKP";
    if (!*PRES_WHY) { for (int i = 0; i < 20; i++) for (int j = 0; j < 20; j++) { unpack_y3n(p->ys[2 * (20 * i + j)], 4, &PY[i][j].r); unpack_y3n(p->ys[2 * (20 * i + j) + 1], 4, &PY[i][j].i); if (!cpm_ok(&PY[i][j])) ok = 0;
        pm_magAt(&XL2, 64, &PY[i][j].r, PyR[i][j]); pm_magAt(&XL2, 64, &PY[i][j].i, PyI[i][j]); } if (!ok) PRES_WHY = "Y"; }
    if (!*PRES_WHY) { for (int j = 0; j < 20; j++) { unpack_cen(&XL6, c->degUsed, p->up[2 * j], 0, zr, &u[j].r); unpack_cen(&XL6, c->degUsed, p->up[2 * j + 1], 0, zr, &u[j].i); if (!cpm_ok(&u[j])) ok = 0; } if (!ok) PRES_WHY = "centre"; }
    if (!*PRES_WHY) { ringvars(&XL6, p, u, et, &D); for (int j = 0; j < 10; j++) if (!rg_ok(&et[j])) ok = 0; if (!cpm_ok(&D)) ok = 0; if (!ok) PRES_WHY = "ring_centre"; }
    if (!*PRES_WHY) { PowTab P6; powtab_build(&XL6, c, mx, &P6); rows20(&XL6, c, &P6, &D, et, F); powtab_free(&P6); for (int k = 0; k < 10; k++) if (!rg_ok(&F[k])) ok = 0; if (!ok) PRES_WHY = "residual"; }
    if (!*PRES_WHY) { mpz_t m; mpz_init(m); for (int j = 0; j < 20; j++) { const CPM *f = j < 10 ? &F[j].a : &F[j - 10].b; pm_magAt(&XL6, SI, &f->r, m); mag_round(m, SI, 64, PfRe[j]); pm_magAt(&XL6, SI, &f->i, m); mag_round(m, SI, 64, PfIm[j]); } mpz_clear(m); } }
  if (*PRES_WHY) { dg->stage = PRES_WHY; mpz_clear(zr); cpm_clear(&D); return 0; }
  for (int j = 0; j < 20 && ok; j++) { unpack_cen(&XL2, c->degUsed, p->up[2 * j], 1, p->rd[j], &u[j].r); unpack_cen(&XL2, c->degUsed, p->up[2 * j + 1], 1, p->rd[j], &u[j].i); if (!cpm_ok(&u[j])) ok = 0; }
  if (!ok) dg->stage = "box"; else { ringvars(&XL2, p, u, et, &D); for (int j = 0; j < 10; j++) if (!rg_ok(&et[j])) ok = 0; if (!cpm_ok(&D)) ok = 0; if (!ok) dg->stage = "ring_box"; }
  if (ok) { int nz[10][10]; PowTab P2; powtab_build(&XL2, c, mx, &P2); ok = drows20(&XL2, c, &P2, &D, et, dD); if (!ok) dg->stage = "dual"; if (ok) parts20(&XL2, c, &P2, &D, et, part, nz); powtab_free(&P2);
    if (ok) { CPM w, t, d0; cpm_init(&w); cpm_init(&t); cpm_init(&d0); pm_constInt(64, p->D0R, &d0.r); pm_constInt(64, p->D0I, &d0.i);
      for (int k = 0; k < 10; k++) { for (int l = 0; l < 10; l++) { cpm_copy(&J[k][l], &part[k][l].a); cpm_copy(&J[10 + k][l], &part[k][l].b); }
        for (int l = 0, z = 10; l < 10; l++) { if (l == p->J) continue; if (!nz[k][l]) { cpm_zero(&J[k][z]); cpm_zero(&J[10 + k][z]); z++; continue; }
          pm_constInt(64, p->wR[l], &w.r); pm_constInt(64, p->wI[l], &w.i); ln_mul(&XL2, &part[k][l].b, &w, &t); ln_mul(&XL2, &D, &t, &J[k][z]); cancC(&XL2, &J[k][z], &J[k][z]); ln_mul(&XL2, &part[k][l].a, &w, &J[10 + k][z]); z++; }
        ln_mul(&XL2, &d0, &dD[k].a, &J[k][19]); ln_mul(&XL2, &d0, &dD[k].b, &J[10 + k][19]); }
      for (int a = 0; a < 20; a++) for (int b = 0; b < 20; b++) if (!cpm_ok(&J[a][b])) ok = 0; if (!ok) dg->stage = "jacobian"; cpm_clear(&w); cpm_clear(&t); cpm_clear(&d0); } }
  int all = ok;
  if (ok) { static int z0[20][20]; for (int a = 0; a < 20; a++) for (int b = 0; b < 20; b++) z0[a][b] = is0(&J[a][b]);
    CPM prod, pr, Mil, one; cpm_init(&prod); cpm_init(&pr); cpm_init(&Mil); cpm_init(&one); pm_packOne(&XL2, 64, &one.r); pm_zero(&one.i); mpz_t ar, ai, t, lim, mil, m2; mpz_inits(ar, ai, t, lim, mil, m2, NULL);
    for (int i = 0; i < 20; i++) { mpz_set_ui(ar, 0); mpz_set_ui(ai, 0);
      for (int j = 0; j < 20; j++) { mpz_addmul(ar, PyR[i][j], PfRe[j]); mpz_addmul(ar, PyI[i][j], PfIm[j]); mpz_addmul(ai, PyI[i][j], PfRe[j]); mpz_addmul(ai, PyR[i][j], PfIm[j]); }
      mpz_set(dg->y0[i], mpz_cmp(ar, ai) >= 0 ? ar : ai); mpz_ui_pow_ui(t, 2, 64); mpz_sub_ui(t, t, 1); mpz_add(dg->y0[i], dg->y0[i], t); mpz_tdiv_q_2exp(dg->y0[i], dg->y0[i], 64); mpz_set_ui(dg->qRd[i], 0); int okM = 1;
      for (int l = 0; l < 20; l++) { cpm_zero(&prod); for (int j = 0; j < 20; j++) { if (z0[j][l]) continue; cpm_mul(&XL2, &PY[i][j], &J[j][l], &pr); cpm_add(&XL2, &prod, &pr, &prod); }
        if (i == l) cpm_sub(&XL2, &one, &prod, &Mil); else cpm_neg(&prod, &Mil);
        pm_magAt(&XL2, S_Q, &Mil.r, mil); pm_magAt(&XL2, S_Q, &Mil.i, m2); mpz_add(mil, mil, m2); dg->mil[i][l] = mpz_get_d(mil) / 65536.0; mpz_addmul(dg->qRd[i], mil, p->rd[l]); okM = okM && cpm_ok(&Mil); }
      mpz_mul_2exp(lim, p->rd[i], S_Q); int g1 = mpz_cmp(dg->qRd[i], lim) < 0; mpz_mul_2exp(t, dg->y0[i], S_Q); mpz_add(t, t, dg->qRd[i]); mpz_mul_2exp(lim, p->ell[i], S_Q); int g2 = mpz_cmp(t, lim) <= 0; int g3 = mpz_cmp(p->ell[i], p->rd[i]) < 0;
      dg->row_ok[i] = okM; if (!(okM && g1 && g2 && g3)) all = 0; }
    cpm_clear(&prod); cpm_clear(&pr); cpm_clear(&Mil); cpm_clear(&one); mpz_clears(ar, ai, t, lim, mil, m2, NULL); }
  mpz_clear(zr); cpm_clear(&D); dg->ok = all; return all; }
static int read_pcert(const char *s, PCert *p, int needrd) {
  NKCert *c = &p->c; mpz_t tmp[30]; for (int i = 0; i < 30; i++) mpz_init(tmp[i]); int g = 1;
  if (jzlist(s, "G", tmp, 30) != 9) g = 0; else for (int i = 0; i < 9; i++) c->G[i] = mpz_get_si(tmp[i]); if (jzlist(s, "E", tmp, 30) != 30) g = 0; else for (int i = 0; i < 30; i++) c->E[i] = mpz_get_si(tmp[i]);
  if (jzlist(s, "kP", tmp, 30) != 6) g = 0; else for (int i = 0; i < 6; i++) c->kP[i] = mpz_get_si(tmp[i]);
  if (jzlist(s, "rhoC", c->rhoC, 3) != 3 || jzlist(s, "ucR", c->ucR, 10) != 10 || jzlist(s, "ucI", c->ucI, 10) != 10 || jzlist(s, "xA", c->xA, 3) != 3 || jzlist(s, "xB", c->xB, 3) != 3 || jzlist(s, "lam", c->lam, 4) != 4 ||
      jzlist(s, "uPolys", p->up, 40) != 40 || jzlist(s, "ys", p->ys, 800) != 800 || jzlist(s, "wR", p->wR, 10) != 10 || jzlist(s, "wI", p->wI, 10) != 10) g = 0;
  if (jzlist(s, "J", tmp, 1) != 1) g = 0; else p->J = (int)mpz_get_si(tmp[0]); if (jzlist(s, "degUsed", tmp, 1) != 1) g = 0; else c->degUsed = (int)mpz_get_si(tmp[0]);
  if (jzlist(s, "D0R", &p->D0R, 1) != 1 || jzlist(s, "D0I", &p->D0I, 1) != 1) g = 0; if (needrd && (jzlist(s, "rd", p->rd, 20) != 20 || jzlist(s, "ell", p->ell, 20) != 20)) g = 0;
  for (int i = 0; i < 30; i++) mpz_clear(tmp[i]); return g; }
static double sprad20(double M[20][20]) { double x[20], y[20], ub = 0; for (int i = 0; i < 20; i++) x[i] = 1;
  for (int it = 0; it < 500; it++) { double mx = 0, lb = 1e300; ub = 0; for (int i = 0; i < 20; i++) { y[i] = 0; for (int j = 0; j < 20; j++) y[i] += (M[i][j] + 1e-300) * x[j]; double q = y[i] / x[i]; if (q > ub) ub = q; if (q < lb) lb = q; if (y[i] > mx) mx = y[i]; }
    if (!isfinite(ub)) return 9e9; if (ub - lb < 1e-6 * ub) break; for (int i = 0; i < 20; i++) x[i] = y[i] / mx + 1e-300; } return ub; }
static int pair_tune(PCert *p, const double r0[20], PDiag *dg, char *why, double *spo, double *rato, double *rmo, int *ito) {
  double r[20], mx = 0; for (int i = 0; i < 20; i++) if (r0[i] > mx) mx = r0[i]; for (int i = 0; i < 20; i++) { r[i] = r0[i] > .01 * mx ? r0[i] : .01 * mx; if (r[i] < 1e-9) r[i] = 1e-9; } PRES_VALID = 0; *spo = *rato = 9e9; mpz_t need[20], t; for (int i = 0; i < 20; i++) mpz_init(need[i]); mpz_init(t); int res = 0; strcpy(why, "not_converged");
  for (int it = 0; it < 8; it++) { *ito = it + 1; for (int i = 0; i < 20; i++) { rnd_mpz(p->rd[i], r[i], 64); if (mpz_cmp_ui(p->rd[i], 2) < 0) mpz_set_ui(p->rd[i], 2); mpz_sub_ui(p->ell[i], p->rd[i], 1); }
    pair_check(p, dg); if (strcmp(dg->stage, "ok")) { snprintf(why, 60, "stage_%s", dg->stage); break; }
    double rat = 0, y[20], A[20][21], rm = 0; for (int i = 0; i < 20; i++) { mpz_set_ui(t, 65535); mpz_add(t, t, dg->qRd[i]); mpz_tdiv_q_2exp(t, t, S_Q); mpz_add(need[i], t, dg->y0[i]); double q = mpz_get_d(need[i]) / mpz_get_d(p->rd[i]); if (q > rat) rat = q; y[i] = ldexp(mpz_get_d(dg->y0[i]), -64); if (r[i] > rm) rm = r[i]; }
    double sp = sprad20(dg->mil); *spo = sp; *rato = rat; *rmo = rm;
    if (rat <= .97) { for (int i = 0; i < 20; i++) { mpz_sub(t, p->rd[i], need[i]); mpz_tdiv_q_ui(t, t, 4); if (mpz_cmp_ui(t, 1) < 0) mpz_set_ui(t, 1); mpz_add(t, t, need[i]); mpz_sub_ui(p->ell[i], p->rd[i], 1); if (mpz_cmp(t, p->ell[i]) < 0) mpz_set(p->ell[i], t); }
      res = compare_again(20, (const mpz_t *)p->rd, (const mpz_t *)p->ell, (const mpz_t *)dg->y0, (const mpz_t *)dg->qRd, dg->row_ok); strcpy(why, res ? "ok" : "final_false"); break; }
    if (sp > .88) { strcpy(why, "spectral_radius"); break; }
    for (int i = 0; i < 20; i++) { for (int j = 0; j < 20; j++) A[i][j] = (i == j ? .92 : 0) - dg->mil[i][j]; A[i][20] = y[i]; }
    for (int c = 0; c < 20; c++) { int q = c; for (int i = c + 1; i < 20; i++) if (fabs(A[i][c]) > fabs(A[q][c])) q = i; if (q != c) for (int j = 0; j < 21; j++) { double z = A[c][j]; A[c][j] = A[q][j]; A[q][j] = z; } for (int i = 0; i < 20; i++) if (i != c) { double f = A[i][c] / A[c][c]; for (int j = c; j < 21; j++) A[i][j] -= f * A[c][j]; } }
    double r2[20], m2 = 0; for (int i = 0; i < 20; i++) { r2[i] = A[i][20] / A[i][i]; if (r2[i] > m2) m2 = r2[i]; } for (int i = 0; i < 20; i++) if (r2[i] < .01 * m2) r2[i] = .01 * m2;
    for (int k = 0; k < 30; k++) { double n[20]; for (int i = 0; i < 20; i++) { n[i] = y[i]; for (int j = 0; j < 20; j++) n[i] += dg->mil[i][j] * r2[j]; n[i] /= .94; } for (int i = 0; i < 20; i++) if (n[i] > r2[i]) r2[i] = n[i]; }
    m2 = 0; for (int i = 0; i < 20; i++) if (r2[i] > m2) m2 = r2[i]; if (!(m2 < .3)) { strcpy(why, "radii_grow"); break; }
    for (int i = 0; i < 20; i++) r[i] = it ? (r2[i] > r[i] ? r2[i] : r[i]) : r2[i]; }
  for (int i = 0; i < 20; i++) mpz_clear(need[i]); mpz_clear(t); return res; }
typedef struct { TM a, b; } RT; typedef struct { RT v, d; } DT;
static void rt_mul(const Lay *L, const TM *D, const RT *x, const RT *y, RT *o) { TM t1, t2, t3, ra, rb; tm_mul(L, &x->a, &y->a, &t1); tm_mul(L, &x->b, &y->b, &t2); tm_mul(L, D, &t2, &t3); tm_add(L, &t1, &t3, &ra); tm_mul(L, &x->a, &y->b, &t1); tm_mul(L, &x->b, &y->a, &t2); tm_add(L, &t1, &t2, &rb); tm_copy(L, &ra, &o->a); tm_copy(L, &rb, &o->b); }
static void rt_mt(const Lay *L, const TM *k, const RT *x, RT *o) { TM t; tm_mul(L, k, &x->a, &t); tm_copy(L, &t, &o->a); tm_mul(L, k, &x->b, &t); tm_copy(L, &t, &o->b); }
static void rt_kc(const Lay *L, cplx c, const RT *x, RT *o) { TM t; tm_kc(L, c, &x->a, &t); tm_copy(L, &t, &o->a); tm_kc(L, c, &x->b, &t); tm_copy(L, &t, &o->b); }
static void rt_add(const Lay *L, const RT *x, const RT *y, RT *o) { TM t; tm_add(L, &x->a, &y->a, &t); tm_copy(L, &t, &o->a); tm_add(L, &x->b, &y->b, &t); tm_copy(L, &t, &o->b); }
static void rt_zero(const Lay *L, RT *o) { tm_zero(L, &o->a); tm_zero(L, &o->b); }
static void rt_copy(const Lay *L, const RT *x, RT *o) { tm_copy(L, &x->a, &o->a); tm_copy(L, &x->b, &o->b); }
static void dt_mul(const Lay *L, const TM *D, const DT *x, const DT *y, DT *o) { RT v, t1, t2; TM q; rt_mul(L, D, &x->v, &y->v, &v); rt_mul(L, D, &x->d, &y->v, &t1); rt_mul(L, D, &x->v, &y->d, &t2); tm_mul(L, &x->v.b, &y->v.b, &q); rt_add(L, &t1, &t2, &t1); tm_add(L, &t1.a, &q, &t2.a); tm_copy(L, &t2.a, &t1.a); rt_copy(L, &v, &o->v); rt_copy(L, &t1, &o->d); }
static double zd(const mpz_t z, int S) { long e; double m = mpz_get_d_2exp(&e, z); return ldexp(m, (int)e - S); }
#define PXN 80
typedef struct { int n[3]; TM t[3][PXN]; } XT;
static int xt_build(const Lay *L, const NKCert *c, Z3 mx, XT *P) { for (int k = 0; k < 3; k++) { P->n[k] = (int)mx.a[k] + 1; if (P->n[k] > PXN) return 0; TM x; tm_const(L, zd(c->xA[k], 64), &x); int e[3] = {0, 0, 0}; e[k] = 1; x.re[L->idx[e[0]][e[1]][e[2]]] = zd(c->xB[k], 64); tm_const(L, 1, &P->t[k][0]); for (int i = 1; i < P->n[k]; i++) tm_mul(L, &P->t[k][i - 1], &x, &P->t[k][i]); } return 1; }
static void xt_mon(const Lay *L, const XT *P, Z3 s, TM *o) { TM t; tm_mul(L, &P->t[0][s.a[0]], &P->t[1][s.a[1]], &t); tm_mul(L, &t, &P->t[2][s.a[2]], o); }
typedef struct { cplx uc[10], cP[6], cR3[6], tc[4][6]; double w[10]; cplx wc[10], D0; double cen[20][2][84]; double y[20][20][2][4], ya[20][20][2]; } PF;
static void pf_load(const PCert *p, PF *f) { const NKCert *c = &p->c; for (int j = 0; j < 10; j++) { f->uc[j] = zd(c->ucR[j], 64) + I * zd(c->ucI[j], 64); f->wc[j] = zd(p->wR[j], 64) + I * zd(p->wI[j], 64); } f->D0 = zd(p->D0R, 64) + I * zd(p->D0I, 64);
  for (int q = 0; q < 6; q++) { f->cP[q] = f->uc[XPAIRS[q][0]] * f->uc[XPAIRS[q][1]]; cplx r = f->uc[XPAIRS[q][2]]; f->cR3[q] = r * r * r; }
  for (int r = 0; r < 4; r++) for (int k = 0; k < ROWTN[r]; k++) { const Term *T = &ROWT[r][k]; cplx v = zd(c->lam[r], 64); if (T->mass) v *= zd(c->rhoC[T->mass - 1], 64); for (int a = 0; a < T->nu; a++) v *= f->uc[T->u[a]]; f->tc[r][k] = T->neg ? -v : v; }
  mpz_t cur, fl; mpz_inits(cur, fl, NULL); for (int j = 0; j < 20; j++) for (int s = 0; s < 2; s++) { mpz_set(cur, p->up[2 * j + s]); for (int k = 0; k < 84; k++) { int dg = XMON[k][0] + XMON[k][1] + XMON[k][2], bw = dg <= 1 ? 96 : 80; if (c->degUsed <= 4 && k >= 35) { f->cen[j][s][k] = 0; continue; } mpz_fdiv_r_2exp(fl, cur, bw); mpz_tdiv_q_2exp(cur, cur, bw); int sg = mpz_tstbit(fl, 0); mpz_tdiv_q_2exp(fl, fl, 1); f->cen[j][s][k] = (sg ? -1 : 1) * zd(fl, 64); } }
  for (int i = 0; i < 20; i++) for (int j = 0; j < 20; j++) for (int s = 0; s < 2; s++) { mpz_set(cur, p->ys[2 * (20 * i + j) + s]); f->ya[i][j][s] = 0; for (int k = 0; k < 4; k++) { mpz_fdiv_r_2exp(fl, cur, 64); mpz_tdiv_q_2exp(cur, cur, 64); int sg = mpz_tstbit(fl, 0); mpz_tdiv_q_2exp(fl, fl, 1); double v = (sg ? -1 : 1) * zd(fl, 32); f->y[i][j][s][k] = v; f->ya[i][j][s] += fabs(v); } }
  mpz_clears(cur, fl, NULL); }
static void pf_vars(const Lay *L, const PCert *p, const PF *f, const double *r, RT et[10], TM *D) {
  static TM u[20]; for (int j = 0; j < 20; j++) { tm_zero(L, &u[j]); for (int k = 0; k < 84; k++) { if (k < L->NM) { u[j].re[k] = f->cen[j][0][k]; u[j].im[k] = f->cen[j][1][k]; } else { u[j].er += fabs(f->cen[j][0][k]); u[j].ei += fabs(f->cen[j][1][k]); } } if (r) { u[j].er += r[j]; u[j].ei += r[j]; } }
  for (int j = 0; j < 10; j++) { tm_copy(L, &u[j], &et[j].a); if (j == p->J) tm_const(L, f->wc[j], &et[j].b); else tm_kc(L, f->wc[j], &u[j < p->J ? 10 + j : 9 + j], &et[j].b); } tm_kc(L, f->D0, &u[19], D); }
static void pf_OQ(const Lay *L, const NKCert *c, const PF *f, const XT *P, const TM *D, const RT et[10], int q, Z3 e[4], RT *O, RT *Q) { TM x; RT t; pairExp(c->E, XPAIRS[q][0], XPAIRS[q][1], XPAIRS[q][2], e);
  rt_mul(L, D, &et[XPAIRS[q][0]], &et[XPAIRS[q][1]], &t); rt_kc(L, f->cP[q], &t, &t); xt_mon(L, P, e[1], &x); rt_mt(L, &x, &t, &t); xt_mon(L, P, e[0], &x); tm_add(L, &x, &t.a, &O->a); tm_copy(L, &t.b, &O->b);
  rt_mul(L, D, &et[XPAIRS[q][2]], &et[XPAIRS[q][2]], &t); rt_kc(L, f->cR3[q], &t, &t); xt_mon(L, P, e[2], &x); rt_mt(L, &x, &t, Q); }
static int pf_residual(const PCert *p, const PF *f, double y0[20]) { const Lay *L = &LAY[6]; const NKCert *c = &p->c; static XT P; if (!xt_build(L, c, expMax(c->G, c->E), &P)) return 0; static RT et[10], F[10]; TM D, x; RT t, u, O, Q; Z3 e[4]; pf_vars(L, p, f, NULL, et, &D);
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr; rt_zero(L, &F[row]); for (int k = 0; k < ROWTN[rr]; k++) { const Term *T = &ROWT[rr][k]; rt_copy(L, &et[T->u[0]], &t); if (T->nu > 1) { rt_mul(L, &D, &t, &et[T->u[1]], &u); rt_copy(L, &u, &t); } rt_kc(L, f->tc[rr][k], &t, &t); xt_mon(L, &P, termShift(c->G, c->E, rr, k), &x); rt_mt(L, &x, &t, &t); rt_add(L, &F[row], &t, &F[row]); } }
  for (int q = 0; q < 6; q++) { pf_OQ(L, c, f, &P, &D, et, q, e, &O, &Q); rt_mul(L, &D, &Q, &et[XPAIRS[q][2]], &t); rt_mul(L, &D, &O, &O, &u); rt_mul(L, &D, &t, &u, &F[1 + q]); xt_mon(L, &P, e[3], &x); tm_sub(L, &F[1 + q].a, &x, &t.a); tm_copy(L, &t.a, &F[1 + q].a); }
  for (int i = 0; i < 20; i++) { double ar = 0, ai = 0; for (int j = 0; j < 20; j++) { const TM *g = j < 10 ? &F[j].a : &F[j - 10].b; double fr = tm_mr(L, g), fi = tm_mi(L, g); ar += f->ya[i][j][0] * fr + f->ya[i][j][1] * fi; ai += f->ya[i][j][1] * fr + f->ya[i][j][0] * fi; } y0[i] = ar > ai ? ar : ai; } return 1; }
static int pf_matrix(const PCert *p, const PF *f, const double r[20], double M[20][20]) { const Lay *L = &LAY[3]; const NKCert *c = &p->c; static XT P; if (!xt_build(L, c, expMax(c->G, c->E), &P)) return 0; static RT et[10], part[10][10]; static TM B[20][20]; static int nz[20][20]; TM D, x, t1, t2; RT t, u, O, Q, OO, QR; Z3 e[4]; pf_vars(L, p, f, r, et, &D); int pz[10][10]; memset(pz, 0, sizeof pz); memset(nz, 0, sizeof nz);
  for (int a = 0; a < 10; a++) for (int l = 0; l < 10; l++) rt_zero(L, &part[a][l]);
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr; for (int k = 0; k < ROWTN[rr]; k++) { const Term *T = &ROWT[rr][k]; xt_mon(L, &P, termShift(c->G, c->E, rr, k), &x);
      for (int a = 0; a < T->nu; a++) { int l = T->u[a]; if (T->nu > 1) rt_copy(L, &et[T->u[1 - a]], &t); else { tm_const(L, 1, &t.a); tm_zero(L, &t.b); } rt_kc(L, f->tc[rr][k], &t, &t); rt_mt(L, &x, &t, &t); rt_add(L, &part[row][l], &t, &part[row][l]); pz[row][l] = 1; } } }
  static DT dt[10]; DT dO, dQ, a1, a2, a3; for (int j = 0; j < 10; j++) { rt_copy(L, &et[j], &dt[j].v); rt_zero(L, &dt[j].d); } static RT dD[10];
  for (int rr = 0; rr < 4; rr++) { int row = rr == 0 ? 0 : 6 + rr; rt_zero(L, &dD[row]); for (int k = 0; k < ROWTN[rr]; k++) { const Term *T = &ROWT[rr][k]; if (T->nu < 2) continue; dt_mul(L, &D, &dt[T->u[0]], &dt[T->u[1]], &a1); rt_kc(L, f->tc[rr][k], &a1.d, &t); xt_mon(L, &P, termShift(c->G, c->E, rr, k), &x); rt_mt(L, &x, &t, &t); rt_add(L, &dD[row], &t, &dD[row]); } }
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1], R = XPAIRS[q][2]; pf_OQ(L, c, f, &P, &D, et, q, e, &O, &Q); rt_mul(L, &D, &O, &O, &OO); rt_mul(L, &D, &Q, &OO, &t); rt_kc(L, 3, &t, &part[1 + q][R]); pz[1 + q][R] = 1; rt_mul(L, &D, &Q, &et[R], &QR); rt_mul(L, &D, &QR, &O, &u); xt_mon(L, &P, e[1], &x);
    for (int s = 0; s < 2; s++) { int l = s ? j : i, o = s ? i : j; rt_kc(L, 2 * f->cP[q], &et[o], &t); rt_mt(L, &x, &t, &t); rt_mul(L, &D, &u, &t, &part[1 + q][l]); pz[1 + q][l] = 1; }
    dt_mul(L, &D, &dt[i], &dt[j], &a1); rt_kc(L, f->cP[q], &a1.d, &t); rt_mt(L, &x, &t, &dO.d); rt_copy(L, &O, &dO.v); dt_mul(L, &D, &dt[R], &dt[R], &a1); rt_kc(L, f->cR3[q], &a1.d, &t); xt_mon(L, &P, e[2], &x); rt_mt(L, &x, &t, &dQ.d); rt_copy(L, &Q, &dQ.v);
    dt_mul(L, &D, &dQ, &dt[R], &a1); dt_mul(L, &D, &dO, &dO, &a2); dt_mul(L, &D, &a1, &a2, &a3); rt_copy(L, &a3.d, &dD[1 + q]); }
  for (int k = 0; k < 10; k++) { for (int l = 0; l < 10; l++) { if (!pz[k][l]) continue; tm_copy(L, &part[k][l].a, &B[k][l]); tm_copy(L, &part[k][l].b, &B[10 + k][l]); nz[k][l] = nz[10 + k][l] = 1; }
    for (int l = 0, z = 10; l < 10; l++) { if (l == p->J) continue; if (pz[k][l]) { tm_kc(L, f->wc[l], &part[k][l].b, &t1); tm_mul(L, &D, &t1, &t2); tm_copy(L, &t2, &B[k][z]); tm_kc(L, f->wc[l], &part[k][l].a, &B[10 + k][z]); nz[k][z] = nz[10 + k][z] = 1; } z++; }
    tm_kc(L, f->D0, &dD[k].a, &B[k][19]); tm_kc(L, f->D0, &dD[k].b, &B[10 + k][19]); nz[k][19] = nz[10 + k][19] = 1; }
  static double br[20][20][4], bi[20][20][4]; for (int j = 0; j < 20; j++) for (int l = 0; l < 20; l++) { for (int d = 0; d < 4; d++) br[j][l][d] = bi[j][l][d] = 0; if (nz[j][l]) for (int i = 0; i < L->NM; i++) { br[j][l][L->dg[i]] += fabs(B[j][l].re[i]); bi[j][l][L->dg[i]] += fabs(B[j][l].im[i]); } }
  for (int a = 0; a < 20; a++) for (int l = 0; l < 20; l++) { double cr[84], ci[84], er = 0, ei = 0; for (int i = 0; i < L->NM; i++) cr[i] = ci[i] = 0;
    for (int j = 0; j < 20; j++) { if (!nz[j][l]) continue; const TM *b = &B[j][l]; const double *yr = f->y[a][j][0], *yi = f->y[a][j][1];
      for (int q = 0; q < L->npy; q++) { int i = L->qi[q], jj = L->qj[q], k = L->qk[q]; cr[k] += yr[i] * b->re[jj] - yi[i] * b->im[jj]; ci[k] += yr[i] * b->im[jj] + yi[i] * b->re[jj]; }
      double y1r = fabs(yr[1]) + fabs(yr[2]) + fabs(yr[3]), y1i = fabs(yi[1]) + fabs(yi[2]) + fabs(yi[3]), nr = y1r + fabs(yr[0]), ni = y1i + fabs(yi[0]);
      er += y1r * br[j][l][3] + y1i * bi[j][l][3] + nr * b->er + ni * b->ei; ei += y1r * bi[j][l][3] + y1i * br[j][l][3] + nr * b->ei + ni * b->er; }
    double s = er + ei; for (int i = 0; i < L->NM; i++) { double v = -cr[i]; if (a == l && i == 0) v += 1; s += fabs(v) + fabs(ci[i]); } M[a][l] = s + 3e-5; if (!isfinite(s)) return 0; }
  return 1; }
static int pf_tune(const PCert *p, const PF *f, double r[20], double *spo, double *rato, char *why) {
  double y[20], M[20][20], mx = 0; strcpy(why, "f_residual"); if (!pf_residual(p, f, y)) return 0; for (int i = 0; i < 20; i++) { y[i] = y[i] * 1.0001 + 1e-19; r[i] = 1.5 * y[i]; if (!isfinite(y[i])) return 0; if (r[i] > mx) mx = r[i]; } for (int i = 0; i < 20; i++) if (r[i] < .01 * mx) r[i] = .01 * mx; strcpy(why, "f_not_converged");
  for (int it = 0; it < 12; it++) { if (!pf_matrix(p, f, r, M)) { strcpy(why, "f_matrix"); return 0; } double sp = sprad20(M), rat = 0; for (int i = 0; i < 20; i++) { double n = y[i]; for (int l = 0; l < 20; l++) n += M[i][l] * r[l]; if (n / r[i] > rat) rat = n / r[i]; } *spo = sp; *rato = rat; if (rat <= .95) { strcpy(why, "f_ok"); return 1; } if (sp > .9) { strcpy(why, "f_spectral_radius"); return 0; }
    double A[20][21], r2[20], m2 = 0; for (int i = 0; i < 20; i++) { for (int j = 0; j < 20; j++) A[i][j] = (i == j ? .92 : 0) - M[i][j]; A[i][20] = y[i]; }
    for (int c = 0; c < 20; c++) { int q = c; for (int i = c + 1; i < 20; i++) if (fabs(A[i][c]) > fabs(A[q][c])) q = i; if (q != c) for (int j = 0; j < 21; j++) { double z = A[c][j]; A[c][j] = A[q][j]; A[q][j] = z; } for (int i = 0; i < 20; i++) if (i != c) { double g = A[i][c] / A[c][c]; for (int j = c; j < 21; j++) A[i][j] -= g * A[c][j]; } }
    for (int i = 0; i < 20; i++) { r2[i] = A[i][20] / A[i][i]; if (r2[i] > m2) m2 = r2[i]; } for (int i = 0; i < 20; i++) if (r2[i] < .01 * m2) r2[i] = .01 * m2;
    for (int k = 0; k < 40; k++) { double n[20]; for (int i = 0; i < 20; i++) { n[i] = y[i]; for (int j = 0; j < 20; j++) n[i] += M[i][j] * r2[j]; n[i] /= .93; } for (int i = 0; i < 20; i++) if (n[i] > r2[i]) r2[i] = n[i]; }
    m2 = 0; for (int i = 0; i < 20; i++) if (r2[i] > m2) m2 = r2[i]; if (!(m2 < .3)) { strcpy(why, "f_radii_grow"); return 0; } for (int i = 0; i < 20; i++) r[i] = it ? (r2[i] > r[i] ? r2[i] : r[i]) : r2[i]; }
  return 0; }
static void print_single(const NKCert *c) {
  FILE *f = stdout; fprintf(f, "{\"G\": "); wr_list_l(f, c->G, 9); fprintf(f, ", \"E\": "); wr_list_l(f, c->E, 30);
  fprintf(f, ", \"rhoC\": "); wr_list_z(f, (mpz_t *)c->rhoC, 3); fprintf(f, ", \"ucR\": "); wr_list_z(f, (mpz_t *)c->ucR, 10); fprintf(f, ", \"ucI\": "); wr_list_z(f, (mpz_t *)c->ucI, 10);
  fprintf(f, ", \"xA\": "); wr_list_z(f, (mpz_t *)c->xA, 3); fprintf(f, ", \"xB\": "); wr_list_z(f, (mpz_t *)c->xB, 3); fprintf(f, ", \"lam\": "); wr_list_z(f, (mpz_t *)c->lam, 4);
  fprintf(f, ", \"rd\": "); wr_list_z(f, (mpz_t *)c->rd, 10); fprintf(f, ", \"ell\": "); wr_list_z(f, (mpz_t *)c->ell, 10); fprintf(f, ", \"degUsed\": %d", c->degUsed);
  fprintf(f, ", \"uPolys\": "); wr_list_z(f, (mpz_t *)c->uPolys, 20); fprintf(f, ", \"ys\": "); wr_list_z(f, (mpz_t *)c->ys, 200); fprintf(f, ", \"kP\": "); wr_list_l(f, c->kP, 6); fprintf(f, "}\n"); }
static int task_single(char *s, int centre) {      /* centre = 1: the 20 numbers are the exact centre itself, not a start for Newton's method */
  char xs[6][64]; int off = 0, mask = 0; double v[20]; if (sscanf(s, "%63s %63s %63s %63s %63s %63s %d%n", xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], &mask, &off) != 7) return 0;
  s += off; for (int j = 0; j < 20; j++) { char *e; v[j] = strtod(s, &e); if (e == s) return 0; s = e; }
  Box b; mpz_t z; mpz_init(z); for (int k = 0; k < 6; k++) { if (mpz_set_str(z, xs[k], 10)) return 0; b.x[k / 2][k % 2] = ldexp(mpz_get_d(z), -64); } mpz_clear(z);
  double C[3]; ctr3(&b, C); cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; if (!centre) y[3] /= C[2];
  if (!centre && !newt(y, C[0], C[1] * C[1], C[2], 12)) return 0;
  for (int j = 0; j < NU; j++) TNUL[j] = mask >> j & 1;
  static CheckOut o; if (!check_box(y, &b, &o)) return 0;
  NKCert c; cert_init(&c); ExactDiag dg; diag_init(&dg); int ok = build_cert(&o, &c) && tune_exact(&c, o.r, &dg); if (ok) print_single(&c); diag_clear(&dg); cert_clear(&c); return ok; }
static int task_pair(char *s, int exact) {
  static PCert p; static PDiag dg; static PF pf; static int ready = 0;
  if (!ready) { ready = 1; cert_init(&p.c); for (int i = 0; i < 40; i++) mpz_init(p.up[i]); for (int i = 0; i < 800; i++) mpz_init(p.ys[i]); for (int i = 0; i < 20; i++) mpz_inits(p.rd[i], p.ell[i], dg.y0[i], dg.qRd[i], NULL); for (int i = 0; i < 10; i++) mpz_inits(p.wR[i], p.wI[i], NULL); mpz_inits(p.D0R, p.D0I, NULL); }
  if (!read_pcert(s, &p, 0)) return 0;
  double r0[20], sp = 9, rat = 9, rm = 9; char why[80]; int it = 0; pf_load(&p, &pf); int ok = pf_tune(&p, &pf, r0, &sp, &rat, why); if (exact && ok) ok = pair_tune(&p, r0, &dg, why, &sp, &rat, &rm, &it);
  if (!exact) { printf("%d %.4f\n", ok, sp); return 1; }
  if (!ok) return 0;
  printf("{\"rd\": "); wr_list_z(stdout, p.rd, 20); printf(", \"ell\": "); wr_list_z(stdout, p.ell, 20); printf("}\n"); return 1; }
int main(void) {
  { const char *q = getenv("SAFE"); SAFE = !q || atoi(q); q = getenv("PREDICT"); PREDICT = q && atoi(q); } init_all(); exact_init(); char *s = NULL; size_t cap = 0;
  while (getline(&s, &cap, stdin) > 0) { int ok = 0;
    if (!strncmp(s, "chart ", 6)) { int G[3][3], off = 0; char r[3][64]; if (sscanf(s + 6, "%d %d %d %d %d %d %d %d %d %63s %63s %63s%n", &G[0][0], &G[0][1], &G[0][2], &G[1][0], &G[1][1], &G[1][2], &G[2][0], &G[2][1], &G[2][2], r[0], r[1], r[2], &off) != 12) return 2;
      memcpy(GG, G, sizeof GG); mpz_t z; mpz_init(z); for (int k = 0; k < 3; k++) { mpz_set_str(z, r[k], 10); TRHO[k] = ldexp(mpz_get_d(z), -64); } mpz_clear(z); continue; }
    if (!strncmp(s, "single ", 7)) ok = task_single(s + 7, 0); else if (!strncmp(s, "centre ", 7)) ok = task_single(s + 7, 1); else if (!strncmp(s, "pair ", 5)) ok = task_pair(s + 5, 0); else if (!strncmp(s, "radii ", 6)) ok = task_pair(s + 6, 1);
    if (!ok) printf("none\n"); fflush(stdout); }
  free(s); return 0; }
