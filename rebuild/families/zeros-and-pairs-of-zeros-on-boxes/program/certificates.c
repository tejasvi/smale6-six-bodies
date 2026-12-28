/* certificates.c: the same certificates of single zeros by the longer program of the searches, complete with all its other modes; only the command loop at the end is used here (lines 'chart', 'single', 'centre').
   Letters y, w and v in data/trees.tsv.  y: compiled plainly, -ffp-contract=off, with the true powers of the end x_3 = 0 given in END_POWERS.  w, v: the assembler text certificates_fused.s.zst, which GCC 15.2
   wrote from this file with -O2 -march=x86-64-v3; there the compiler has fused products and sums.  RULE=w: when a number does not fit into its field, once more with smaller powers; RULE=a: when a certificate
   is refused, once more with all powers 0 on the axes that do not begin at 0. */
#define main nks_v2_main
#define NKS_NO_MAIN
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
#define NY1 10
typedef struct {
  int D, NM;
  int e[NMX][3], dg[NMX];
  int idx[MAXD + 1][MAXD + 1][MAXD + 1];
  int np; int *pi, *pj, *pk;
  int npy, npy2; int *qi, *qj, *qk;
  double (*P)[NG];
} Lay;
static Lay LAY[MAXD + 1];
static double GX[NG][3];
static double PY1[NY1][NG];
static double PY2[NY1][NG];
static int NYU = 4;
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
  L->np = cnt; L->npy2 = cy;
  L->P = malloc(sizeof(double[NMX][NG]));
  lsq_projector(n, L->e, L->P);
}
static void init_all(void) {
  double ch[7]; for (int k = 0; k < 7; k++) ch[k] = cos((2 * k + 1) * M_PI / 14.0);
  int g = 0; for (int a = 0; a < 7; a++) for (int b = 0; b < 7; b++) for (int c = 0; c < 7; c++) { GX[g][0] = ch[a]; GX[g][1] = ch[b]; GX[g][2] = ch[c]; g++; }
  for (int d = 1; d <= MAXD; d++) lay_init(&LAY[d], d);
  static double Pt[NMX][NG]; int ex[NY1][3] = {{0,0,0},{0,0,1},{0,1,0},{1,0,0},{0,0,2},{0,1,1},{0,2,0},{1,0,1},{1,1,0},{2,0,0}};
  lsq_projector(4, ex, Pt); memset(PY1, 0, sizeof PY1); memcpy(PY1, Pt, sizeof(double[4][NG]));
  lsq_projector(10, ex, Pt); memcpy(PY2, Pt, sizeof PY2);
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
typedef struct { double w[2], s[2], n[2]; double x[3][2]; int tx; } Box;
static int GG[3][3] = {{0,-6,0},{0,-6,-6},{-6,-6,-6}}; static int GDEF = 1;
static void set_chart(const int G[3][3]) { int d = 1; for (int k = 0; k < 3; k++) for (int l = 0; l < 3; l++) { GG[k][l] = G[k][l]; if (G[k][l] != (int[3][3]){{0,-6,0},{0,-6,-6},{-6,-6,-6}}[k][l]) d = 0; } GDEF = d; }
static void pseudo_phys(double ws, double ss, double ns, double *s, double *nu, double *w) {
  if (GDEF) { *s = ss; *nu = ns; *w = ws; return; }
  double ly[3] = {log(ws), 2 * log(ss), 2 * log(ns)}, lm[3];
  for (int k = 0; k < 3; k++) lm[k] = (GG[k][0] * ly[0] + GG[k][1] * ly[1] + GG[k][2] * ly[2]) / 6.0;
  *s = exp(-.5 * lm[0]); *nu = exp(.5 * (lm[0] - lm[1])); *w = exp(lm[1] - lm[2]); }
static int TREE = 0; static double TWC, TSC, TAC, TRHO[3];
static int TNUL_SET = 0, TNUL[NU], TNUL_KEEP = 0;
static void phys_from_x(const double x[3], double *s, double *nu, double *w) {
  if (x[0] == 0 || x[1] == 0 || x[2] == 0) {
    double r0 = TRHO[0], a = TRHO[0] / TRHO[1], ww = TRHO[1] / TRHO[2];
    for (int l = 0; l < 3; l++) { int d1 = GG[0][l] - GG[1][l], d2 = GG[1][l] - GG[2][l];
      if (GG[0][l]) r0 *= pow(x[l], (double)GG[0][l]); if (d1) a *= pow(x[l], (double)d1); if (d2) ww *= pow(x[l], (double)d2); }
    *s = 1 / sqrt(r0); *nu = sqrt(a); *w = ww; return; }
  double r[3]; for (int k = 0; k < 3; k++) { r[k] = TRHO[k]; for (int l = 0; l < 3; l++) if (GG[k][l]) r[k] *= pow(x[l], (double)GG[k][l]); }
  *s = 1 / sqrt(r[0]); *nu = sqrt(r[0] / r[1]); *w = r[1] / r[2]; }
static void box_from_x(Box *B) {
  double ra = sqrt(TAC); B->w[0] = TWC * pow(B->x[0][0], 6); B->w[1] = TWC * pow(B->x[0][1], 6); B->s[0] = TSC * pow(B->x[1][0], 3); B->s[1] = TSC * pow(B->x[1][1], 3);
  B->n[0] = ra * pow(B->x[2][0], 3); B->n[1] = ra * pow(B->x[2][1], 3); }
static double snap_dn32(double v) { return ldexp(floor(ldexp(v, 32)), -32); }
static double snap_up32(double v) { return ldexp(ceil(ldexp(v, 32)), -32); }
static void tree_root(Box *B) {
  TWC = sqrt(B->w[0] * B->w[1]); TSC = sqrt(B->s[0] * B->s[1]); TAC = B->n[0] * B->n[1];
  { double a = pow(B->w[0], 1 / 6.), b = pow(B->w[1], 1 / 6.); if (a < b / 8) TWC = pow(.5 * (a + b), 6); }
  { double a = cbrt(B->s[0]), b = cbrt(B->s[1]); if (a < b / 8) TSC = pow(.5 * (a + b), 3); }
  { double a = cbrt(B->n[0]), b = cbrt(B->n[1]); if (a < b / 8) TAC = pow(.5 * (a + b), 6); }
  if (GDEF) { TRHO[0] = 1 / (TSC * TSC); TRHO[1] = TRHO[0] / TAC; TRHO[2] = TRHO[1] / TWC; }
  else { double ly[3] = {log(TWC), 2 * log(TSC), log(TAC)}; for (int k = 0; k < 3; k++) TRHO[k] = exp((GG[k][0] * ly[0] + GG[k][1] * ly[1] + GG[k][2] * ly[2]) / 6.0); }
  for (int k = 0; k < 3; k++) TRHO[k] = ldexp(nearbyint(ldexp(TRHO[k], 64)), -64);
  double r[3][2] = {{pow(B->w[0] / TWC, 1 / 6.), pow(B->w[1] / TWC, 1 / 6.)}, {pow(B->s[0] / TSC, 1 / 3.), pow(B->s[1] / TSC, 1 / 3.)},
                    {pow(B->n[0] * B->n[0] / TAC, 1 / 6.), pow(B->n[1] * B->n[1] / TAC, 1 / 6.)}};
  for (int k = 0; k < 3; k++) { B->x[k][0] = snap_dn32(r[k][0] * (1 - 1e-12)); B->x[k][1] = snap_up32(r[k][1] * (1 + 1e-12)); }
  B->tx = 1; box_from_x(B); }
static void ab(double l, double h, double e, double *a, double *b) { *a = .5 * (pow(l, 1 / e) + pow(h, 1 / e)); *b = .5 * (pow(h, 1 / e) - pow(l, 1 / e)); }
static void geo(const Box *B, const double X[3], double *s, double *nu, double *w) {
  if (B->tx) { double x[3]; for (int k = 0; k < 3; k++) x[k] = .5 * (B->x[k][0] + B->x[k][1]) + .5 * (B->x[k][1] - B->x[k][0]) * X[k]; phys_from_x(x, s, nu, w); return; }
  double a, b, c, d, e, f; ab(B->w[0], B->w[1], 6, &a, &b); ab(B->s[0], B->s[1], 3, &c, &d); ab(B->n[0], B->n[1], 3, &e, &f);
  double ss = pow(c + d * X[1], 3), ns = pow(e + f * X[2], 3), ws = pow(a + b * X[0], 6); pseudo_phys(ws, ss, ns, s, nu, w); }
typedef struct { double wc, sc, ac, al[3], be[3]; int tree; double lo[3], hi[3]; } XG;
static void xg_init(const Box *B, XG *X) {
  if (B->tx) { X->tree = 1; X->wc = TWC; X->sc = TSC; X->ac = TAC;
    for (int k = 0; k < 3; k++) { X->lo[k] = B->x[k][0]; X->hi[k] = B->x[k][1]; X->al[k] = .5 * (X->lo[k] + X->hi[k]); X->be[k] = .5 * (X->hi[k] - X->lo[k]); } return; }
  X->tree = 0;
  X->wc = sqrt(B->w[0] * B->w[1]); X->sc = sqrt(B->s[0] * B->s[1]); X->ac = B->n[0] * B->n[1];
  { double a = pow(B->w[0], 1 / 6.), b = pow(B->w[1], 1 / 6.); if (a < b / 8) X->wc = pow(.5 * (a + b), 6); }
  { double a = cbrt(B->s[0]), b = cbrt(B->s[1]); if (a < b / 8) X->sc = pow(.5 * (a + b), 3); }
  { double a = cbrt(B->n[0]), b = cbrt(B->n[1]); if (a < b / 8) X->ac = pow(.5 * (a + b), 6); }
  double r[3][2] = {{pow(B->w[0] / X->wc, 1 / 6.), pow(B->w[1] / X->wc, 1 / 6.)}, {pow(B->s[0] / X->sc, 1 / 3.), pow(B->s[1] / X->sc, 1 / 3.)},
                    {pow(B->n[0] * B->n[0] / X->ac, 1 / 6.), pow(B->n[1] * B->n[1] / X->ac, 1 / 6.)}};
  for (int k = 0; k < 3; k++) { X->al[k] = .5 * (r[k][0] + r[k][1]); X->be[k] = .5 * (r[k][1] - r[k][0]); } }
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
static int CAREFUL;
static int go_to_careful(const cplx y0[NU], const double A[3], const double B[3], cplx out[NU]);
static int go_to(const cplx y0[NU], const double A[3], const double B[3], cplx out[NU]) {
  if (CAREFUL) return go_to_careful(y0, A, B, out);
  double t = 0, h = .1, to = 0; cplx y[NU], yo[NU], pr[NU], yn[NU]; int have = 0, n = 0;
  memcpy(y, y0, sizeof y);
  while (t < 1 - 1e-13) {
    if (h > 1 - t) h = 1 - t;
    double tt = t + h, s = A[0] + tt * (B[0] - A[0]), nu = A[1] + tt * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], tt);
    for (int i = 0; i < NU; i++) pr[i] = have ? y[i] + (y[i] - yo[i]) * h / (t - to) : y[i];
    memcpy(yn, pr, sizeof yn); int ok;
    if (SAFE) { cplx op[6], Rp[6]; double wt = A[2] * pow(B[2] / A[2], t); pair_o(y, wt, op); for (int q = 0; q < 6; q++) Rp[q] = cabs(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q];
      ok = newt_safe(op, Rp, yn, s, nu * nu, w, 14) && logratioR(yn, Rp) < .5; }
    else ok = newt(yn, s, nu * nu, w, 12);
    n++;
    if (ok && relchg(yn, pr, y) < .05) { memcpy(yo, y, sizeof yo); to = t; memcpy(y, yn, sizeof y); t = t + h; h *= 1.6; have = 1; }
    else { h /= 2; if (h < 1e-7 || n > 4000) return 0; } }
  memcpy(out, y, sizeof y); return 1; }
static int CAREFUL = 0;
static int go_to_careful1(const cplx y0[NU], const double A[3], const double B[3], cplx out[NU], double hmax, double cmax) {
  double t = 0, h = hmax, to = 0; cplx y[NU], yo[NU], pr[NU], yn[NU]; int have = 0, n = 0;
  memcpy(y, y0, sizeof y);
  while (t < 1 - 1e-13) {
    if (h > 1 - t) h = 1 - t; if (h > hmax) h = hmax;
    double tt = t + h, s = A[0] + tt * (B[0] - A[0]), nu = A[1] + tt * (B[1] - A[1]), w = A[2] * pow(B[2] / A[2], tt);
    for (int i = 0; i < NU; i++) pr[i] = have ? y[i] + (y[i] - yo[i]) * h / (t - to) : y[i];
    memcpy(yn, pr, sizeof yn); cplx op[6], Rp[6]; double wt = A[2] * pow(B[2] / A[2], t); pair_o(y, wt, op);
    for (int q = 0; q < 6; q++) Rp[q] = cabs(y[4 + q]) < 1e-300 ? 1e-300 : y[4 + q];
    int ok = newt_safe(op, Rp, yn, s, nu * nu, w, 14) && logratioR(yn, Rp) < .2; n++;
    if (ok && relchg(yn, pr, y) < cmax) { memcpy(yo, y, sizeof yo); to = t; memcpy(y, yn, sizeof y); t = tt; h *= 1.6; have = 1; }
    else { h /= 2; if (h < 1e-9 || n > 20000) return 0; } }
  cplx yp[NU]; memcpy(yp, y, sizeof yp);
  if (newt(yp, B[0], B[1] * B[1], B[2], 12) && relchg(yp, y, y) < 1e-6) memcpy(y, yp, sizeof y);
  memcpy(out, y, sizeof y); return 1; }
static int go_to_careful(const cplx y0[NU], const double A[3], const double B[3], cplx out[NU]) {
  return go_to_careful1(y0, A, B, out, .01, 2e-3) || go_to_careful1(y0, A, B, out, .002, 2e-4); }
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
static double axis_ratio(const Box *B, int k) {
  if (B->tx) return B->x[k][1] > 0 ? B->x[k][0] / B->x[k][1] : 1;
  if (k == 0) return B->w[1] > 0 ? pow(B->w[0] / B->w[1], 1 / 6.) : 1;
  return k == 1 ? (B->s[1] > 0 ? cbrt(B->s[0] / B->s[1]) : 1) : (B->n[1] > 0 ? cbrt(B->n[0] / B->n[1]) : 1); }
static int box_long(const Box *B) { for (int k = 0; k < 3; k++) if (axis_ratio(B, k) < .125) return 1; return 0; }
static int long_axis(const Box *B) { int a = 0; double m = 9; for (int k = 0; k < 3; k++) { double r = axis_ratio(B, k); if (r < m) { m = r; a = k; } } return a; }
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
static int to_nodes(const cplx yc[NU], const Box *B, cplx Us[NG][NU]) {
  double C[3]; ctr3(B, C); int lng = box_long(B);
  for (int g = 0; g < NG; g++) { double P[3]; geo(B, GX[g], &P[0], &P[1], &P[2]);
    int Ks[3] = {6, 24, 96}, Kg[3] = {16, 64, 256}, ok = 0;
    if (B->tx && B->x[2][0] == 0 && getenv("END_POWERS")) {
      double t0[3] = {GX[g][0], GX[g][1], 0}, Pm[3], rr = 1 + GX[g][2]; cplx ym[NU], yp[NU]; geo(B, t0, &Pm[0], &Pm[1], &Pm[2]);
      if (path1(yc, C, Pm, 6, ym) || path1(yc, C, Pm, 24, ym)) { const char *q = getenv("END_POWERS"); for (int j = 0; j < NU; j++) { char *e; long v = strtol(q, &e, 10); ym[j] *= pow(rr, (double)v); q = *e == ',' ? e + 1 : e; }
        memcpy(yp, ym, sizeof yp); if (newt(ym, P[0], P[1] * P[1], P[2], 12)) { double mv = 0; for (int j = 0; j < NU; j++) { double v = cabs(ym[j] - yp[j]) / (cabs(yp[j]) + 1e-300); if (v > mv) mv = v; } if (mv < .05) { memcpy(Us[g], ym, sizeof ym); ok = 1; } } } }
    if (lng) for (int r = 0; r < 3 && !ok; r++) ok = path1g(yc, C, P, Kg[r], Us[g]);
    for (int r = 0; r < 3 && !ok; r++) ok = path1(yc, C, P, Ks[r], Us[g]);
    if (!ok) return 0; }
  return 1; }
static int expo(const cplx yc[NU], const XG *X, int E[NU][3], cplx dlog[3][NU]) {
  double h = 1e-5, s, nu, w; pseudo_phys(X->wc, X->sc, sqrt(X->ac), &s, &nu, &w);
  if (X->tree) phys_from_x(X->al, &s, &nu, &w);
  double a = nu * nu; cplx F0[NU], J[NU][NU];
  FJ(yc, s, a, w, F0, J);
  for (int k = 0; k < 3; k++) {
    cplx f[2][NU];
    for (int sg = 0; sg < 2; sg++) { double x[3] = {1, 1, 1}; x[k] += sg == 0 ? h : -h;
      if (X->tree) { double xt[3], ps, pn, pw; for (int l = 0; l < 3; l++) xt[l] = X->al[l] * x[l]; phys_from_x(xt, &ps, &pn, &pw); FJ(yc, ps, pn * pn, pw, f[sg], NULL); }
      else if (GDEF) FJ(yc, s * pow(x[1], 3), a * pow(x[2], 6), w * pow(x[0], 6), f[sg], NULL);
      else { double ps, pn, pw; pseudo_phys(X->wc * pow(x[0], 6), X->sc * pow(x[1], 3), sqrt(X->ac) * pow(x[2], 3), &ps, &pn, &pw); FJ(yc, ps, pn * pn, pw, f[sg], NULL); } }
    cplx A[NU][NU], b[NU]; memcpy(A, J, sizeof A);
    for (int i = 0; i < NU; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!csolve(NU, A, b, 1)) return 0;
    for (int i = 0; i < NU; i++) {
      int nul = (X->tree && TNUL_SET) ? TNUL[i] : cabs(yc[i]) < 1e-12; double v = nul ? 0 : creal(b[i] / yc[i]); if (dlog) dlog[k][i] = nul ? 0 : b[i] / yc[i];
      double r = nearbyint(v); if (r > 60) r = 60; if (r < -60) r = -60; E[i][k] = nul ? 0 : (int)r; } }
  return 1; }
static int ENDEXP = 1;
static long ENDEXP_N = 0, ENDEXP_SET = 0, ENDEXP_CHG = 0;
static int path1g(const cplx y0[NU], const double A[3], const double B[3], int K, cplx out[NU]);
static void end_exponents(const cplx yc[NU], const XG *X, int E[NU][3]) {
  for (int k = 0; k < 3; k++) { if (X->lo[k] != 0) continue;
    ENDEXP_N++; double xb[3] = {X->al[0], X->al[1], X->al[2]}, A[3], P[3]; phys_from_x(xb, &A[0], &A[1], &A[2]);
    int Ek[2][NU], okk = 1; cplx y[NU]; memcpy(y, yc, sizeof y);
    for (int q = 0; q < 2 && okk; q++) { double xf[3] = {xb[0], xb[1], xb[2]}; xf[k] = xb[k] * ldexp(1.0, q == 0 ? -20 : -28);
      phys_from_x(xf, &P[0], &P[1], &P[2]); cplx yf[NU];
      if (!path1g(y, A, P, 400, yf)) { okk = 0; if (getenv("NKS_ENDEXP_LOG")) fprintf(stderr, "endexp axis %d: path to 2^-%d failed\n", k, q == 0 ? 20 : 28); break; }
      XG Xf = *X; for (int l = 0; l < 3; l++) Xf.al[l] = xf[l]; int Ef[NU][3];
      if (!expo(yf, &Xf, Ef, NULL)) { okk = 0; break; }
      for (int j = 0; j < NU; j++) Ek[q][j] = Ef[j][k];
      memcpy(y, yf, sizeof y); memcpy(A, P, sizeof P); }
    if (!okk) continue;
    int same = 1; for (int j = 0; j < NU; j++) if (Ek[0][j] != Ek[1][j]) same = 0;
    if (getenv("NKS_ENDEXP_LOG")) { fprintf(stderr, "endexp axis %d lo %.3g hi %.3g: centre / 2^-20 / 2^-28:", k, X->lo[k], X->hi[k]);
      for (int j = 0; j < NU; j++) fprintf(stderr, " %d/%d/%d", E[j][k], Ek[0][j], Ek[1][j]); fprintf(stderr, "\n"); }
    if (!same) continue;
    ENDEXP_SET++; int chg = 0; for (int j = 0; j < NU; j++) { if (E[j][k] != Ek[1][j]) chg = 1; E[j][k] = Ek[1][j]; } ENDEXP_CHG += chg; } }
static int ETRIM = 1; static long ETRIM_N = 0;
static int EZERO = 0;
static double pair_lf(const XG *X, int E[NU][3]) { double T = 0;
  for (int q = 0; q < 6; q++) { int i = PAIRS[q][0], j = PAIRS[q][1], r = 4 + q; double s = 0;
    for (int k = 0; k < 3; k++) { int g = GG[1][k] - GG[2][k], e = E[i][k] + E[j][k] + (i == 3 ? g : 0) + (j == 3 ? g : 0), m = e < 0 ? e : 0, n = 3 * E[r][k] + 2 * m; if (n < 0) s += -n * log(X->al[k]); }
    if (fabs(s) > fabs(T)) T = s; }
  return T; }
static void trim_exponents(const XG *X, int E[NU][3]) {
  double T = pair_lf(X, E), HI = 5.5, LO = -14; if (T <= HI && T >= LO) return;
  ETRIM_N++;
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
  if (X->tree) { for (int k = 0; k < 3; k++) D->rhoc[k] = TRHO[k]; }
  else if (GDEF) { D->rhoc[0] = 1 / (X->sc * X->sc); D->rhoc[1] = D->rhoc[0] / X->ac; D->rhoc[2] = D->rhoc[1] / X->wc; }
  else { double ly[3] = {log(X->wc), 2 * log(X->sc), log(X->ac)};
    for (int k = 0; k < 3; k++) D->rhoc[k] = exp((GG[k][0] * ly[0] + GG[k][1] * ly[1] + GG[k][2] * ly[2]) / 6.0); }
  for (int j = 0; j < NU; j++) { D->uc[j] = sc[j]; memcpy(D->Eu[j], E[j], sizeof(int[3])); }
  D->uc[3] = sc[3] * (GDEF && !X->tree ? X->wc : D->rhoc[1] / D->rhoc[2]); for (int l = 0; l < 3; l++) D->Eu[3][l] += GG[1][l] - GG[2][l];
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
  int ok, ax; char why[24];
  double sp, y0max, rmax, y0[NU], r[NU], fr[NU], fi[NU];
  int E[NU][3]; cplx sc[NU]; RowData D; XG X;
  cplx Cc[NMX][NU]; int DF, DJ; cplx Y[NU][NU][NY1];
  double cpu;
  double minop, condmax, unode;
} CheckOut;
typedef struct { int DF, DJ; const cplx (*Cgiven)[NU]; const cplx (*Ygiven)[NU][NY1]; const int (*Egiven)[3]; } CheckOpt;
static int matrixM(const Lay *L, const cplx Y[NU][NU][NY1], TM (*B)[NU], int Bset[NU][NU], double M[NU][NU]) {
  static double ayr[NU][NU][3], ayi[NU][NU][3], nr[NU][NU], ni[NU][NU];
  static const int YDG[NY1] = {0, 1, 1, 1, 2, 2, 2, 2, 2, 2}; int dY = NYU > 4 ? 2 : 1;
  for (int a = 0; a < NU; a++) for (int j = 0; j < NU; j++) {
    for (int d = 0; d < 3; d++) ayr[a][j][d] = ayi[a][j][d] = 0;
    for (int m = 0; m < NYU; m++) { ayr[a][j][YDG[m]] += fabs(creal(Y[a][j][m])); ayi[a][j][YDG[m]] += fabs(cimag(Y[a][j][m])); }
    nr[a][j] = ayr[a][j][0] + ayr[a][j][1] + ayr[a][j][2]; ni[a][j] = ayi[a][j][0] + ayi[a][j][1] + ayi[a][j][2]; }
  int D = L->D, npy = NYU > 4 ? L->npy2 : L->npy;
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
static double cpu_now(void) { struct timespec t; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int check_box(const cplx yc[NU], const Box *B, const CheckOpt *opt, CheckOut *o) {
  double t0 = cpu_now(); memset(o, 0, sizeof *o); o->DF = opt->DF; o->DJ = opt->DJ; o->ax = 0; o->sp = 9e9;
  static cplx Us[NG][NU], et[NG][NU];
  xg_init(B, &o->X); XG *X = &o->X;
  o->minop = 9e9; o->condmax = 0; o->unode = 0;
  o->ax = long_axis(B);
  if (!to_nodes(yc, B, Us)) { strcpy(o->why, "track"); o->cpu = cpu_now() - t0; return 0; }
  for (int g = 0; g < NG; g++) { double s, nu, w; geo(B, GX[g], &s, &nu, &w); double cq[6] = {1, 1, w, 1, w, w};
    for (int q = 0; q < 6; q++) { double v = cabs(1 + cq[q] * Us[g][PAIRS[q][0]] * Us[g][PAIRS[q][1]]); if (v < o->minop) o->minop = v; }
    for (int j = 0; j < NU; j++) { double v = cabs(j == 3 ? Us[g][3] * w : Us[g][j]); if (v > o->unode) o->unode = v; } }
  if (opt->Egiven) memcpy(o->E, opt->Egiven, sizeof o->E);
  else if (!expo(yc, X, o->E, NULL)) { strcpy(o->why, "expo"); o->cpu = cpu_now() - t0; return 0; }
  if (!opt->Egiven && X->tree && ENDEXP) end_exponents(yc, X, o->E);
  if (!opt->Egiven && X->tree && X->lo[2] == 0 && getenv("END_POWERS")) { const char *q = getenv("END_POWERS"); for (int j = 0; j < NU; j++) { char *e; long v = strtol(q, &e, 10); if (e == q) break; o->E[j][2] = (int)v; q = *e == ',' ? e + 1 : e; } }
  if (!opt->Egiven && X->tree && ETRIM) trim_exponents(X, o->E);
  if (EZERO && !opt->Egiven && X->tree) for (int k = 0; k < 3; k++) if (X->lo[k] > 0) { int g = GG[1][k] - GG[2][k], me = 0; for (int j = 0; j < NU; j++) { int e = abs(o->E[j][k] + (j == 3 ? g : 0)); if (e > me) me = e; }
    if (me && X->be[k] / X->al[k] * me <= .5) for (int j = 0; j < NU; j++) { int e = o->E[j][k] + (j == 3 ? g : 0); e = EZERO == 1 ? e / 2 : EZERO == 2 ? e / 4 : 0; o->E[j][k] = e - (j == 3 ? g : 0); } }
  for (int j = 0; j < NU; j++) o->sc[j] = ((X->tree && TNUL_SET) ? TNUL[j] : cabs(yc[j]) < 1e-12) ? .1 : yc[j];
  if (X->tree) for (int j = 0; j < NU; j++) if (TNUL_SET ? !TNUL[j] : cabs(yc[j]) >= 1e-12) {
    double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(X->al[k], (double)o->E[j][k]); o->sc[j] = yc[j] / xv; }
  rowdata(o->sc, o->E, X, &o->D);
  for (int g = 0; g < NG; g++) for (int j = 0; j < NU; j++) {
    double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(X->al[k] + X->be[k] * GX[g][k], (double)o->E[j][k]);
    et[g][j] = Us[g][j] / (o->sc[j] * xv); }
  const Lay *LF = &LAY[opt->DF], *LJ = &LAY[opt->DJ];
  for (int i = 0; i < LF->NM; i++) for (int j = 0; j < NU; j++) {
    if (opt->Cgiven) { o->Cc[i][j] = opt->Cgiven[i][j]; continue; }
    cplx s = 0; for (int g = 0; g < NG; g++) s += LF->P[i][g] * et[g][j]; o->Cc[i][j] = s; }
  static TM cen[NU], F[NU]; XC xf; xc_init(&xf, LF, X);
  for (int j = 0; j < NU; j++) { tm_zero(LF, &cen[j]); for (int i = 0; i < LF->NM; i++) { cen[j].re[i] = creal(o->Cc[i][j]); cen[j].im[i] = cimag(o->Cc[i][j]); } }
  rows_tm(&o->D, cen, &xf, 0, F, NULL, NULL); xc_free(&xf);
  for (int j = 0; j < NU; j++) { o->fr[j] = tm_mr(LF, &F[j]); o->fi[j] = tm_mi(LF, &F[j]); }
  if (opt->Ygiven) memcpy(o->Y, opt->Ygiven, sizeof o->Y);
  else {
    static cplx Ji[NG][NU * NU];
    for (int g = 0; g < NG; g++) { double xv[3]; for (int k = 0; k < 3; k++) xv[k] = X->al[k] + X->be[k] * GX[g][k];
      cplx J[NU][NU], Iv[NU * NU]; rows_pt_jac(&o->D, et[g], xv, J);
      double nJ = 0; for (int a = 0; a < NU; a++) { double s = 0; for (int b = 0; b < NU; b++) s += cabs(J[a][b]); if (s > nJ) nJ = s; }
      for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) Iv[a * NU + b] = a == b;
      if (!csolve(NU, J, Iv, NU)) { strcpy(o->why, "singular"); o->cpu = cpu_now() - t0; return 0; }
      for (int k = 0; k < NU * NU; k++) { if (!isfinite(creal(Iv[k])) || !isfinite(cimag(Iv[k]))) { strcpy(o->why, "singular"); o->cpu = cpu_now() - t0; return 0; } Ji[g][k] = Iv[k]; }
      double nI = 0; for (int a = 0; a < NU; a++) { double s = 0; for (int b = 0; b < NU; b++) s += cabs(Iv[a * NU + b]); if (s > nI) nI = s; }
      if (nJ * nI > o->condmax) o->condmax = nJ * nI; }
    memset(o->Y, 0, sizeof o->Y);
    for (int m = 0; m < NYU; m++) for (int k = 0; k < NU * NU; k++) { cplx s = 0; for (int g = 0; g < NG; g++) s += (NYU > 4 ? PY2 : PY1)[m][g] * Ji[g][k]; o->Y[k / NU][k % NU][m] = s; } }
  for (int a = 0; a < NU; a++) { double A1 = 0, A2 = 0;
    for (int b = 0; b < NU; b++) { double nr = 0, ni = 0; for (int m = 0; m < NYU; m++) { nr += fabs(creal(o->Y[a][b][m])); ni += fabs(cimag(o->Y[a][b][m])); }
      A1 += nr * o->fr[b] + ni * o->fi[b]; A2 += ni * o->fr[b] + nr * o->fi[b]; }
    o->y0[a] = A1 > A2 ? A1 : A2; if (o->y0[a] > o->y0max) o->y0max = o->y0[a]; }
  static TM cj[NU], cb[NU], Jb[NU][NU]; int Jset[NU][NU];
  for (int j = 0; j < NU; j++) { tm_zero(LJ, &cj[j]);
    for (int i = 0; i < LF->NM; i++) { const int *e = LF->e[i];
      if (LF->dg[i] <= opt->DJ) { int k = LJ->idx[e[0]][e[1]][e[2]]; cj[j].re[k] = creal(o->Cc[i][j]); cj[j].im[k] = cimag(o->Cc[i][j]); }
      else { cj[j].er += fabs(creal(o->Cc[i][j])); cj[j].ei += fabs(cimag(o->Cc[i][j])); } } }
  XC xj; xc_init(&xj, LJ, X);
  double r[NU], M[NU][NU]; for (int a = 0; a < NU; a++) r[a] = 1.5 * o->y0[a] + 1e-300;
  int ok = 0; strcpy(o->why, "contraction");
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
  memcpy(o->r, r, sizeof r); o->rmax = 0; for (int a = 0; a < NU; a++) if (r[a] > o->rmax) o->rmax = r[a];
  o->ok = ok; if (ok) o->why[0] = 0;
  { double best = -1; for (int k = 0; k < 3; k++) { double sk = 0;
      for (int j = 0; j < NU; j++) { double s = 0; for (int i = 0; i < LF->NM; i++) s += cabs(o->Cc[i][j]) * LF->dg[i] * LF->e[i][k]; if (s > sk) sk = s; }
      if (sk > best) { best = sk; o->ax = k; } } }
  o->cpu = cpu_now() - t0; return ok; }
static void halves(const Box *b, int ax, Box *x, Box *z) {
  *x = *b; *z = *b;
  if (b->tx) { double c = .5 * (b->x[ax][0] + b->x[ax][1]); x->x[ax][1] = c; z->x[ax][0] = c; box_from_x(x); box_from_x(z); return; }
  double *lo = ax == 0 ? (double *)b->w : ax == 1 ? (double *)b->s : (double *)b->n;
  double l = lo[0], h = lo[1], c = ax == 0 ? sqrt(l * h) : .5 * (l + h);
  if (!GDEF) { double e = ax == 0 ? 6 : 3; c = pow(.5 * (pow(l, 1 / e) + pow(h, 1 / e)), e); }
  double *px = ax == 0 ? x->w : ax == 1 ? x->s : x->n, *pz = ax == 0 ? z->w : ax == 1 ? z->s : z->n; px[1] = c; pz[0] = c; }
typedef struct { int ok, tests, maxdep; double vol, cpu; char why[16]; } CountOut;
#define STK 4096
static void count_boxes(const cplx yc[NU], const Box *box, const CheckOpt *opt, int lim, CountOut *co, FILE *fb, int orbit) {
  static cplx sy[STK][NU]; static Box sb[STK]; static int sd[STK]; int ns = 0; double t0 = cpu_now();
  memset(co, 0, sizeof *co); memcpy(sy[0], yc, sizeof(cplx[NU])); sb[0] = *box; sd[0] = 0; ns = 1;
  CheckOut *o = malloc(sizeof(CheckOut));
  while (ns > 0) {
    if (co->ok + ns > lim) { strcpy(co->why, "limit"); break; }
    ns--; cplx y[NU]; memcpy(y, sy[ns], sizeof y); Box b = sb[ns]; int dep = sd[ns];
    int r = check_box(y, &b, opt, o); co->tests++;
    if (fb) fprintf(fb, "%d\t%d\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%s\t%.4g\t%.3g\t%.3g\t%.3f\n", orbit, dep, b.w[0], b.w[1], b.s[0], b.s[1], b.n[0], b.n[1],
                    r ? "ok" : o->why, o->sp, o->y0max, o->rmax, o->cpu);
    if (r) { co->ok++; co->vol += ldexp(1.0, -dep); if (dep > co->maxdep) co->maxdep = dep; continue; }
    if (dep >= 12) { strcpy(co->why, "depth"); break; }
    double C[3]; ctr3(&b, C); Box h2[2]; halves(&b, o->ax, &h2[0], &h2[1]); int lost = 0;
    for (int k = 0; k < 2; k++) { double Q[3]; ctr3(&h2[k], Q); cplx ye[NU];
      if (!go_to(y, C, Q, ye)) { lost = 1; break; }
      if (ns >= STK) { lost = 2; break; }
      memcpy(sy[ns], ye, sizeof ye); sb[ns] = h2[k]; sd[ns] = dep + 1; ns++; }
    if (lost) { strcpy(co->why, lost == 1 ? "track" : "stack"); break; } }
  free(o); co->cpu = cpu_now() - t0; }
static const char *jkey(const char *s, const char *key) { char pat[160]; snprintf(pat, sizeof pat, "\"%s\":", key); const char *p = strstr(s, pat); return p ? p + strlen(pat) : NULL; }
static int jnums(const char *p, double *out, int max) {
  if (!p) return -1; while (*p == ' ') p++;
  if (*p != '[') { if (max > 0) out[0] = strtod(p, NULL); return 1; }
  int depth = 0, n = 0;
  do { if (*p == '[') depth++; else if (*p == ']') depth--;
    else if (strchr("-+0123456789.", *p)) { char *e; double v = strtod(p, &e); if (e == p) { p++; continue; } if (n < max) out[n] = v; n++; p = e; continue; }
    p++; } while (depth > 0 && *p);
  return n; }
static int jnums_null(const char *p, double *out, int max, double nullv) {
  if (!p) return -1; while (*p == ' ') p++; if (*p != '[') return jnums(p, out, max);
  int depth = 0, n = 0;
  do { if (*p == '[') depth++; else if (*p == ']') depth--;
    else if (!strncmp(p, "null", 4)) { if (n < max) out[n] = nullv; n++; p += 4; continue; }
    else if (strchr("-+0123456789.", *p)) { char *e; double v = strtod(p, &e); if (e == p) { p++; continue; } if (n < max) out[n] = v; n++; p = e; continue; }
    p++; } while (depth > 0 && *p);
  return n; }
static char *read_line(const char *path, int line) {
  FILE *f = fopen(path, "r"); if (!f) { perror(path); exit(2); }
  char *buf = NULL; size_t cap = 0; ssize_t n; int k = 0;
  while ((n = getline(&buf, &cap, f)) > 0) { if (k == line) { fclose(f); return buf; } k++; }
  fclose(f); free(buf); return NULL; }
static void print_check(const char *tag, const CheckOut *o) {
  printf("%s: ok %d why '%s' contraction %.4g  y0max %.3e  rmax %.3e  cpu %.3f s\n", tag, o->ok, o->why, o->sp, o->y0max, o->rmax, o->cpu);
  printf("   y0  :"); for (int a = 0; a < NU; a++) printf(" %.3e", o->y0[a]); printf("\n");
  printf("   r   :"); for (int a = 0; a < NU; a++) printf(" %.3e", o->r[a]); printf("\n");
  printf("   |F| :"); for (int a = 0; a < NU; a++) printf(" %.3e", o->fr[a] > o->fi[a] ? o->fr[a] : o->fi[a]); printf("\n"); }
static int mode_testbox(const char *path, int line) {
  char *L = read_line(path, line); if (!L) { fprintf(stderr, "no line %d\n", line); return 2; }
  double v[4096]; Box B; const char *pb = jkey(L, "box");
  jnums(jkey(pb, "w"), v, 2); B.w[0] = v[0]; B.w[1] = v[1]; jnums(jkey(pb, "s"), v, 2); B.s[0] = v[0]; B.s[1] = v[1]; jnums(jkey(pb, "nu"), v, 2); B.n[0] = v[0]; B.n[1] = v[1];
  double orb; jnums(jkey(L, "orbit"), &orb, 1);
  cplx yc[NU]; jnums(jkey(L, "zero_at_centre"), v, 20); for (int j = 0; j < NU; j++) yc[j] = v[2 * j] + I * v[2 * j + 1];
  int Ef[NU][3]; jnums(jkey(L, "exponents_E"), v, 30); for (int j = 0; j < NU; j++) for (int k = 0; k < 3; k++) Ef[j][k] = (int)v[3 * j + k];
  static cplx Cf[NMX][NU]; int n = jnums(jkey(L, "eta_coeff_by_unknown"), v, 4096);
  if (n != NU * 84 * 2) { fprintf(stderr, "eta coeff count %d\n", n); return 3; }
  for (int j = 0; j < NU; j++) for (int i = 0; i < 84; i++) Cf[i][j] = v[(j * 84 + i) * 2] + I * v[(j * 84 + i) * 2 + 1];
  static cplx Yf[NU][NU][NY1]; memset(Yf, 0, sizeof Yf); n = jnums(jkey(L, "Y1_coeff"), v, 4096); if (n != NU * NU * 4 * 2) { fprintf(stderr, "Y count %d\n", n); return 3; }
  for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) for (int m = 0; m < 4; m++) { int k = ((a * NU + b) * 4 + m) * 2; Yf[a][b][m] = v[k] + I * v[k + 1]; }
  const char *c1 = jkey(L, "check_Y1"); double contr, y0f[NU], rf[NU], resf[NU];
  jnums(jkey(c1, "contraction"), &contr, 1); jnums(jkey(c1, "centre_error_A"), y0f, NU); jnums(jkey(c1, "radii"), rf, NU); jnums(jkey(c1, "residual_norm"), resf, NU);
  printf("== orbit %.0f  box w %g-%g s %g-%g nu %g-%g\n", orb, B.w[0], B.w[1], B.s[0], B.s[1], B.n[0], B.n[1]);
  printf("file : contraction %.4g  y0max %.3e  rmax %.3e\n   y0  :", contr, 0., 0.); for (int a = 0; a < NU; a++) printf(" %.3e", y0f[a]); printf("\n   r   :");
  for (int a = 0; a < NU; a++) printf(" %.3e", rf[a]); printf("\n   |F| :"); for (int a = 0; a < NU; a++) printf(" %.3e", resf[a]); printf("\n");
  CheckOut *o = malloc(sizeof(CheckOut));
  CheckOpt op = {6, 6, (const cplx (*)[NU])Cf, (const cplx (*)[NU][NY1])Yf, (const int (*)[3])Ef};
  check_box(yc, &B, &op, o); print_check("given C,Y,E (6,6)", o);
  { double g[64]; const char *gc = jkey(L, "generic_chart"); jnums(jkey(gc, "rho_c"), g, 3);
    printf("   rho_c file %.12g %.12g %.12g | mine %.12g %.12g %.12g\n", g[0], g[1], g[2], o->D.rhoc[0], o->D.rhoc[1], o->D.rhoc[2]);
    jnums(jkey(gc, "u_c"), g, 20); double du = 0; for (int j = 0; j < NU; j++) { double d = cabs(o->D.uc[j] - (g[2 * j] + I * g[2 * j + 1])) / cabs(o->D.uc[j]); if (d > du) du = d; }
    int Eu[30]; jnums(jkey(gc, "E_u"), g, 30); int de = 0; for (int j = 0; j < NU; j++) for (int k = 0; k < 3; k++) if ((int)g[3 * j + k] != o->D.Eu[j][k]) de++;
    printf("   u_c max rel diff %.2e, E_u entries differing %d\n", du, de); (void)Eu; }
  CheckOpt op2 = {6, 6, NULL, NULL, NULL};
  check_box(yc, &B, &op2, o); print_check("own pipeline (6,6)", o);
  int de = 0; for (int j = 0; j < NU; j++) for (int k = 0; k < 3; k++) if (o->E[j][k] != Ef[j][k]) de++;
  double dc = 0, dy = 0; for (int i = 0; i < 84; i++) for (int j = 0; j < NU; j++) { double d = cabs(o->Cc[i][j] - Cf[i][j]); if (d > dc) dc = d; }
  for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) for (int m = 0; m < 4; m++) { double d = cabs(o->Y[a][b][m] - Yf[a][b][m]) / (cabs(Yf[a][b][0]) + 1e-300); if (d > dy) dy = d; }
  printf("   E entries differing from file %d; centre coeff max abs diff %.2e; Y max rel diff %.2e\n", de, dc, dy);
  printf("   E mine:"); for (int j = 0; j < NU; j++) printf(" (%d,%d,%d)", o->E[j][0], o->E[j][1], o->E[j][2]); printf("\n");
  int degs[6][2] = {{6, 3}, {6, 2}, {5, 3}, {4, 3}, {4, 2}, {3, 2}};
  for (int k = 0; k < 6; k++) { CheckOpt o3 = {degs[k][0], degs[k][1], NULL, NULL, NULL}; check_box(yc, &B, &o3, o);
    printf("   DF %d DJ %d: ok %d contraction %.3g centre error %.2e radius %.2e cpu %.3f s\n", degs[k][0], degs[k][1], o->ok, o->sp, o->y0max, o->rmax, o->cpu); }
  int dd[3][2] = {{4, 2}, {3, 2}, {6, 3}};
  for (int k = 0; k < 3; k++) { CheckOpt o4 = {dd[k][0], dd[k][1], NULL, NULL, NULL}; CountOut co; count_boxes(yc, &B, &o4, 64, &co, NULL, (int)orb);
    printf("   halving DF %d DJ %d: boxes %d tests %d maxdepth %d vol %.4f state '%s' cpu %.3f s\n", dd[k][0], dd[k][1], co.ok, co.tests, co.maxdep, co.vol, co.why, co.cpu); }
  free(o); free(L); return 0; }
static int mode_seeds(int argc, char **argv) {
  if (argc < 15) { fprintf(stderr, "usage: seeds SEEDS.jsonl OUT.tsv w1 w2 s1 s2 n1 n2 DF DJ LIMIT FIRST LAST\n"); return 2; }
  const char *sp = argv[2], *op = argv[3]; Box B = {{atof(argv[4]), atof(argv[5])}, {atof(argv[6]), atof(argv[7])}, {atof(argv[8]), atof(argv[9])}};
  int DF = atoi(argv[10]), DJ = atoi(argv[11]), lim = atoi(argv[12]), first = atoi(argv[13]), last = atoi(argv[14]);
  FILE *fo = fopen(op, "w"); if (!fo) { perror(op); return 2; }
  char bp[4096]; snprintf(bp, sizeof bp, "%s.boxes", op); FILE *fb = fopen(bp, "w");
  fprintf(fo, "#line\torbit\tumax_box\tstate\tboxes\ttests\tmaxdepth\tvol\tcontr_whole\ty0_whole\tr_whole\twhy_whole\tcpu_s\tE_max\n");
  FILE *f = fopen(sp, "r"); if (!f) { perror(sp); return 2; }
  char *buf = NULL; size_t cap = 0; int k = 0; double C[3]; ctr3(&B, C);
  CheckOut *o = malloc(sizeof(CheckOut));
  while (getline(&buf, &cap, f) > 0) {
    if (k < first) { k++; continue; } if (k > last) break;
    double v[32], s, mb, t, orb = -1; jnums(jkey(buf, "z"), v, 20); jnums(jkey(buf, "s"), &s, 1); jnums(jkey(buf, "mb"), &mb, 1); jnums(jkey(buf, "t"), &t, 1);
    if (jkey(buf, "orbit")) jnums(jkey(buf, "orbit"), &orb, 1);
    double t0 = cpu_now(); cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1];
    double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {s, sqrt(a0), mb * t};
    if (!newt(y, A[0], A[1] * A[1], A[2], 12)) { fprintf(fo, "%d\t%.0f\t0\tseed\t0\t0\t0\t0\t0\t0\t0\t-\t%.3f\t0\n", k, orb, cpu_now() - t0); fflush(fo); k++; continue; }
    cplx yc[NU]; if (!go_to(y, A, C, yc)) { fprintf(fo, "%d\t%.0f\t0\tlost\t0\t0\t0\t0\t0\t0\t0\t-\t%.3f\t0\n", k, orb, cpu_now() - t0); fflush(fo); k++; continue; }
    double um = 0; for (int j = 0; j < NU; j++) { double a = cabs(j == 3 ? yc[3] * C[2] : yc[j]); if (a > um) um = a; }
    CheckOpt opt = {DF, DJ, NULL, NULL, NULL}; int r = check_box(yc, &B, &opt, o);
    int em = 0; for (int j = 0; j < NU; j++) for (int kk = 0; kk < 3; kk++) if (abs(o->E[j][kk]) > em) em = abs(o->E[j][kk]);
    if (r) { if (fb) fprintf(fb, "%.0f\t0\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\tok\t%.4g\t%.3g\t%.3g\t%.3f\n", orb, B.w[0], B.w[1], B.s[0], B.s[1], B.n[0], B.n[1], o->sp, o->y0max, o->rmax, o->cpu);
      fprintf(fo, "%d\t%.0f\t%.4g\tok\t1\t1\t0\t1\t%.4g\t%.3g\t%.3g\t-\t%.3f\t%d\n", k, orb, um, o->sp, o->y0max, o->rmax, cpu_now() - t0, em); }
    else { CountOut co; double sp0 = o->sp, y00 = o->y0max, r0 = o->rmax; char w0[24]; strcpy(w0, o->why);
      count_boxes(yc, &B, &opt, lim, &co, fb, (int)orb);
      fprintf(fo, "%d\t%.0f\t%.4g\t%s\t%d\t%d\t%d\t%.4f\t%.4g\t%.3g\t%.3g\t%s\t%.3f\t%d\n", k, orb, um, co.why[0] ? co.why : "ok", co.ok, co.tests, co.maxdep, co.vol, sp0, y00, r0, w0, cpu_now() - t0, em); }
    fflush(fo); if (fb) fflush(fb); k++; }
  free(o); free(buf); fclose(f); fclose(fo); if (fb) fclose(fb); return 0; }
#ifndef NKS_NO_MAIN
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: nks_emit_v1 testbox FILE LINE | seeds ...\n"); return 2; }
  init_all();
  if (!strcmp(argv[1], "testbox") && argc >= 4) return mode_testbox(argv[2], atoi(argv[3]));
  if (!strcmp(argv[1], "seeds")) return mode_seeds(argc, argv);
  fprintf(stderr, "unknown mode\n"); return 2; }
#endif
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
  int ver; long kP[6]; int degY;
} NKCert;
static void cert_init(NKCert *c) {
  for (int k = 0; k < 3; k++) mpz_inits(c->rhoC[k], c->xA[k], c->xB[k], NULL); for (int j = 0; j < 10; j++) mpz_inits(c->ucR[j], c->ucI[j], c->rd[j], c->ell[j], NULL);
  for (int r = 0; r < 4; r++) mpz_init(c->lam[r]); for (int k = 0; k < 20; k++) mpz_init(c->uPolys[k]); for (int k = 0; k < 200; k++) mpz_init(c->ys[k]); c->degUsed = 6; c->ver = 1; c->degY = 1; for (int q = 0; q < 6; q++) c->kP[q] = 0; }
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
static int XNORM_O = 0;
static void pm_cancelOnly(const PLx *L, const PM *x, PM *o) { (void)L; pm_copy(o, x); }
static void cpm_cancelOnly(const PLx *L, const CPM *x, CPM *o) { pm_cancelOnly(L, &x->r, &o->r); pm_cancelOnly(L, &x->i, &o->i); }
static void pairO(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, int i, int j, Z3 a, Z3 b, CPM *o) {
  CPM ui, uj, cP, ee, t1, t2, xa; PM xb; cpm_init(&ui); cpm_init(&uj); cpm_init(&cP); cpm_init(&ee); cpm_init(&t1); cpm_init(&t2); cpm_init(&xa); pm_init(&xb);
  ucC(c, i, &ui); ucC(c, j, &uj); ln_mul(L, &ui, &uj, &cP); ln_mul(L, &eta[i], &eta[j], &ee); ln_mul(L, &cP, &ee, &t1);
  xmon(L, P, b, &xb); ln_mulR(L, &xb, &t1, &t2); xmon(L, P, a, &xa.r); pm_zero(&xa.i);
  if (XNORM_O) { CPM tt; cpm_init(&tt); cpm_add(L, &xa, &t2, &tt); cpm_cancelOnly(L, &tt, o); cpm_clear(&tt); }
  else cpm_add(L, &xa, &t2, o);
  cpm_clear(&ui); cpm_clear(&uj); cpm_clear(&cP); cpm_clear(&ee); cpm_clear(&t1); cpm_clear(&t2); cpm_clear(&xa); pm_clear(&xb); }
static void pairQ(const PLx *L, const NKCert *c, const PowTab *P, const CPM *eta, int R, Z3 cc, CPM *o) {
  CPM u, t1, cR3, ee, t2; PM xc; cpm_init(&u); cpm_init(&t1); cpm_init(&cR3); cpm_init(&ee); cpm_init(&t2); pm_init(&xc);
  ucC(c, R, &u); ln_mul(L, &u, &u, &t1); ln_mul(L, &t1, &u, &cR3); ln_mul(L, &eta[R], &eta[R], &ee); ln_mul(L, &cR3, &ee, &t2);
  xmon(L, P, cc, &xc); ln_mulR(L, &xc, &t2, o);
  cpm_clear(&u); cpm_clear(&t1); cpm_clear(&cR3); cpm_clear(&ee); cpm_clear(&t2); pm_clear(&xc); }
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
    if (c->ver >= 2) { pairO2(L, c, P, eta, i, j, e[0], e[1], c->kP[q], &O); pairQ2(L, c, P, eta, R, e[2], c->kP[q], &Q); }
    else { pairO(L, c, P, eta, i, j, e[0], e[1], &O); pairQ(L, c, P, eta, R, e[2], &Q); }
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
    if (c->ver >= 2) { pairO2(L, c, P, eta, i, j, e[0], e[1], c->kP[q], &O); pairQ2(L, c, P, eta, R, e[2], c->kP[q], &Q); }
    else { pairO(L, c, P, eta, i, j, e[0], e[1], &O); pairQ(L, c, P, eta, R, e[2], &Q); }
    ln_mul(L, &O, &O, &a); ln_mul(L, &Q, &a, &b); cpm_mulSmall(L, 3, &b, &J[1 + q][R]);
    ucC(c, i, &ui); ucC(c, j, &uj); ln_mul(L, &ui, &uj, &cP);
    for (int s = 0; s < 2; s++) { int l = s == 0 ? i : j, other = s == 0 ? j : i;
      ln_mul(L, &Q, &eta[R], &a); ln_mul(L, &a, &O, &b);
      ln_mul(L, &cP, &eta[other], &d); xmon(L, P, e[1], &xs); ln_mulR(L, &xs, &d, &f);
      if (c->ver >= 2) { PM t2c; pm_init(&t2c); p2cC(c->kP[q], &t2c); CPM f2; cpm_init(&f2); ln_mulR(L, &t2c, &f, &f2); cpm_copy(&f, &f2); cpm_clear(&f2); pm_clear(&t2c); }
      ln_mul(L, &b, &f, &g); cpm_mulSmall(L, 2, &g, &J[1 + q][l]); }
    cpm_clear(&O); cpm_clear(&Q); cpm_clear(&a); cpm_clear(&b); cpm_clear(&d); cpm_clear(&ui); cpm_clear(&uj); cpm_clear(&cP); cpm_clear(&f); cpm_clear(&g); }
  if (c->ver >= 2) { const int SR[4] = {0, 7, 8, 9}; CPM t; cpm_init(&t); for (int r = 0; r < 4; r++) for (int l = 0; l < 10; l++) { cancC(L, &J[SR[r]][l], &t); cpm_copy(&J[SR[r]][l], &t); } cpm_clear(&t); }
  cpm_clear(&tc); cpm_clear(&te); cpm_clear(&tv); cpm_clear(&tmp); pm_clear(&xs); }
typedef struct { int stage_ok, ok; mpz_t y0[10], qRd[10]; double need_over_rd[10]; double mil[10][10]; int row_ok[10]; } ExactDiag;
static void diag_init(ExactDiag *d) { for (int i = 0; i < 10; i++) mpz_inits(d->y0[i], d->qRd[i], NULL); }
static void diag_clear(ExactDiag *d) { for (int i = 0; i < 10; i++) mpz_clears(d->y0[i], d->qRd[i], NULL); }
static int XRES_VALID = 0, XRES_OK = 0;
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
  if (c->ver >= 2) for (int q = 0; q < 6; q++) if (c->kP[q] < 0 || c->kP[q] > 64) okd = 0;
  if (c->ver == 3 && c->degY != 1 && c->degY != 2) okd = 0;
  mpz_clear(bnd); if (!okd) return 0;
  static CPM Y[10][10], F[10], eb[10], ec[10], J[10][10]; static int inited = 0;
  if (!inited) { for (int a = 0; a < 10; a++) { cpm_init(&F[a]); cpm_init(&eb[a]); cpm_init(&ec[a]); for (int b = 0; b < 10; b++) { cpm_init(&Y[a][b]); cpm_init(&J[a][b]); } } inited = 1; }
  for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) { unpack_y3n(c->ys[2 * (10 * a + b)], c->ver == 3 && c->degY == 2 ? 10 : 4, &Y[a][b].r); unpack_y3n(c->ys[2 * (10 * a + b) + 1], c->ver == 3 && c->degY == 2 ? 10 : 4, &Y[a][b].i); if (!cpm_ok(&Y[a][b])) return 0; }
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
  int all = 1, zero[10][10]; for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) zero[a][b] = nothing(&J[a][b].r) && nothing(&J[a][b].i) && cpm_ok(&J[a][b]);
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
static int EXACTOFF_TREE = 0;
static int FORCE_SPLIT = 0;
static void curv_axes(const CheckOut *o, double sk[3]) { const Lay *LF = &LAY[o->DF];
  for (int k = 0; k < 3; k++) { sk[k] = 0; for (int j = 0; j < NU; j++) { double s = 0; for (int i = 0; i < LF->NM; i++) s += cabs(o->Cc[i][j]) * LF->dg[i] * LF->e[i][k]; if (s > sk[k]) sk[k] = s; } } }
static int CHECKVER = 1;
static void kp_auto(NKCert *c) {
  for (int q = 0; q < 6; q++) { int i = XPAIRS[q][0], j = XPAIRS[q][1];
    double a = hypot(mpz_get_d(c->ucR[i]), mpz_get_d(c->ucI[i])) / 18446744073709551616.0, b = hypot(mpz_get_d(c->ucR[j]), mpz_get_d(c->ucI[j])) / 18446744073709551616.0, cp = a * b;
    { double x1 = 1, x2 = 1; for (int kk = 0; kk < 3; kk++) { double xa = mpz_get_d(c->xA[kk]) / 18446744073709551616.0; long e = c->E[3 * i + kk] + c->E[3 * j + kk], m = e < 0 ? e : 0; x1 *= pow(xa, (double)-m); x2 *= pow(xa, (double)(e - m)); } cp *= x2; if (x1 > cp) cp = x1; }
    long k = 0; if (cp > 1) { double r = nearbyint(log2(cp)); k = r < 0 ? 0 : r > 64 ? 64 : (long)r; } c->kP[q] = k; } }
static int build_cert_raw(const int G[3][3], const int Eu[NU][3], const double rhoc[3], const cplx uc_in[NU], const double al[3], const double be[3],
                          const Lay *LF, cplx (*Cc)[NU], cplx (*Y)[NU][NY1], int degUsed, NKCert *c);
static void endexp_report(void);
static void endexp_atexit(void) { static int done = 0; if (!done) { done = 1; atexit(endexp_report); } }
static void endexp_report(void) { if (ENDEXP_N) fprintf(stderr, "end exponents (v14): %ld end axes tried, %ld set from the far zero, %ld of them changed E\n", ENDEXP_N, ENDEXP_SET, ENDEXP_CHG); }
static int CERT_XEXACT = 0;
static int mid_exact(double l, double h) {
  mpq_t L, Hh, s, c; mpq_inits(L, Hh, s, c, NULL); mpq_set_d(L, l); mpq_set_d(Hh, h);
  mpq_add(s, L, Hh); mpq_set_d(c, .5 * (l + h)); mpq_mul_2exp(c, c, 1); int r = mpq_equal(s, c);
  mpq_sub(s, Hh, L); mpq_set_d(c, .5 * (h - l)); mpq_mul_2exp(c, c, 1); r = r && mpq_equal(s, c);
  mpq_clears(L, Hh, s, c, NULL); return r; }
static int build_cert(const CheckOut *o, int degUsed, NKCert *c) {
  if (o->X.tree) for (int k = 0; k < 3; k++) if (!mid_exact(o->X.lo[k], o->X.hi[k]) || ldexp(o->X.al[k], 64) != floor(ldexp(o->X.al[k], 64)) || ldexp(o->X.be[k], 64) != floor(ldexp(o->X.be[k], 64))) return 0;
  CERT_XEXACT = o->X.tree;
  c->ver = CHECKVER; c->degY = CHECKVER == 3 ? 2 : 1;
  int r = build_cert_raw((const int (*)[3])o->D.G, (const int (*)[3])o->D.Eu, o->D.rhoc, o->D.uc, o->X.al, o->X.be, &LAY[o->DF], (cplx (*)[NU])o->Cc, (cplx (*)[NU][NY1])o->Y, degUsed, c);
  CERT_XEXACT = 0; return r; }
static int build_cert_raw(const int G[3][3], const int Eu[NU][3], const double rhoc[3], const cplx uc_in[NU], const double al[3], const double be[3],
                          const Lay *LF, cplx (*Cc)[NU], cplx (*Y)[NU][NY1], int degUsed, NKCert *c) {
  for (int k = 0; k < 9; k++) c->G[k] = G[k / 3][k % 3];
  for (int j = 0; j < 10; j++) for (int k = 0; k < 3; k++) c->E[3 * j + k] = Eu[j][k];
  for (int k = 0; k < 3; k++) { rnd_mpz(c->rhoC[k], rhoc[k], 64); rnd_mpz(c->xA[k], al[k], 64); rnd_mpz(c->xB[k], be[k], 64); if (!CERT_XEXACT) mpz_add_ui(c->xB[k], c->xB[k], 1UL << 20); }
  for (int j = 0; j < 10; j++) { rnd_mpz(c->ucR[j], creal(uc_in[j]), 64); rnd_mpz(c->ucI[j], cimag(uc_in[j]), 64); }
  cplx uc[10]; double rc[3]; for (int j = 0; j < 10; j++) uc[j] = ldexp(mpz_get_d(c->ucR[j]), -64) + I * ldexp(mpz_get_d(c->ucI[j]), -64);
  for (int k = 0; k < 3; k++) rc[k] = ldexp(mpz_get_d(c->rhoC[k]), -64);
  for (int r = 0; r < 4; r++) { double mx = 0; for (int k = 0; k < ROWTN[r]; k++) { const Term *t = &ROWT[r][k]; cplx v = 1; if (t->mass) v *= rc[t->mass - 1]; for (int q = 0; q < t->nu; q++) v *= uc[t->u[q]]; if (cabs(v) > mx) mx = cabs(v); }
    rnd_mpz(c->lam[r], 1.0 / mx, 64); }
  c->degUsed = degUsed; int nts = degUsed <= 4 ? 35 : 84, ok = 1;
  if (c->ver >= 2) kp_auto(c);
  for (int j = 0; j < 10; j++) for (int part = 0; part < 2; part++) {
    mpz_t cur; mpz_init(cur); unsigned long off = 0;
    for (int k = 0; k < nts; k++) { const int *t = XMON[k]; int dg = t[0] + t[1] + t[2], bw = dg <= 1 ? 96 : 80;
      double v = 0; if (dg <= LF->D) { int idx = LF->idx[t[0]][t[1]][t[2]]; v = part ? cimag(Cc[idx][j]) : creal(Cc[idx][j]); }
      ok &= put_field(cur, &off, v, 64, bw); }
    mpz_set(c->uPolys[2 * j + part], cur); mpz_clear(cur); }
  for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) for (int part = 0; part < 2; part++) {
    mpz_t cur; mpz_init(cur); unsigned long off = 0;
    for (int m = 0; m < (c->degY == 2 ? 10 : 4); m++) ok &= put_field(cur, &off, part ? cimag(Y[a][b][m]) : creal(Y[a][b][m]), 32, 64);
    mpz_set(c->ys[2 * (10 * a + b) + part], cur); mpz_clear(cur); }
  return ok; }
typedef struct { int ok, iters; double maxratio, cpu, ratio0; } TuneOut;
static int tune_exact(NKCert *c, const double *r0, ExactDiag *dg, TuneOut *to, FILE *log) {
  double t0 = cpu_now(); to->ok = 0; to->iters = 0; to->maxratio = 9e9; to->ratio0 = 9e9; XRES_VALID = 0; double prev = 9e99;
  for (int j = 0; j < 10; j++) { rnd_mpz(c->rd[j], r0[j], 64); if (mpz_cmp_ui(c->rd[j], 1) < 0) mpz_set_ui(c->rd[j], 1); }
  mpz_t need, t, lim; mpz_inits(need, t, lim, NULL);
  for (int it = 0; it < 12; it++) {
    for (int j = 0; j < 10; j++) { mpz_sub_ui(c->ell[j], c->rd[j], 1); }
    exact_check(c, dg); to->iters++;
    if (!dg->stage_ok) { if (log) fprintf(log, "  tune iter %d: stage flags failed\n", it); break; }
    double mr = 0; for (int j = 0; j < 10; j++) if (dg->need_over_rd[j] > mr) mr = dg->need_over_rd[j]; to->maxratio = mr; if (it == 0) to->ratio0 = mr;
    if (log) { fprintf(log, "  tune iter %d: max need/rd %.3f:", it, mr); for (int j = 0; j < 10; j++) fprintf(log, " %.3f", dg->need_over_rd[j]); fprintf(log, "\n"); }
    if (mr <= 0.85) {
      for (int j = 0; j < 10; j++) { mpz_ui_pow_ui(lim, 2, S_Q); mpz_sub_ui(lim, lim, 1); mpz_add(need, dg->qRd[j], lim); mpz_tdiv_q_2exp(need, need, S_Q); mpz_add(need, need, dg->y0[j]);
        mpz_sub(t, c->rd[j], need); mpz_tdiv_q_ui(t, t, 4); if (mpz_cmp_ui(t, 1) < 0) mpz_set_ui(t, 1); mpz_add(t, t, need);
        mpz_sub_ui(lim, c->rd[j], 1); if (mpz_cmp(t, lim) > 0) mpz_set(t, lim); mpz_set(c->ell[j], t); }
      to->ok = compare_again(10, (const mpz_t *)c->rd, (const mpz_t *)c->ell, (const mpz_t *)dg->y0, (const mpz_t *)dg->qRd, dg->row_ok); break; }
    for (int j = 0; j < 10; j++) { mpz_ui_pow_ui(lim, 2, S_Q); mpz_sub_ui(lim, lim, 1); mpz_add(need, dg->qRd[j], lim); mpz_tdiv_q_2exp(need, need, S_Q); mpz_add(need, need, dg->y0[j]);
      mpz_mul_ui(t, need, 13); mpz_tdiv_q_ui(t, t, 10); mpz_add_ui(t, t, 1); if (mpz_cmp(t, c->rd[j]) > 0) mpz_set(c->rd[j], t); }
    if ((mr > 50 && it >= 3) || (it >= 3 && mr > 1.05 * prev)) break;
    prev = mr; }
  mpz_clears(need, t, lim, NULL); to->cpu = cpu_now() - t0; return to->ok; }
static void wr_list_l(FILE *f, const long *v, int n) { fputc('[', f); for (int i = 0; i < n; i++) fprintf(f, "%s%ld", i ? ", " : "", v[i]); fputc(']', f); }
static void wr_list_z(FILE *f, mpz_t *v, int n) { fputc('[', f); for (int i = 0; i < n; i++) { if (i) fputs(", ", f); mpz_out_str(f, 10, v[i]); } fputc(']', f); }
static void write_cert_json(FILE *f, const NKCert *c, const char *extra) {
  fprintf(f, "{"); if (extra && *extra) fprintf(f, "%s, ", extra);
  fprintf(f, "\"G\": "); wr_list_l(f, c->G, 9); fprintf(f, ", \"E\": "); wr_list_l(f, c->E, 30);
  fprintf(f, ", \"rhoC\": "); wr_list_z(f, (mpz_t *)c->rhoC, 3); fprintf(f, ", \"ucR\": "); wr_list_z(f, (mpz_t *)c->ucR, 10); fprintf(f, ", \"ucI\": "); wr_list_z(f, (mpz_t *)c->ucI, 10);
  fprintf(f, ", \"xA\": "); wr_list_z(f, (mpz_t *)c->xA, 3); fprintf(f, ", \"xB\": "); wr_list_z(f, (mpz_t *)c->xB, 3); fprintf(f, ", \"lam\": "); wr_list_z(f, (mpz_t *)c->lam, 4);
  fprintf(f, ", \"rd\": "); wr_list_z(f, (mpz_t *)c->rd, 10); fprintf(f, ", \"ell\": "); wr_list_z(f, (mpz_t *)c->ell, 10); fprintf(f, ", \"degUsed\": %d", c->degUsed);
  fprintf(f, ", \"uPolys\": "); wr_list_z(f, (mpz_t *)c->uPolys, 20); fprintf(f, ", \"ys\": "); wr_list_z(f, (mpz_t *)c->ys, 200);
  if (c->ver >= 2) { fprintf(f, ", \"kP\": "); wr_list_l(f, c->kP, 6); }
  if (c->ver == 3) fprintf(f, ", \"degY\": %d, \"check\": \"NKDSharp.V3.checkNK3\"", c->degY); else if (c->ver == 2) fprintf(f, ", \"check\": \"NKDSharp.V2.checkNK2\"");
  fprintf(f, "}\n"); }
static void write_cert_lean(const char *path, const char *mod, const NKCert *c, const char *what) {
  FILE *f = fopen(path, "w"); if (!f) { perror(path); return; }
  int v2 = c->ver >= 2, v3 = c->ver == 3;
  fprintf(f, "import %s\n\nset_option autoImplicit false\n\n/-! # %s (generated): certificate of %s and its kernel check (%s). -/\n\nnamespace %s\n\n", v3 ? "NKDSharp3.CheckV3" : v2 ? "NKDSharp.CheckV2" : "NKDSharp.CheckV1", mod, what, v3 ? "checkNK3, version 3" : v2 ? "checkNK2, version 2" : "checkNK, version 1", mod);
  fprintf(f, "noncomputable def cert : %s where\n  G := ", v3 ? "NKDSharp.V3.NKCert3" : v2 ? "NKDSharp.V2.NKCert2" : "NKDSharp.V1.NKCert"); wr_list_l(f, c->G, 9); fprintf(f, "\n  E := "); wr_list_l(f, c->E, 30);
  fprintf(f, "\n  rhoC := "); wr_list_z(f, (mpz_t *)c->rhoC, 3); fprintf(f, "\n  ucR := "); wr_list_z(f, (mpz_t *)c->ucR, 10); fprintf(f, "\n  ucI := "); wr_list_z(f, (mpz_t *)c->ucI, 10);
  fprintf(f, "\n  xA := "); wr_list_z(f, (mpz_t *)c->xA, 3); fprintf(f, "\n  xB := "); wr_list_z(f, (mpz_t *)c->xB, 3); fprintf(f, "\n  lam := "); wr_list_z(f, (mpz_t *)c->lam, 4);
  fprintf(f, "\n  rd := "); wr_list_z(f, (mpz_t *)c->rd, 10); fprintf(f, "\n  ell := "); wr_list_z(f, (mpz_t *)c->ell, 10); fprintf(f, "\n  degUsed := %d", c->degUsed);
  fprintf(f, "\n  uPolys := "); wr_list_z(f, (mpz_t *)c->uPolys, 20); fprintf(f, "\n  ys := "); wr_list_z(f, (mpz_t *)c->ys, 200);
  if (v2) { fprintf(f, "\n  kP := "); wr_list_l(f, c->kP, 6); }
  if (v3) fprintf(f, "\n  degY := %d", c->degY);
  fprintf(f, "\n\nset_option profiler true in\ntheorem cert_ok : %s cert = true := by decide +kernel\n\nend %s\n\n#print axioms %s.cert_ok\n", v3 ? "NKDSharp.V3.checkNK3" : v2 ? "NKDSharp.V2.checkNK2" : "NKDSharp.V1.checkNK", mod, mod);
  fclose(f); }
static int jzlist(const char *s, const char *key, mpz_t *out, int max) {
  const char *p = jkey(s, key); if (!p) return -1; while (*p == ' ') p++;
  if (*p != '[') { char buf[4096]; int n = 0; while ((*p == '-' || (*p >= '0' && *p <= '9')) && n < 4095) buf[n++] = *p++; buf[n] = 0; if (max > 0) mpz_set_str(out[0], buf, 10); return 1; }
  p++; int n = 0;
  while (*p && *p != ']') { while (*p == ' ' || *p == ',') p++; if (*p == ']') break;
    const char *q = p; while (*q == '-' || (*q >= '0' && *q <= '9')) q++;
    if (q == p) return -2; size_t len = q - p; char *buf = malloc(len + 1); memcpy(buf, p, len); buf[len] = 0; if (n < max) mpz_set_str(out[n], buf, 10); free(buf); n++; p = q; }
  return n; }
static int read_cert_json(const char *line, NKCert *c) {
  mpz_t tmp[30]; for (int i = 0; i < 30; i++) mpz_init(tmp[i]);
  int n = jzlist(line, "G", tmp, 30); if (n != 9) return 0; for (int i = 0; i < 9; i++) c->G[i] = mpz_get_si(tmp[i]);
  n = jzlist(line, "E", tmp, 30); if (n != 30) return 0; for (int i = 0; i < 30; i++) c->E[i] = mpz_get_si(tmp[i]);
  if (jzlist(line, "rhoC", c->rhoC, 3) != 3 || jzlist(line, "ucR", c->ucR, 10) != 10 || jzlist(line, "ucI", c->ucI, 10) != 10 || jzlist(line, "xA", c->xA, 3) != 3 ||
      jzlist(line, "xB", c->xB, 3) != 3 || jzlist(line, "lam", c->lam, 4) != 4 || jzlist(line, "rd", c->rd, 10) != 10 || jzlist(line, "ell", c->ell, 10) != 10 ||
      jzlist(line, "uPolys", c->uPolys, 20) != 20 || jzlist(line, "ys", c->ys, 200) != 200) return 0;
  n = jzlist(line, "degUsed", tmp, 1); if (n != 1) return 0; c->degUsed = (int)mpz_get_si(tmp[0]);
  c->ver = 1; if (strstr(line, "\"kP\"")) { n = jzlist(line, "kP", tmp, 6); if (n != 6) return 0; for (int q = 0; q < 6; q++) c->kP[q] = mpz_get_si(tmp[q]); c->ver = 2; }
  c->degY = 1; if (strstr(line, "\"degY\"")) { n = jzlist(line, "degY", tmp, 1); if (n != 1) return 0; c->degY = (int)mpz_get_si(tmp[0]); c->ver = 3; }
  for (int i = 0; i < 30; i++) mpz_clear(tmp[i]); return 1; }
static void print_diag(FILE *f, const NKCert *c, const ExactDiag *dg) {
  fprintf(f, "exact: stages %s, checkNK %s\n", dg->stage_ok ? "ok" : "FAILED", dg->ok ? "TRUE" : "false");
  if (!dg->stage_ok) return;
  for (int i = 0; i < 10; i++) { fprintf(f, "  i=%d y0 ", i); mpz_out_str(f, 10, dg->y0[i]); fprintf(f, " qRd "); mpz_out_str(f, 10, dg->qRd[i]);
    fprintf(f, " rd "); mpz_out_str(f, 10, c->rd[i]); fprintf(f, " ell "); mpz_out_str(f, 10, c->ell[i]);
    fprintf(f, " | y0 %.3e rd %.3e need/rd %.4f\n", ldexp(mpz_get_d(dg->y0[i]), -64), ldexp(mpz_get_d(c->rd[i]), -64), dg->need_over_rd[i]); } }
static int mode_checkcert(const char *path) {
  FILE *f = fopen(path, "r"); if (!f) { perror(path); return 2; }
  char *buf = NULL; size_t cap = 0; int k = 0, bad = 0;
  while (getline(&buf, &cap, f) > 0) {
    NKCert c; cert_init(&c); if (!read_cert_json(buf, &c)) { fprintf(stderr, "line %d: cannot read certificate\n", k); cert_clear(&c); bad++; k++; continue; }
    ExactDiag dg; diag_init(&dg); double t0 = cpu_now(); XRES_VALID = 0; int ok = exact_check(&c, &dg);
    printf("== line %d: checkNK %s (exact copy, %.2f cpu-s)\n", k, ok ? "TRUE" : "false", cpu_now() - t0); print_diag(stdout, &c, &dg);
    if (!ok) bad++; diag_clear(&dg); cert_clear(&c); k++; }
  free(buf); fclose(f); return bad ? 1 : 0; }
static int mode_testcert(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: testcert TESTBOX.jsonl LINE OUTPREFIX MODNAME [DEGUSED]\n"); return 2; }
  const char *path = argv[2], *outp = argv[4], *mod = argv[5]; int line = atoi(argv[3]), degU = argc > 6 ? atoi(argv[6]) : 6;
  char *L = read_line(path, line); if (!L) { fprintf(stderr, "no line %d\n", line); return 2; }
  double v[64]; Box B; const char *pb = jkey(L, "box");
  jnums(jkey(pb, "w"), v, 2); B.w[0] = v[0]; B.w[1] = v[1]; jnums(jkey(pb, "s"), v, 2); B.s[0] = v[0]; B.s[1] = v[1]; jnums(jkey(pb, "nu"), v, 2); B.n[0] = v[0]; B.n[1] = v[1];
  double orb; jnums(jkey(L, "orbit"), &orb, 1);
  cplx yc[NU]; jnums(jkey(L, "zero_at_centre"), v, 20); for (int j = 0; j < NU; j++) yc[j] = v[2 * j] + I * v[2 * j + 1];
  char rp[4096]; snprintf(rp, sizeof rp, "%s.report.txt", outp); FILE *rep = fopen(rp, "w"); if (!rep) { perror(rp); return 2; }
  CheckOut *o = malloc(sizeof(CheckOut)); CheckOpt op = {degU, 3, NULL, NULL, NULL};
  double t0 = cpu_now(); int r = check_box(yc, &B, &op, o);
  fprintf(rep, "orbit %.0f box w %g-%g s %g-%g nu %g-%g: float check (DF %d, DJ 3): ok %d why '%s' contraction %.4g y0max %.3e rmax %.3e cpu %.3f s\n",
          orb, B.w[0], B.w[1], B.s[0], B.s[1], B.n[0], B.n[1], degU, r, o->why, o->sp, o->y0max, o->rmax, o->cpu);
  fprintf(rep, "E:"); for (int j = 0; j < NU; j++) fprintf(rep, " (%d,%d,%d)", o->D.Eu[j][0], o->D.Eu[j][1], o->D.Eu[j][2]); fprintf(rep, "\nfloat radii:"); for (int j = 0; j < NU; j++) fprintf(rep, " %.3e", o->r[j]); fprintf(rep, "\n");
  if (!o->why[0] || !strcmp(o->why, "contraction")) {
    NKCert c; cert_init(&c); int okb = build_cert(o, degU, &c); fprintf(rep, "certificate fields in range: %s\n", okb ? "yes" : "NO (overflow)");
    ExactDiag dg; diag_init(&dg); TuneOut to; double r0[10]; for (int j = 0; j < 10; j++) r0[j] = o->r[j];
    tune_exact(&c, r0, &dg, &to, rep);
    fprintf(rep, "exact tuning: ok %d iters %d max need/rd %.3f cpu %.2f s\n", to.ok, to.iters, to.maxratio, to.cpu); print_diag(rep, &c, &dg);
    if (to.ok) { char jp[4096], lp[4096], ex[256]; snprintf(jp, sizeof jp, "%s.cert.json", outp); snprintf(lp, sizeof lp, "%s.lean", outp);
      FILE *fj = fopen(jp, "w"); snprintf(ex, sizeof ex, "\"orbit\": %.0f, \"box\": [%.17g, %.17g, %.17g, %.17g, %.17g, %.17g]", orb, B.w[0], B.w[1], B.s[0], B.s[1], B.n[0], B.n[1]);
      write_cert_json(fj, &c, ex); fclose(fj); char what[256]; snprintf(what, sizeof what, "TESTBOX orbit %.0f", orb); write_cert_lean(lp, mod, &c, what);
      fprintf(rep, "wrote %s and %s\n", jp, lp); }
    diag_clear(&dg); cert_clear(&c); }
  fprintf(rep, "total cpu %.2f s\n", cpu_now() - t0); fclose(rep); free(o); free(L); return 0; }
static void sreg_2p80(const Box *b, char *out, size_t n) {
  if (!GDEF || b->tx) { snprintf(out, n, "null"); return; }
  mpz_t z[6], one; mpz_init(one); mpz_ui_pow_ui(one, 2, 80); double v[6] = {b->w[0], b->w[1], b->s[0], b->s[1], b->n[0], b->n[1]};
  size_t p = 0; p += snprintf(out + p, n - p, "[");
  for (int i = 0; i < 6; i++) { mpz_init(z[i]); mpz_set_d(z[i], ldexp(v[i], 80)); if (i < 2) mpz_add(z[i], z[i], one);
    if (ldexp(v[i], 80) != floor(ldexp(v[i], 80))) { p += snprintf(out + p, n - p, "%s\"inexact\"", i ? ", " : ""); mpz_clear(z[i]); continue; }
    char *s = mpz_get_str(NULL, 10, z[i]); p += snprintf(out + p, n - p, "%s%s", i ? ", " : "", s); free(s); mpz_clear(z[i]); }
  snprintf(out + p, n - p, "]"); mpz_clear(one); }
static double M3MIN = 0; static int DROP_P = 0, DROP_FOLD = 0;
static void region_init(void) { const char *e = getenv("NKS_M3MIN"); M3MIN = e ? atof(e) : 0; e = getenv("NKS_DROP_P"); DROP_P = e && atoi(e) > 0; e = getenv("NKS_DROP_FOLD"); DROP_FOLD = e && atoi(e) > 0; }
static int mq_cmp_prod(double k, const double *f, int n) {
  mpq_t p, t; mpq_inits(p, t, NULL); mpq_set_d(p, k); for (int i = 0; i < n; i++) { mpq_set_d(t, f[i]); mpq_mul(p, p, t); }
  mpq_set_ui(t, 1, 1); int r = mpq_cmp(p, t); mpq_clears(p, t, NULL); return r; }
static double box_m3max(const Box *b) { return 1.0 / (b->s[0] * b->s[0] * b->n[0] * b->n[0] * b->w[0]); }
static double fold_w(double x) {
  if (x <= .12) return .271 + (.317 - .271) * (x - .0072) / (.12 - .0072); if (x <= .23) return .317 + (.358 - .317) * (x - .12) / (.23 - .12); return .358; }
static int q_mulpow(mpq_t o, double x, int e) {
  if (x == 0 && e < 0) return 1; mpq_t t; mpq_init(t); mpq_set_d(t, x); for (int i = 0; i < abs(e); i++) { if (e > 0) mpq_mul(o, o, t); else mpq_div(o, o, t); } mpq_clear(t); return 0; }
static int tree_mono(const Box *b, const double *pt, const int c[3], int hi, mpq_t out) {
  int a[3] = {0, 0, 0}, inf = 0; mpq_set_ui(out, 1, 1);
  for (int k = 0; k < 3; k++) { for (int l = 0; l < 3; l++) a[l] += c[k] * GG[k][l]; q_mulpow(out, TRHO[k], c[k]); }
  for (int l = 0; l < 3; l++) if (a[l]) inf |= q_mulpow(out, pt ? pt[l] : b->x[l][(a[l] > 0) == (hi != 0)], a[l]);
  return inf; }
static int tree_cmp_d(const Box *b, const double *pt, const int c[3], int hi, double T) {
  mpq_t v, t; mpq_inits(v, t, NULL); int inf = tree_mono(b, pt, c, hi, v); mpq_set_d(t, T); int r = inf ? 1 : mpq_cmp(v, t); mpq_clears(v, t, NULL); return r; }
static int tree_cmp_q(const Box *b, const double *pt, const int c[3], int hi, unsigned long num, unsigned long den) {
  mpq_t v, t; mpq_inits(v, t, NULL); int inf = tree_mono(b, pt, c, hi, v); mpq_set_ui(t, num, den); mpq_canonicalize(t); int r = inf ? 1 : mpq_cmp(v, t); mpq_clears(v, t, NULL); return r; }
static const int C_M3[3] = {0, 0, 1}, C_P[3] = {1, 1, -1};
static Box TTILE; static int TCONT = -1;
static void tree_root2(Box *B) {
  TTILE = *B; tree_root(B); TCONT = -1; if (!GDEF) return;
  mpq_t a, b; mpq_inits(a, b, NULL); int ok = 1;
  for (int e = 0; e < 2; e++) { int sg = e ? -1 : 1;
    mpq_set_ui(a, 1, 1); q_mulpow(a, B->x[1][e], 6); mpq_set_d(b, TRHO[0]); q_mulpow(b, TTILE.s[e], 2); ok &= sg * mpq_cmp(a, b) <= 0;
    mpq_set_d(a, TRHO[0]); q_mulpow(a, TRHO[1], -1); q_mulpow(a, B->x[2][e], 6); mpq_set_ui(b, 1, 1); q_mulpow(b, TTILE.n[e], 2); ok &= sg * mpq_cmp(a, b) <= 0;
    mpq_set_d(a, TRHO[1]); q_mulpow(a, TRHO[2], -1); q_mulpow(a, B->x[0][e], 6); mpq_set_d(b, TTILE.w[e]); ok &= sg * mpq_cmp(a, b) <= 0; }
  mpq_clears(a, b, NULL); TCONT = ok; }
static void fz64(FILE *f, double v) { double s = ldexp(v, 64); if (s != floor(s)) { fputs("\"inexact\"", f); return; } mpz_t z; mpz_init(z); mpz_set_d(z, s); mpz_out_str(f, 10, z); mpz_clear(z); }
static void fx64(FILE *f, const Box *b) { fputc('[', f); for (int k = 0; k < 3; k++) { fprintf(f, "%s[", k ? ", " : ""); fz64(f, b->x[k][0]); fputs(", ", f); fz64(f, b->x[k][1]); fputc(']', f); } fputc(']', f); }
static FILE *TREEJ = NULL;
static int fold_pt(double m1, double m2, double m3) { double x = m1 / m3, w = m2 / m3; return x >= .0072 && w >= .074 && w <= fold_w(x); }
static const char *region_out(const Box *b) {
  if (b->tx) {
    if (M3MIN > 0 && tree_cmp_d(b, NULL, C_M3, 1, M3MIN) < 0) return "out_m3";
    if (DROP_P && tree_cmp_q(b, NULL, C_P, 0, 13, 25) >= 0 && tree_cmp_q(b, NULL, C_P, 1, 28, 25) <= 0) return "out_P";
    if (DROP_FOLD && GDEF) { double x = b->n[0] * b->n[0] * b->w[0]; if (x >= .0072 && b->w[0] >= .074 && b->w[1] <= fold_w(x)) return "out_fold"; }
    return NULL; }
  if (!GDEF) return NULL;
  if (M3MIN > 0) { double f[5] = {b->s[0], b->s[0], b->n[0], b->n[0], b->w[0]}; if (mq_cmp_prod(M3MIN, f, 5) > 0) return "out_m3"; }
  if (DROP_P) {
    mpq_t L, R, t; mpq_inits(L, R, t, NULL);
    mpq_set_d(L, b->w[0]); mpq_set_ui(t, 25, 1); mpq_mul(L, L, t); mpq_set_d(R, b->s[1]); mpq_mul(R, R, R); mpq_set_ui(t, 13, 1); mpq_mul(R, R, t); int c1 = mpq_cmp(L, R) >= 0;
    mpq_set_d(L, b->w[1]); mpq_set_ui(t, 25, 1); mpq_mul(L, L, t); mpq_set_d(R, b->s[0]); mpq_mul(R, R, R); mpq_set_ui(t, 28, 1); mpq_mul(R, R, t); int c2 = mpq_cmp(L, R) <= 0;
    mpq_clears(L, R, t, NULL); if (c1 && c2) return "out_P"; }
  if (DROP_FOLD) { double x = b->n[0] * b->n[0] * b->w[0]; if (x >= .0072 && b->w[0] >= .074 && b->w[1] <= fold_w(x)) return "out_fold"; }
  return NULL; }
static FILE *EXPORT_FP = NULL;
static void export_box(FILE *f, const char *tag, int id, int dep, const Box *b, const CheckOut *o) {
  char sr[512]; sreg_2p80(b, sr, sizeof sr); const Lay *L = &LAY[o->DF];
  fprintf(f, "{\"tag\": \"%s\", \"node\": %d, \"depth\": %d, \"box\": {\"w\": [%.17g, %.17g], \"s\": [%.17g, %.17g], \"nu\": [%.17g, %.17g]}, \"sReg_2p80\": %s",
          tag, id, dep, b->w[0], b->w[1], b->s[0], b->s[1], b->n[0], b->n[1], sr);
  if (b->tx) { fprintf(f, ", \"x_2p64\": "); fx64(f, b); }
  fprintf(f, ", \"chart\": \"rho_k = rho_c[k] x^G[k]; u_j = u_c[j] x^E[j] eta_j; x_k = alpha_k + beta_k t_k, |t_k| <= 1; u = (d0 d1 d2 d3 R01 R02 R03 R12 R13 R23) of rowsA; x1 <-> w = m2/m3, x2 <-> s = m1^(-1/2), x3 <-> nu = (m1/m2)^(1/2)\"");
  fprintf(f, ", \"G\": [[%d, %d, %d], [%d, %d, %d], [%d, %d, %d]]", o->D.G[0][0], o->D.G[0][1], o->D.G[0][2], o->D.G[1][0], o->D.G[1][1], o->D.G[1][2], o->D.G[2][0], o->D.G[2][1], o->D.G[2][2]);
  fprintf(f, ", \"rho_c\": [%.17g, %.17g, %.17g], \"u_c\": [", o->D.rhoc[0], o->D.rhoc[1], o->D.rhoc[2]);
  for (int j = 0; j < NU; j++) fprintf(f, "%s[%.17g, %.17g]", j ? ", " : "", creal(o->D.uc[j]), cimag(o->D.uc[j]));
  fprintf(f, "], \"E\": ["); for (int j = 0; j < NU; j++) fprintf(f, "%s[%d, %d, %d]", j ? ", " : "", o->D.Eu[j][0], o->D.Eu[j][1], o->D.Eu[j][2]);
  fprintf(f, "], \"alpha\": [%.17g, %.17g, %.17g], \"beta\": [%.17g, %.17g, %.17g], \"DF\": %d, \"DJ\": %d, \"mono\": [", o->X.al[0], o->X.al[1], o->X.al[2], o->X.be[0], o->X.be[1], o->X.be[2], o->DF, o->DJ);
  for (int i = 0; i < L->NM; i++) fprintf(f, "%s[%d, %d, %d]", i ? ", " : "", L->e[i][0], L->e[i][1], L->e[i][2]);
  fprintf(f, "], \"eta_coeff_by_unknown\": [");
  for (int j = 0; j < NU; j++) { fprintf(f, "%s[", j ? ", " : ""); for (int i = 0; i < L->NM; i++) fprintf(f, "%s[%.17g, %.17g]", i ? ", " : "", creal(o->Cc[i][j]), cimag(o->Cc[i][j])); fprintf(f, "]"); }
  fprintf(f, NYU > 4 ? "], \"Y2_mono\": [[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0], [0, 0, 2], [0, 1, 1], [0, 2, 0], [1, 0, 1], [1, 1, 0], [2, 0, 0]], \"Y2_coeff\": [" : "], \"Y1_mono\": [[0, 0, 0], [0, 0, 1], [0, 1, 0], [1, 0, 0]], \"Y1_coeff\": [");
  for (int a = 0; a < NU; a++) { fprintf(f, "%s[", a ? ", " : ""); for (int c = 0; c < NU; c++) { fprintf(f, "%s[", c ? ", " : ""); for (int m = 0; m < NYU; m++) fprintf(f, "%s[%.17g, %.17g]", m ? ", " : "", creal(o->Y[a][c][m]), cimag(o->Y[a][c][m])); fprintf(f, "]"); } fprintf(f, "]"); }
  fprintf(f, "], \"radii\": ["); for (int j = 0; j < NU; j++) fprintf(f, "%s%.6g", j ? ", " : "", o->r[j]);
  fprintf(f, "], \"centre_error\": ["); for (int j = 0; j < NU; j++) fprintf(f, "%s%.6g", j ? ", " : "", o->y0[j]);
  fprintf(f, "], \"contraction\": %.6g, \"status\": \"FLOAT (rules of checkNK V1 lanes)\"}\n", o->sp); fflush(f); }
typedef struct { int boxes, tests, exact_ok, exact_fail, exact_skip, exact_floor, maxdep, nodes, outs, open, tsplit, otrack; double vol, cpu_f, cpu_x, vol_out, vol_open; char why[16];
  double wsp, wy0, wr; char wwhy[24];
  char fwhy[24]; int fdep; double fsp, fy0, fminop, fcond, funode; int fEmax; } TileOut;
static const char *classify(const TileOut *t) {
  if (!t->why[0]) return "-";
  if (t->fminop < 1e-3) return "close_pair";
  if (!strcmp(t->why, "track") || !strcmp(t->fwhy, "track") || !strcmp(t->fwhy, "singular") || t->fcond > 1e9) return "fold_or_close_zeros";
  if (t->fEmax >= 60 || t->funode > 1e9) return "escape";
  if (t->fy0 > 0 && t->fy0 < 1e-12) return "precision";
  return "contraction"; }
#define TSTK 4096
typedef struct { cplx y[NU]; double P[3]; } TStart;
static void tj_box(const char *tag, int id, int par, int dep, const Box *b, const char *st) {
  fprintf(TREEJ, "{\"tag\": \"%s\", \"node\": %d, \"parent\": %d, \"depth\": %d, \"x_2p64\": ", tag, id, par, dep); fx64(TREEJ, b); fprintf(TREEJ, ", \"state\": \"%s\"", st); }
static int reach_push(const char *tag, const TStart *st, int nst, const Box *b0, int id0, int dep0, int par0, int xr, int maxdep,
                      cplx (*sy)[NU], Box *sb, int *sd, int *sid, int *sx, int *spar, int *ns, int *next_id, FILE *ft, TileOut *to) {
  Box wb[64]; int wq[64][4], nw = 1; wb[0] = *b0; wq[0][0] = id0; wq[0][1] = dep0; wq[0][2] = 0; wq[0][3] = par0;
  while (nw > 0) { nw--; Box cb = wb[nw]; int cid = wq[nw][0], cdep = wq[nw][1], lev = wq[nw][2], cpar = wq[nw][3];
    double Q[3]; ctr3(&cb, Q); cplx ye[NU]; int ok = 0;
    for (int k = 0; k < nst && !ok; k++) ok = go_to(st[k].y, st[k].P, Q, ye);
    if (ok) { if (*ns >= TSTK) return 2; memcpy(sy[*ns], ye, sizeof ye); sb[*ns] = cb; sd[*ns] = cdep; sid[*ns] = cid; sx[*ns] = xr; spar[*ns] = cpar; (*ns)++; continue; }
    int a2 = long_axis(&cb);
    if (lev < 3 && cdep < maxdep && (!cb.tx || mid_exact(cb.x[a2][0], cb.x[a2][1])) && nw + 2 <= 64) {
      Box g2[2]; halves(&cb, a2, &g2[0], &g2[1]); double cut2 = cb.tx ? g2[0].x[a2][1] : a2 == 0 ? g2[0].w[1] : a2 == 1 ? g2[0].s[1] : g2[0].n[1]; int c0 = *next_id; *next_id += 2;
      if (ft) fprintf(ft, "%s\t%d\t%d\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\ttrack_split\t-\t-\t-\t-\t%d\t%.17g\t%d\t%d\tno_test\n", tag, cid, cdep, cb.w[0], cb.w[1], cb.s[0], cb.s[1], cb.n[0], cb.n[1], a2, cut2, c0, c0 + 1);
      if (cb.tx && TREEJ) { tj_box(tag, cid, cpar, cdep, &cb, "track_split"); fprintf(TREEJ, ", \"split\": {\"axis\": %d, \"cut_2p64\": ", a2); fz64(TREEJ, cut2);
        fprintf(TREEJ, ", \"children\": [%d, %d], \"test\": null, \"no_test_why\": \"track\"}}\n", c0, c0 + 1); }
      to->tsplit++;
      for (int j = 1; j >= 0; j--) { wb[nw] = g2[j]; wq[nw][0] = c0 + j; wq[nw][1] = cdep + 1; wq[nw][2] = lev + 1; wq[nw][3] = cid; nw++; }
      continue; }
    if (ft) fprintf(ft, "%s\t%d\t%d\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\topen_track\t-\t-\t-\t-\t-\t-\t-\t-\n", tag, cid, cdep, cb.w[0], cb.w[1], cb.s[0], cb.s[1], cb.n[0], cb.n[1]);
    if (cb.tx && TREEJ) { tj_box(tag, cid, cpar, cdep, &cb, "open_track"); fprintf(TREEJ, ", \"fail\": \"track\"}\n"); }
    to->open++; to->otrack++; to->vol_open += ldexp(1.0, -cdep); }
  return 0; }
static void tile_one2(const char *tag, const cplx ys[NU], const double *Ps, const Box *box, int DF, int lim, int maxdep, int want_exact, FILE *fc, FILE *ft, TileOut *to);
static void tile_one(const char *tag, const cplx yc[NU], const Box *box, int DF, int lim, int maxdep, int want_exact,
                     FILE *fc, FILE *ft, TileOut *to) { tile_one2(tag, yc, NULL, box, DF, lim, maxdep, want_exact, fc, ft, to); }
static void tile_one2(const char *tag, const cplx ys[NU], const double *Ps, const Box *box, int DF, int lim, int maxdep, int want_exact,
                      FILE *fc, FILE *ft, TileOut *to) {
  const cplx *yc = ys;
  static cplx sy[TSTK][NU]; static Box sb[TSTK]; static int sd[TSTK], sid[TSTK], sx[TSTK], spar[TSTK], spax[TSTK]; int ns = 0, next_id = 1, exact_off = 0, nstage = 0;
  for (int q = 0; q < TSTK; q++) spax[q] = -1;
  memset(to, 0, sizeof *to); Box root = *box; cplx y0[NU]; memcpy(y0, yc, sizeof y0);
  if (!TREE && !root.tx && (root.w[0] <= 0 || root.s[0] <= 0 || root.n[0] <= 0)) { strcpy(to->why, "end0_needs_tree"); return; }
  TStart rst; int root_lost = 0;
  if (TREE && !root.tx) { double C0[3], C1[3]; if (Ps) memcpy(C0, Ps, sizeof C0); else ctr3(&root, C0); tree_root2(&root); ctr3(&root, C1);
    if (!go_to(yc, C0, C1, y0)) { root_lost = 1; memcpy(rst.y, yc, sizeof rst.y); memcpy(rst.P, C0, sizeof rst.P); } }
  else if (Ps) { double C1[3]; ctr3(&root, C1); if (!go_to(yc, Ps, C1, y0)) { root_lost = 1; memcpy(rst.y, yc, sizeof rst.y); memcpy(rst.P, Ps, sizeof rst.P); } }
  if (root.tx && TREEJ) {
    fprintf(TREEJ, "{\"tag\": \"%s\", \"chart\": {\"G\": [[%d, %d, %d], [%d, %d, %d], [%d, %d, %d]], \"rhoC_2p64\": [", tag, GG[0][0], GG[0][1], GG[0][2], GG[1][0], GG[1][1], GG[1][2], GG[2][0], GG[2][1], GG[2][2]);
    for (int k = 0; k < 3; k++) { if (k) fputs(", ", TREEJ); fz64(TREEJ, TRHO[k]); }
    fprintf(TREEJ, "], \"rho_c\": [%.17g, %.17g, %.17g], \"root_x_2p64\": ", TRHO[0], TRHO[1], TRHO[2]); fx64(TREEJ, &root);
    fprintf(TREEJ, ", \"tile\": {\"w\": [%.17g, %.17g], \"s\": [%.17g, %.17g], \"nu\": [%.17g, %.17g]}, \"root_contains_tile\": %d", TTILE.w[0], TTILE.w[1], TTILE.s[0], TTILE.s[1], TTILE.n[0], TTILE.n[1], TCONT);
    fprintf(TREEJ, ", \"region\": {\"M3MIN\": %.17g, \"DROP_P\": %d, \"DROP_FOLD\": %d}, \"pseudo_centre\": [%.17g, %.17g, %.17g]", M3MIN, DROP_P, DROP_FOLD, TWC, TSC, TAC);
    fprintf(TREEJ, ", \"rule\": \"m_k = (rhoC_k / 2^64) prod_l x_l^G[k][l]; a box = the product of x_l in [lo_l, hi_l] (integers / 2^64); halving at the exact midpoint of one axis; per leaf (certificate): xA = (lo + hi) / 2, xB = (hi - lo) / 2, u_j = u_c[j] x^E[j] eta_j\"}}\n"); fflush(TREEJ); }
  if (!root_lost) { memcpy(sy[0], y0, sizeof(cplx[NU])); sb[0] = root; sd[0] = 0; sid[0] = 0; sx[0] = 0; spar[0] = -1; ns = 1; }
  else { ns = 0; reach_push(tag, &rst, 1, &root, 0, 0, -1, 0, maxdep, sy, sb, sd, sid, sx, spar, &ns, &next_id, ft, to); memcpy(y0, yc, sizeof y0); }
  if (!TNUL_KEEP) { TNUL_SET = 0; if (root.tx) { for (int j = 0; j < NU; j++) TNUL[j] = cabs(y0[j]) < 1e-12; TNUL_SET = 1; } }
  const int XRETRY = getenv("NKS_XRETRY") ? atoi(getenv("NKS_XRETRY")) : 2;
  CheckOut *o = malloc(sizeof(CheckOut)); CheckOpt opt = {DF, 3, NULL, NULL, NULL};
  while (ns > 0) {
    if (to->boxes + ns > lim || to->tests >= 16 * lim) { strcpy(to->why, "limit"); break; }
    ns--; cplx y[NU]; memcpy(y, sy[ns], sizeof y); Box b = sb[ns]; int dep = sd[ns], id = sid[ns], xr = sx[ns], xr_child = xr, par = spar[ns], pax = spax[ns]; spax[ns] = -1;
    int forced = dep < FORCE_SPLIT;
#define TJ_NODE(ST) do { if (b.tx && TREEJ) { fprintf(TREEJ, "{\"tag\": \"%s\", \"node\": %d, \"parent\": %d, \"depth\": %d, \"x_2p64\": ", tag, id, par, dep); fx64(TREEJ, &b); fprintf(TREEJ, ", \"state\": \"%s\"", ST); } } while (0)
#define TJ_END() do { if (b.tx && TREEJ) fprintf(TREEJ, "}\n"); } while (0)
    { const char *ro = region_out(&b);
      if (ro) { TJ_NODE(ro); TJ_END();
        if (ft) fprintf(ft, "%s\t%d\t%d\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%s\t-\t-\t-\t-\tout\t-\t-\t-\n", tag, id, dep, b.w[0], b.w[1], b.s[0], b.s[1], b.n[0], b.n[1], ro);
        to->outs++; to->vol_out += ldexp(1.0, -dep); if (to->tests == 0) snprintf(to->wwhy, sizeof to->wwhy, "%s", ro); continue; } }
    double t0 = cpu_now(); int r = check_box(y, &b, &opt, o); to->tests++; to->cpu_f += cpu_now() - t0; to->nodes++;
    if (to->tests == 1) { to->wsp = o->sp; to->wy0 = o->y0max; to->wr = o->rmax; snprintf(to->wwhy, sizeof to->wwhy, "%s", r ? "-" : o->why); }
    const char *st = r ? "float_ok" : o->why; int passed = r;
    if (forced) { st = "forced_split"; passed = 0; }
    if (r && want_exact && exact_off && !forced) { st = "float_ok_noexact"; to->exact_skip++; }
    if (r && want_exact && !exact_off && !forced) {
      double t1 = cpu_now(); NKCert c; cert_init(&c); int okb = build_cert(o, DF, &c); ExactDiag dg; diag_init(&dg); TuneOut tu; tu.ok = 0; tu.ratio0 = 0;
      if (okb) tune_exact(&c, o->r, &dg, &tu, getenv("NKS_TUNELOG") ? stderr : NULL);
      if (getenv("NKS_TUNELOG")) { fprintf(stderr, "%s node %d: exact %s\n", tag, id, tu.ok ? "TRUE" : "false"); print_diag(stderr, &c, &dg); }
      to->cpu_x += cpu_now() - t1;
      int stage_here = okb && !tu.ok && !dg.stage_ok;
      if (stage_here) { to->exact_floor = 1; nstage++; if (EXACTOFF_TREE || nstage >= 64) exact_off = 1; }
      else if (okb && !tu.ok && xr >= XRETRY) { to->exact_floor = to->exact_floor ? to->exact_floor : 2; }
      if (okb && tu.ok) { to->exact_ok++; st = "exact_ok";
        if (fc && !XNORM_O) { char ex[1024], sr[512]; sreg_2p80(&b, sr, sizeof sr);
          snprintf(ex, sizeof ex, "\"tag\": \"%s\", \"node\": %d, \"depth\": %d, \"box\": [%.17g, %.17g, %.17g, %.17g, %.17g, %.17g], \"sReg_2p80\": %s, \"tree_chart\": %d, \"float_contraction\": %.4g, \"exact_need_over_rd\": %.4f",
                   tag, id, dep, b.w[0], b.w[1], b.s[0], b.s[1], b.n[0], b.n[1], sr, b.tx, o->sp, tu.maxratio); write_cert_json(fc, &c, ex); fflush(fc); } }
      else if (stage_here || exact_off) { to->exact_fail++; passed = 1; st = "float_ok_floor"; }
      else if (okb && xr >= XRETRY) { to->exact_fail++; passed = 1; st = "float_ok_noexact_branch"; }
      else { to->exact_fail++; passed = 0; st = okb ? "exact_fail" : "field_overflow"; xr_child = xr + 1; }
      diag_clear(&dg); cert_clear(&c); }
    if (ft) fprintf(ft, "%s\t%d\t%d\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%.17g\t%s\t%.4g\t%.3g\t%.3g\t%.3f", tag, id, dep, b.w[0], b.w[1], b.s[0], b.s[1], b.n[0], b.n[1], st, o->sp, o->y0max, o->rmax, o->cpu);
    if (passed) { if (ft) fprintf(ft, "\t-\t-\t-\t-\n"); to->boxes++; to->vol += ldexp(1.0, -dep); if (dep > to->maxdep) to->maxdep = dep;
      TJ_NODE(st); if (b.tx && TREEJ) fprintf(TREEJ, ", \"cert\": %d", !strcmp(st, "exact_ok") && !XNORM_O); TJ_END();
      if (EXPORT_FP) export_box(EXPORT_FP, tag, id, dep, &b, o); continue; }
    snprintf(to->fwhy, sizeof to->fwhy, "%s", st); to->fdep = dep; to->fsp = o->sp; to->fy0 = o->y0max; to->fminop = o->minop; to->fcond = o->condmax; to->funode = o->unode;
    to->fEmax = 0; for (int j = 0; j < NU; j++) for (int kk = 0; kk < 3; kk++) if (abs(o->E[j][kk]) > to->fEmax) to->fEmax = abs(o->E[j][kk]);
    int ax = o->ax;
    if (forced) { double sk[3]; curv_axes(o, sk); if (sk[0] + sk[1] + sk[2] > 0) { int bk = -1; for (int k = 0; k < 3; k++) if (k != pax && (bk < 0 || sk[k] > sk[bk])) bk = k; ax = bk; } else ax = long_axis(&b); }
    if (dep >= maxdep || (b.tx && !mid_exact(b.x[ax][0], b.x[ax][1]))) { const char *ow = dep >= maxdep ? "open_depth" : "open_grid";
      if (ft) fprintf(ft, "\t%s\t-\t-\t-\n", ow); to->open++; to->vol_open += ldexp(1.0, -dep);
      TJ_NODE(ow); if (b.tx && TREEJ) fprintf(TREEJ, ", \"fail\": \"%s\"", st); TJ_END(); continue; }
    double C[3]; ctr3(&b, C); Box h2[2]; halves(&b, ax, &h2[0], &h2[1]); int lost = 0; cplx ytp[NU]; double Ptp[3]; int gtp = 0;
    double cut = b.tx ? h2[0].x[ax][1] : ax == 0 ? h2[0].w[1] : ax == 1 ? h2[0].s[1] : h2[0].n[1];
    if (b.tx) {
      int need = !region_out(&h2[0]) && !region_out(&h2[1]); const char *nwhy = need ? "no_face_point_in_region" : "child_out"; double xt[3] = {0, 0, 0};
      if (need) { need = 0; double fr[5] = {.5, .25, 1. / 16, 1. / 64, 1. / 1024};
        for (int q = 0; q < 5 && !need; q++) { int inside = 1;
          for (int l = 0; l < 3; l++) { double lo = b.x[l][0], hi = b.x[l][1]; if (l == ax) { xt[l] = cut; continue; }
            int g = GG[2][l]; xt[l] = g < 0 ? lo + fr[q] * (hi - lo) : g > 0 ? hi - fr[q] * (hi - lo) : .5 * (lo + hi); if (!(xt[l] > lo && xt[l] < hi)) inside = 0; }
          if (!inside) continue;
          if (M3MIN > 0 && tree_cmp_d(NULL, xt, C_M3, 0, M3MIN) < 0) continue;
          if (DROP_P && tree_cmp_q(NULL, xt, C_P, 0, 13, 25) >= 0 && tree_cmp_q(NULL, xt, C_P, 0, 28, 25) <= 0) continue;
          if (DROP_FOLD && GDEF) { double ps, pn, pw; phys_from_x(xt, &ps, &pn, &pw); double m1 = 1 / (ps * ps), m2 = m1 / (pn * pn), m3 = m2 / pw; if (fold_pt(m1, m2, m3)) continue; }
          need = 1; } }
      double P[3] = {0, 0, 0}; cplx yt[NU]; int gt = 0;
      if (need) { phys_from_x(xt, &P[0], &P[1], &P[2]); gt = go_to(y, C, P, yt); if (gt) { memcpy(ytp, yt, sizeof ytp); memcpy(Ptp, P, sizeof Ptp); gtp = 1; } }
      if (ft) { fprintf(ft, "\t%d\t%.17g\t%d\t%d", ax, cut, next_id, next_id + 1);
        if (need) { fprintf(ft, "\t%.17g\t%.17g\t%.17g\t%d", P[2], P[0], P[1], gt); for (int j = 0; j < NU; j++) { cplx u = j == 3 ? yt[3] * P[2] : yt[j]; fprintf(ft, "\t%.17g\t%.17g", gt ? creal(u) : 0.0, gt ? cimag(u) : 0.0); } fprintf(ft, "\n"); }
        else fprintf(ft, "\tno_test\n"); }
      TJ_NODE(st);
      if (TREEJ) { fprintf(TREEJ, ", \"split\": {\"axis\": %d, \"cut_2p64\": ", ax); fz64(TREEJ, cut); fprintf(TREEJ, ", \"children\": [%d, %d]", next_id, next_id + 1);
        if (need) { double m1 = 1 / (P[0] * P[0]), m2 = m1 / (P[1] * P[1]), m3 = m2 / P[2];
          fprintf(TREEJ, ", \"test\": {\"x_2p64\": ["); for (int l = 0; l < 3; l++) { if (l) fputs(", ", TREEJ); fz64(TREEJ, xt[l]); }
          fprintf(TREEJ, "], \"m_float\": [%.17g, %.17g, %.17g], \"zero_ok\": %d, \"u\": [", m1, m2, m3, gt);
          for (int j = 0; j < NU; j++) { cplx u = j == 3 ? yt[3] * P[2] : yt[j]; fprintf(TREEJ, "%s[%.17g, %.17g]", j ? ", " : "", gt ? creal(u) : 0.0, gt ? cimag(u) : 0.0); } fprintf(TREEJ, "]}"); }
        else fprintf(TREEJ, ", \"test\": null, \"no_test_why\": \"%s\"", nwhy);
        fprintf(TREEJ, "}"); }
      TJ_END(); }
    else if (ft) {
      int need = !region_out(&h2[0]) && !region_out(&h2[1]); double ws = 0, ss = 0, nsv = 0;
      if (need) { need = 0; double fr[5] = {.5, .25, 1. / 16, 1. / 64, 1. / 1024};
        for (int q = 0; q < 5 && !need; q++) { ws = ax == 0 ? cut : b.w[0] + fr[q] * (b.w[1] - b.w[0]); ss = ax == 1 ? cut : b.s[0] + fr[q] * (b.s[1] - b.s[0]);
          nsv = ax == 2 ? cut : b.n[0] + fr[q] * (b.n[1] - b.n[0]);
          if (M3MIN <= 0 || !GDEF || 1.0 / (ss * ss * nsv * nsv * ws) >= M3MIN) need = 1; } }
      if (need) { double P[3]; pseudo_phys(ws, ss, nsv, &P[0], &P[1], &P[2]); cplx yt[NU]; int gt = go_to(y, C, P, yt); if (gt) { memcpy(ytp, yt, sizeof ytp); memcpy(Ptp, P, sizeof Ptp); gtp = 1; }
        fprintf(ft, "\t%d\t%.17g\t%d\t%d\t%.17g\t%.17g\t%.17g\t%d", ax, cut, next_id, next_id + 1, P[2], P[0], P[1], gt);
        for (int j = 0; j < NU; j++) { cplx u = j == 3 ? yt[3] * P[2] : yt[j]; fprintf(ft, "\t%.17g\t%.17g", gt ? creal(u) : 0.0, gt ? cimag(u) : 0.0); } fprintf(ft, "\n"); }
      else fprintf(ft, "\t%d\t%.17g\t%d\t%d\tno_test\n", ax, cut, next_id, next_id + 1); }
    { TStart st[2]; int nst = 1; memcpy(st[0].y, y, sizeof st[0].y); memcpy(st[0].P, C, sizeof st[0].P);
      if (gtp) { memcpy(st[1].y, ytp, sizeof st[1].y); memcpy(st[1].P, Ptp, sizeof st[1].P); nst = 2; }
      int c0 = next_id; next_id += 2; int ns0 = ns;
      for (int k = 0; k < 2 && !lost; k++) lost = reach_push(tag, st, nst, &h2[k], c0 + k, dep + 1, id, xr_child, maxdep, sy, sb, sd, sid, sx, spar, &ns, &next_id, ft, to);
      for (int q = ns0; q < ns; q++) spax[q] = ax; }
    if (lost) { strcpy(to->why, "stack"); break; } }
  if (!to->why[0] && to->open > 0) strcpy(to->why, "open");
  if (ft) fflush(ft); if (TREEJ) fflush(TREEJ); if (!TNUL_KEEP) TNUL_SET = 0;
#undef TJ_NODE
#undef TJ_END
  free(o); }
static int mode_boxes(int argc, char **argv) {
  if (argc < 10) { fprintf(stderr, "usage: boxes FILE.jsonl OUTPREFIX FIRST LAST DF LIMIT MAXDEPTH EXACT\n"); return 2; }
  const char *path = argv[2], *outp = argv[3]; int first = atoi(argv[4]), last = atoi(argv[5]), DF = atoi(argv[6]), lim = atoi(argv[7]), mdep = atoi(argv[8]), ex = atoi(argv[9]);
  char p1[4096], p2[4096], p3[4096]; snprintf(p1, sizeof p1, "%s.summary.tsv", outp); snprintf(p2, sizeof p2, "%s.certs.jsonl", outp); snprintf(p3, sizeof p3, "%s.tree.tsv", outp);
  FILE *fs = fopen(p1, "w"), *fc = ex ? fopen(p2, "w") : NULL, *ft = fopen(p3, "w"); if (!fs || !ft || (ex && !fc)) { perror(outp); return 2; }
  fprintf(fs, "#line\ttest\tcls\torbit\towner_tubes\tumax\tstate\tboxes\ttests\texact_ok\texact_fail\tmaxdepth\tvol\tcpu_float\tcpu_exact\tcpu_total\tclass\tfail_why\tmin_1pP\tmax_cond\tmax_u_nodes\n");
  fprintf(ft, "#tag\tnode\tdepth\tw1\tw2\ts1\ts2\tn1\tn2\tstate\tcontraction\ty0max\trmax\tcpu_check\tsplit_axis\tcut\tchild1\tchild2\ttestpoint_w\ttestpoint_s\ttestpoint_nu\ttestpoint_ok\ttestpoint_u(d0 d1 d2 d3 R01 R02 R03 R12 R13 R23; re im)\n");
  FILE *f = fopen(path, "r"); if (!f) { perror(path); return 2; }
  if (TREE) { char p4[4096]; snprintf(p4, sizeof p4, "%s.trees.jsonl", outp); TREEJ = fopen(p4, "w"); if (!TREEJ) { perror(p4); return 2; } }
  char *buf = NULL; size_t cap = 0; int k = 0;
  while (getline(&buf, &cap, f) > 0) {
    if (k < first) { k++; continue; } if (k > last) break;
    double v[64], test = -1, orb = -1, tubes = -1; Box B; memset(&B, 0, sizeof B); const char *pb = jkey(buf, "box");
    jnums(jkey(pb, "w"), v, 2); B.w[0] = v[0]; B.w[1] = v[1]; jnums(jkey(pb, "s"), v, 2); B.s[0] = v[0]; B.s[1] = v[1]; jnums(jkey(pb, "nu"), v, 2); B.n[0] = v[0]; B.n[1] = v[1];
    if (jkey(buf, "test")) jnums(jkey(buf, "test"), &test, 1); if (jkey(buf, "orbit")) jnums(jkey(buf, "orbit"), &orb, 1);
    const char *fcj = jkey(buf, "float_check"); if (fcj && jkey(fcj, "tubes")) jnums(jkey(fcj, "tubes"), &tubes, 1);
    char cls[32] = "-"; const char *pc = jkey(buf, "cls"); if (pc) { while (*pc == ' ' || *pc == '"') pc++; int n = 0; while (pc[n] && pc[n] != '"' && n < 31) { cls[n] = pc[n]; n++; } cls[n] = 0; }
    cplx yc[NU]; jnums(jkey(buf, "zero_at_centre"), v, 20); for (int j = 0; j < NU; j++) yc[j] = v[2 * j] + I * v[2 * j + 1];
    double C[3]; ctr3(&B, C); double um = 0; for (int j = 0; j < NU; j++) { double a = cabs(j == 3 ? yc[3] * C[2] : yc[j]); if (a > um) um = a; }
    char tag[64]; snprintf(tag, sizeof tag, "L%d", k); double t0 = cpu_now(); TileOut to; tile_one(tag, yc, &B, DF, lim, mdep, ex, fc, ft, &to);
    fprintf(fs, "%d\t%.0f\t%s\t%.0f\t%.0f\t%.4g\t%s\t%d\t%d\t%d\t%d\t%d\t%.4f\t%.3f\t%.3f\t%.3f\t%s\t%s\t%.3g\t%.3g\t%.3g\n", k, test, cls, orb, tubes, um, to.why[0] ? to.why : "ok", to.boxes, to.tests,
            to.exact_ok, to.exact_fail, to.maxdep, to.vol, to.cpu_f, to.cpu_x, cpu_now() - t0, classify(&to), to.why[0] ? to.fwhy : "-", to.fminop, to.fcond, to.funode);
    fflush(fs); k++; }
  free(buf); fclose(f); fclose(fs); if (fc) fclose(fc); fclose(ft); if (TREEJ) { fclose(TREEJ); TREEJ = NULL; } return 0; }
static int mode_seedsx(int argc, char **argv) {
  if (argc < 16) { fprintf(stderr, "usage: seedsx SEEDS.jsonl OUTPREFIX w1 w2 s1 s2 n1 n2 DF LIMIT MAXDEPTH EXACT FIRST LAST\n"); return 2; }
  const char *sp = argv[2], *outp = argv[3]; Box B = {{atof(argv[4]), atof(argv[5])}, {atof(argv[6]), atof(argv[7])}, {atof(argv[8]), atof(argv[9])}};
  int DF = atoi(argv[10]), lim = atoi(argv[11]), mdep = atoi(argv[12]), ex = atoi(argv[13]), first = atoi(argv[14]), last = atoi(argv[15]);
  char p1[4096], p2[4096], p3[4096]; snprintf(p1, sizeof p1, "%s.summary.tsv", outp); snprintf(p2, sizeof p2, "%s.certs.jsonl", outp); snprintf(p3, sizeof p3, "%s.tree.tsv", outp);
  FILE *fs = fopen(p1, "w"), *fc = ex ? fopen(p2, "w") : NULL, *ft = fopen(p3, "w"); if (!fs || !ft || (ex && !fc)) { perror(outp); return 2; }
  fprintf(fs, "#line\torbit\tumax_box\tstate\tboxes\ttests\texact_ok\texact_fail\tmaxdepth\tvol\tcpu_float\tcpu_exact\tcpu_total\tclass\tfail_why\tfail_depth\tfail_contr\tfail_y0\tmin_1pP\tmax_cond\tmax_u_nodes\tE_max\texact_floor\tout_leaves\topen_leaves\tvol_out\tvol_open\ttrack_splits\topen_track\n");
  fprintf(ft, "#tag\tnode\tdepth\tw1\tw2\ts1\ts2\tn1\tn2\tstate\tcontraction\ty0max\trmax\tcpu_check\tsplit_axis\tcut\tchild1\tchild2\ttestpoint_w\ttestpoint_s\ttestpoint_nu\ttestpoint_ok\ttestpoint_u(d0 d1 d2 d3 R01 R02 R03 R12 R13 R23; re im)\n");
  FILE *f = fopen(sp, "r"); if (!f) { perror(sp); return 2; }
  if (TREE) { char p4[4096]; snprintf(p4, sizeof p4, "%s.trees.jsonl", outp); TREEJ = fopen(p4, "w"); if (!TREEJ) { perror(p4); return 2; } tree_root2(&B); }
  char *buf = NULL; size_t cap = 0; int k = 0; double C[3]; ctr3(&B, C);
  while (getline(&buf, &cap, f) > 0) {
    if (k < first) { k++; continue; } if (k > last) break;
    double v[32], s, mb, t, orb = -1; jnums(jkey(buf, "z"), v, 20); jnums(jkey(buf, "s"), &s, 1); jnums(jkey(buf, "mb"), &mb, 1); jnums(jkey(buf, "t"), &t, 1);
    if (jkey(buf, "orbit")) jnums(jkey(buf, "orbit"), &orb, 1);
    double t0 = cpu_now(); cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1];
    double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {s, sqrt(a0), mb * t};
    const char *bad = NULL; cplx yc[NU];
    int fromA = 0; if (!newt(y, A[0], A[1] * A[1], A[2], 12)) bad = "seed"; else if (!go_to(y, A, C, yc)) { fromA = 1; memcpy(yc, y, sizeof yc); }
    if (bad) { fprintf(fs, "%d\t%.0f\t0\t%s\t0\t0\t0\t0\t0\t0\t0\t0\t%.3f\t%s\t-\t0\t0\t0\t0\t0\t0\t0\n", k, orb, bad, cpu_now() - t0, bad); fflush(fs); k++; continue; }
    double um = 0; for (int j = 0; j < NU; j++) { double a = cabs(j == 3 ? yc[3] * C[2] : yc[j]); if (a > um) um = a; }
    char tag[64]; if (orb >= 0) snprintf(tag, sizeof tag, "o%.0f", orb); else snprintf(tag, sizeof tag, "L%d", k);
    TileOut to; if (fromA) tile_one2(tag, y, A, &B, DF, lim, mdep, ex, fc, ft, &to); else tile_one(tag, yc, &B, DF, lim, mdep, ex, fc, ft, &to);
    fprintf(fs, "%d\t%.0f\t%.4g\t%s\t%d\t%d\t%d\t%d\t%d\t%.4f\t%.3f\t%.3f\t%.3f\t%s\t%s\t%d\t%.3g\t%.3g\t%.3g\t%.3g\t%.3g\t%d\t%d\t%d\t%d\t%.4f\t%.4f\t%d\t%d\n", k, orb, um, to.why[0] ? to.why : "ok", to.boxes, to.tests,
            to.exact_ok, to.exact_fail, to.maxdep, to.vol, to.cpu_f, to.cpu_x, cpu_now() - t0, classify(&to), to.why[0] ? to.fwhy : "-", to.fdep, to.fsp, to.fy0, to.fminop, to.fcond, to.funode, to.fEmax, to.exact_floor,
            to.outs, to.open, to.vol_out, to.vol_open, to.tsplit, to.otrack);
    fflush(fs); k++; }
  free(buf); fclose(f); fclose(fs); if (fc) fclose(fc); fclose(ft); if (TREEJ) { fclose(TREEJ); TREEJ = NULL; } return 0; }
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: nks_emit_v2 testcert ... | checkcert CERT.json | boxes ... | seedsx ... | testbox FILE LINE | seeds ...\n"); return 2; }
  init_all(); exact_init();
  { const char *sv = getenv("NKS_SAFE"); SAFE = sv && atoi(sv) > 0; }
  { const char *cv = getenv("NKS_CAREFUL"); CAREFUL = cv && atoi(cv) > 0; }
  region_init();
  { const char *tv = getenv("NKS_TREE"); TREE = tv && atoi(tv) > 0; }
  { const char *ev = getenv("NKS_ETRIM"); ETRIM = !ev || atoi(ev) > 0; }
  { const char *ev = getenv("NKS_ENDEXP"); ENDEXP = !ev || atoi(ev) > 0; endexp_atexit(); }
  { const char *cv = getenv("NKS_CHECK"); CHECKVER = cv && atoi(cv) == 3 ? 3 : cv && atoi(cv) == 2 ? 2 : 1; NYU = CHECKVER == 3 ? 10 : 4; }
  { const char *xv = getenv("NKS_EXACTOFF_TREE"); EXACTOFF_TREE = xv && atoi(xv) > 0; }
  { const char *hv = getenv("NKS_HALVE"); FORCE_SPLIT = hv ? atoi(hv) : 0; if (FORCE_SPLIT < 0) FORCE_SPLIT = 0; if (FORCE_SPLIT > 3) FORCE_SPLIT = 3; }
  { const char *xv = getenv("NKS_XNORM_O"); XNORM_O = xv && atoi(xv) > 0; if (XNORM_O) fprintf(stderr, "NKS_XNORM_O=1: V2 PLANNING run (O cancelled, not checkNK V1): exact_ok counts boxes a V2 would accept; no certificates written\n"); }
  if (!strcmp(argv[1], "boxes")) return mode_boxes(argc, argv);
  if (!strcmp(argv[1], "seedsx")) return mode_seedsx(argc, argv);
  if (!strcmp(argv[1], "testcert")) return mode_testcert(argc, argv);
  if (!strcmp(argv[1], "checkcert") && argc >= 3) return mode_checkcert(argv[2]);
  if (!strcmp(argv[1], "testbox") && argc >= 4) return mode_testbox(argv[2], atoi(argv[3]));
  if (!strcmp(argv[1], "seeds")) return mode_seeds(argc, argv);
  fprintf(stderr, "unknown mode\n"); return 2; }
#undef main
static void rows_pt_F(const RowData *D, const cplx e[NU], const double xv[3], cplx F[NU]) {
  #define XP(n) (pow(xv[0], (n)[0]) * pow(xv[1], (n)[1]) * pow(xv[2], (n)[2]))
  for (int q = 0; q < 6; q++) { int i = D->pi[q], j = D->pj[q], r = D->pr[q], nm[3], mm[3], nM[3], mM[3];
    for (int k = 0; k < 3; k++) { nm[k] = D->nP[q][k] - D->m[q][k]; mm[k] = -D->m[q][k]; nM[k] = D->n[q][k] - D->M[q][k]; mM[k] = -D->M[q][k]; }
    cplx a = D->cP[q] * XP(nm), O = XP(mm) + a * (e[i] * e[j]), b = D->cR3[q] * XP(nM);
    F[1 + q] = b * e[r] * e[r] * e[r] * O * O - XP(mM); }
  for (int rr = 0; rr < 4; rr++) { int row = ROWOF[rr]; cplx s = 0;
    for (int t = 0; t < D->nt[rr]; t++) { cplx x = D->c[rr][t] * XP(D->nx[rr][t]) * e[D->ui[rr][t]]; if (D->uq[rr][t] >= 0) x *= e[D->uq[rr][t]]; s += x; }
    F[row] = s; }
  #undef XP
}
static int dlog_at(const cplx y[NU], double s, double a, double w, double L[NU][3]) {
  double h = 1e-5; cplx F0[NU], J[NU][NU]; FJ(y, s, a, w, F0, J);
  for (int k = 0; k < 3; k++) { cplx f[2][NU];
    for (int sg = 0; sg < 2; sg++) { double x[3] = {1, 1, 1}; x[k] += sg == 0 ? h : -h; FJ(y, s * pow(x[1], 3), a * pow(x[2], 6), w * pow(x[0], 6), f[sg], NULL); }
    cplx A[NU][NU], b[NU]; memcpy(A, J, sizeof A); for (int i = 0; i < NU; i++) b[i] = -(f[0][i] - f[1][i]) / (2 * h);
    if (!csolve(NU, A, b, 1)) return 0;
    for (int i = 0; i < NU; i++) L[i][k] = cabs(y[i]) < 1e-12 ? 0 : creal(b[i] / y[i]); }
  return 1; }
typedef struct { int ok; double minop, cond, unode, etalog, dEcorner, fitloss, fr_model, fpt_max; int Emax; } Diag;
static unsigned long long rng_state = 88172645463325252ULL;
static double urand(void) { rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17; return (rng_state >> 11) * (1.0 / 9007199254740992.0); }
static int diag_box(const cplx yc[NU], const Box *B, int DF, Diag *dg) {
  memset(dg, 0, sizeof *dg); CheckOut *o = malloc(sizeof(CheckOut)); CheckOpt op = {DF, 3, NULL, NULL, NULL};
  check_box(yc, B, &op, o); dg->ok = o->ok; dg->minop = o->minop; dg->cond = o->condmax; dg->unode = o->unode;
  for (int j = 0; j < NU; j++) for (int k = 0; k < 3; k++) if (abs(o->E[j][k]) > dg->Emax) dg->Emax = abs(o->E[j][k]);
  if (!strcmp(o->why, "track")) { free(o); dg->etalog = -1; return 0; }
  static cplx Us[NG][NU]; to_nodes(yc, B, Us); const XG *X = &o->X;
  for (int g = 0; g < NG; g++) for (int j = 0; j < NU; j++) { if (cabs(yc[j]) < 1e-12) continue;
    double xv = 1; for (int k = 0; k < 3; k++) xv *= pow(X->al[k] + X->be[k] * GX[g][k], (double)o->E[j][k]);
    double v = fabs(log(cabs(Us[g][j] / (o->sc[j] * xv)))); if (v > dg->etalog) dg->etalog = v; }
  double Lc[NU][3]; double C[3]; ctr3(B, C); dlog_at(yc, C[0], C[1] * C[1], C[2], Lc);
  for (int cn = 0; cn < 8; cn++) { double Xc[3] = {cn & 1 ? 1 : -1, cn & 2 ? 1 : -1, cn & 4 ? 1 : -1}, P[3]; geo(B, Xc, &P[0], &P[1], &P[2]);
    cplx yk[NU]; if (!go_to(yc, C, P, yk)) { dg->dEcorner = 99; continue; }
    double Lk[NU][3]; if (!dlog_at(yk, P[0], P[1] * P[1], P[2], Lk)) { dg->dEcorner = 99; continue; }
    for (int j = 0; j < NU; j++) for (int k = 0; k < 3; k++) { double d = fabs(Lk[j][k] - Lc[j][k]); if (d > dg->dEcorner) dg->dEcorner = d; } }
  const Lay *LF = &LAY[DF]; double frm = 0; for (int j = 0; j < NU; j++) { double v = o->fr[j] > o->fi[j] ? o->fr[j] : o->fi[j]; if (v > frm) frm = v; }
  double fpt = 0;
  for (int smp = 0; smp < 512; smp++) { double t[3] = {2 * urand() - 1, 2 * urand() - 1, 2 * urand() - 1}, xv[3]; cplx e[NU], F[NU];
    for (int k = 0; k < 3; k++) xv[k] = X->al[k] + X->be[k] * t[k];
    for (int j = 0; j < NU; j++) { cplx s = 0; for (int i = 0; i < LF->NM; i++) { double m = 1; for (int k = 0; k < 3; k++) for (int r = 0; r < LF->e[i][k]; r++) m *= t[k]; s += o->Cc[i][j] * m; } e[j] = s; }
    rows_pt_F(&o->D, e, xv, F);
    for (int j = 0; j < NU; j++) { double v = fabs(creal(F[j])) > fabs(cimag(F[j])) ? fabs(creal(F[j])) : fabs(cimag(F[j])); if (v > fpt) fpt = v; } }
  dg->fr_model = frm; dg->fpt_max = fpt; dg->fitloss = fpt > 0 ? frm / fpt : 0;
  free(o); return 1; }
static int mode_diag(int argc, char **argv) {
  if (argc < 12) { fprintf(stderr, "usage: diag SEEDS.jsonl OUT.tsv w1 w2 s1 s2 n1 n2 DF LINE [LINE...]\n"); return 2; }
  const char *sp = argv[2], *op = argv[3]; Box B = {{atof(argv[4]), atof(argv[5])}, {atof(argv[6]), atof(argv[7])}, {atof(argv[8]), atof(argv[9])}}; int DF = atoi(argv[10]);
  FILE *fo = fopen(op, "w"); if (!fo) { perror(op); return 2; }
  fprintf(fo, "#line\tbox\tok\tmin_1pP\tmax_cond\tmax_u_nodes\tE_max\tmax_log_eta\tdE_corners\tfitloss\tF_model\tF_points\tcpu_s\n");
  for (int a = 11; a < argc; a++) {
    int line = atoi(argv[a]); char *L = read_line(sp, line); if (!L) continue;
    double v[32], s, mb, t; jnums(jkey(L, "z"), v, 20); jnums(jkey(L, "s"), &s, 1); jnums(jkey(L, "mb"), &mb, 1); jnums(jkey(L, "t"), &t, 1); free(L);
    cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {s, sqrt(a0), mb * t};
    double C[3]; ctr3(&B, C); cplx yc[NU];
    if (!newt(y, A[0], A[1] * A[1], A[2], 12) || !go_to(y, A, C, yc)) { fprintf(fo, "%d\twhole\tlost\n", line); continue; }
    for (int oct = -1; oct < 8; oct++) {
      Box b = B; if (oct >= 0) { Box h[2]; halves(&b, 0, &h[0], &h[1]); b = h[oct & 1]; halves(&b, 1, &h[0], &h[1]); b = h[(oct >> 1) & 1]; halves(&b, 2, &h[0], &h[1]); b = h[(oct >> 2) & 1]; }
      double Q[3]; ctr3(&b, Q); cplx yb[NU]; if (oct >= 0 && !go_to(yc, C, Q, yb)) { fprintf(fo, "%d\toct%d\tlost\n", line, oct); continue; }
      double t0 = cpu_now(); Diag dg; diag_box(oct < 0 ? yc : yb, &b, DF, &dg);
      fprintf(fo, "%d\t%s%d\t%d\t%.3g\t%.3g\t%.4g\t%d\t%.3g\t%.3g\t%.3g\t%.3g\t%.3g\t%.3f\n", line, oct < 0 ? "whole" : "oct", oct < 0 ? 0 : oct, dg.ok, dg.minop, dg.cond, dg.unode,
              dg.Emax, dg.etalog, dg.dEcorner, dg.fitloss, dg.fr_model, dg.fpt_max, cpu_now() - t0); fflush(fo); } }
  fclose(fo); return 0; }
static int mode_lean(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: lean CERTS.jsonl OUTDIR MODPREFIX [CHECK]\n"); return 2; }
  const char *path = argv[2], *od = argv[3], *pre = argv[4]; int chk = argc > 5 ? atoi(argv[5]) : 1;
  FILE *f = fopen(path, "r"); if (!f) { perror(path); return 2; }
  char *buf = NULL; size_t cap = 0; int k = 0, bad = 0, wrote = 0;
  while (getline(&buf, &cap, f) > 0) {
    NKCert c; cert_init(&c); if (!read_cert_json(buf, &c)) { fprintf(stderr, "line %d: unreadable\n", k); bad++; cert_clear(&c); k++; continue; }
    char tag[64] = "c"; const char *pt = jkey(buf, "tag"); if (pt) { while (*pt == ' ' || *pt == '"') pt++; int n = 0; while (pt[n] && pt[n] != '"' && n < 63) { tag[n] = pt[n]; n++; } tag[n] = 0; }
    double node = k; if (jkey(buf, "node")) jnums(jkey(buf, "node"), &node, 1);
    int ok = 1; if (chk) { ExactDiag dg; diag_init(&dg); XRES_VALID = 0; ok = exact_check(&c, &dg); diag_clear(&dg); }
    if (!ok) { fprintf(stderr, "line %d (%s node %.0f): exact copy REFUSES, not written\n", k, tag, node); bad++; cert_clear(&c); k++; continue; }
    char mod[256], fp[4096], what[256]; snprintf(mod, sizeof mod, "%s.%sn%.0f", pre, tag, node); snprintf(fp, sizeof fp, "%s/%sn%.0f.lean", od, tag, node);
    snprintf(what, sizeof what, "q4 kind %s, split-tree node %.0f", tag, node); write_cert_lean(fp, mod, &c, what); wrote++;
    cert_clear(&c); k++; }
  free(buf); fclose(f); printf("lean: %d lines, %d modules written, %d refused or unreadable\n", k, wrote, bad); return bad ? 1 : 0; }
static int read_id(const char *line, char *out, size_t n) {
  const char *p = jkey(line, "id"); if (!p) { snprintf(out, n, "-"); return 0; } while (*p == ' ') p++;
  size_t k = 0; if (*p == '"') { p++; while (*p && *p != '"' && k + 1 < n) { char c = *p++; out[k++] = (c == '\t' || c == '\n') ? ' ' : c; } }
  else { while (*p && *p != ',' && *p != '}' && *p != ' ' && k + 1 < n) out[k++] = *p++; }
  out[k] = 0; return 1; }
static int mode_states(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: states ITEMS.jsonl OUT.tsv [DF] [EXACT] [CERTS.jsonl]\n"); return 2; }
  const char *ip = argv[2], *op = argv[3]; int DF = argc > 4 ? atoi(argv[4]) : 6, ex = argc > 5 ? atoi(argv[5]) : 0;
  if (DF != 4 && DF != 6) { fprintf(stderr, "DF must be 4 or 6 (the lanes of checkNK V1)\n"); return 2; }
  FILE *fo = fopen(op, "w"); if (!fo) { perror(op); return 2; }
  FILE *fc = NULL; if (ex) { const char *cp = argc > 6 ? argv[6] : "certs.jsonl"; fc = fopen(cp, "w"); if (!fc) { perror(cp); return 2; } }
  char tp[4096]; snprintf(tp, sizeof tp, "%s.tree", op); FILE *ft = fopen(tp, "w");
  if (TREE) { char p4[4096]; snprintf(p4, sizeof p4, "%s.trees.jsonl", op); TREEJ = fopen(p4, "w"); if (!TREEJ) { perror(p4); return 2; } }
  fprintf(fo, "#id\tstate\tboxes\ttests\tclosed_vol\tcontraction_whole\tcentre_error_whole\tradius_whole\twhy_whole\tmaxdepth\tumax\texact_ok\texact_floor\tclass\tfail_why\tmin_1pP\tmax_cond\tmax_u_nodes\tcpu_s\n");
  if (ft) fprintf(ft, "#tag\tnode\tdepth\tw1\tw2\ts1\ts2\tn1\tn2\tstate\tcontraction\ty0max\trmax\tcpu_check\tsplit_axis\tcut\tchild1\tchild2\ttestpoint_w\ttestpoint_s\ttestpoint_nu\ttestpoint_ok\ttestpoint_u(d0 d1 d2 d3 R01 R02 R03 R12 R13 R23; re im)\n");
  FILE *f = fopen(ip, "r"); if (!f) { perror(ip); return 2; }
  char *buf = NULL; size_t cap = 0; int G0[9] = {0,-6,0, 0,-6,-6, -6,-6,-6};
  while (getline(&buf, &cap, f) > 0) {
    if (!strchr(buf, '{')) continue;
    char id[128]; read_id(buf, id, sizeof id); double t0 = cpu_now();
    double rho[3], uv[20], lo[3], hi[3], G[9], lim = 64;
    if (jnums(jkey(buf, "rho"), rho, 3) != 3 || jnums(jkey(buf, "u"), uv, 20) != 20 || jnums_null(jkey(buf, "lo"), lo, 3, -1e300) != 3 || jnums(jkey(buf, "hi"), hi, 3) != 3) {
      fprintf(fo, "%s\tbad_input\n", id); fflush(fo); continue; }
    int Gi[3][3]; for (int k = 0; k < 9; k++) Gi[k / 3][k % 3] = G0[k];
    if (jkey(buf, "G")) { if (jnums(jkey(buf, "G"), G, 9) != 9) { fprintf(fo, "%s\tbad_G\n", id); fflush(fo); continue; }
      for (int k = 0; k < 9; k++) { if (G[k] != floor(G[k])) { Gi[0][0] = 0x7fffffff; break; } Gi[k / 3][k % 3] = (int)G[k]; } }
    long det = (long)Gi[0][0] * ((long)Gi[1][1] * Gi[2][2] - (long)Gi[1][2] * Gi[2][1]) - (long)Gi[0][1] * ((long)Gi[1][0] * Gi[2][2] - (long)Gi[1][2] * Gi[2][0])
             + (long)Gi[0][2] * ((long)Gi[1][0] * Gi[2][1] - (long)Gi[1][1] * Gi[2][0]);
    if (Gi[0][0] == 0x7fffffff || det == 0) { fprintf(fo, "%s\tbad_G (whole numbers, det != 0)\n", id); fflush(fo); continue; }
    set_chart((const int (*)[3])Gi);
    if (jkey(buf, "limit")) jnums(jkey(buf, "limit"), &lim, 1);
    Box B = {{exp(lo[0]), exp(hi[0])}, {exp(.5 * lo[1]), exp(.5 * hi[1])}, {exp(.5 * lo[2]), exp(.5 * hi[2])}};
    if (!(B.w[0] < B.w[1] && B.s[0] < B.s[1] && B.n[0] < B.n[1])) { fprintf(fo, "%s\tbad_box\n", id); fflush(fo); continue; }
    if (TREE) tree_root2(&B);
    double m1 = rho[0], m2 = rho[1], m3 = rho[2]; double A[3] = {1 / sqrt(m1), sqrt(m1 / m2), m2 / m3};
    cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = uv[2 * j] + I * uv[2 * j + 1]; y[3] *= m3 / m2;
    double C[3]; ctr3(&B, C); cplx yc[NU]; const char *bad = NULL;
    int fromA = 0; if (!newt(y, A[0], A[1] * A[1], A[2], 12)) bad = "start_not_a_zero"; else if (!go_to(y, A, C, yc)) { fromA = 1; memcpy(yc, y, sizeof yc); }
    if (bad) { fprintf(fo, "%s\t%s\t0\t0\t0\t-\t-\t-\t-\t0\t-\t0\t0\t-\t-\t-\t-\t-\t%.3f\n", id, bad, cpu_now() - t0); fflush(fo); continue; }
    double um = 0; for (int j = 0; j < NU; j++) { double a = cabs(j == 3 ? yc[3] * C[2] : yc[j]); if (a > um) um = a; }
    char tag[160]; snprintf(tag, sizeof tag, "s%s", id); for (char *q = tag; *q; q++) if (!((*q >= 'A' && *q <= 'Z') || (*q >= 'a' && *q <= 'z') || (*q >= '0' && *q <= '9') || *q == '_')) *q = '_';
    int mdep = getenv("NKS_MAXDEPTH") ? atoi(getenv("NKS_MAXDEPTH")) : 12; if (mdep < 1) mdep = 12; if (mdep > 40) mdep = 40;
    TileOut to; if (fromA) tile_one2(tag, y, A, &B, DF, (int)lim, mdep, ex, fc, ft, &to); else tile_one(tag, yc, &B, DF, (int)lim, mdep, ex, fc, ft, &to);
    fprintf(fo, "%s\t%s\t%d\t%d\t%.4f\t%.4g\t%.3g\t%.3g\t%s\t%d\t%.4g\t%d\t%d\t%s\t%s\t%.3g\t%.3g\t%.3g\t%.3f\n", id, to.why[0] ? to.why : "ok", to.boxes, to.tests, to.vol,
            to.wsp, to.wy0, to.wr, to.wwhy, to.maxdep, um, to.exact_ok, to.exact_floor, classify(&to), to.why[0] ? to.fwhy : "-", to.fminop, to.fcond, to.funode, cpu_now() - t0);
    fflush(fo); }
  free(buf); fclose(f); fclose(fo); if (fc) fclose(fc); if (ft) fclose(ft); if (TREEJ) { fclose(TREEJ); TREEJ = NULL; } return 0; }
static int mode_export(int argc, char **argv) {
  if (argc < 13) { fprintf(stderr, "usage: export SEEDS.jsonl OUT.jsonl w1 w2 s1 s2 n1 n2 DF LIMIT LINE [LINE...]\n"); return 2; }
  const char *sp = argv[2], *op = argv[3]; Box B = {{atof(argv[4]), atof(argv[5])}, {atof(argv[6]), atof(argv[7])}, {atof(argv[8]), atof(argv[9])}};
  int DF = atoi(argv[10]), lim = atoi(argv[11]);
  EXPORT_FP = fopen(op, "w"); if (!EXPORT_FP) { perror(op); return 2; }
  char p2[4096]; snprintf(p2, sizeof p2, "%s.summary.tsv", op); FILE *fs = fopen(p2, "w"); if (!fs) { perror(p2); return 2; }
  fprintf(fs, "#line\torbit\tumax_box\tstate\tboxes\ttests\tvol\tcontraction_whole\tcpu_s\n");
  if (TREE) tree_root2(&B);
  double C[3]; ctr3(&B, C);
  for (int a = 12; a < argc; a++) {
    int line = atoi(argv[a]); char *L = read_line(sp, line); if (!L) continue;
    double v[32], s, mb, t, orb = -1; jnums(jkey(L, "z"), v, 20); jnums(jkey(L, "s"), &s, 1); jnums(jkey(L, "mb"), &mb, 1); jnums(jkey(L, "t"), &t, 1); jnums(jkey(L, "orbit"), &orb, 1); free(L);
    double t0 = cpu_now(); cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {s, sqrt(a0), mb * t};
    cplx yc[NU]; if (!newt(y, A[0], A[1] * A[1], A[2], 12) || !go_to(y, A, C, yc)) { fprintf(fs, "%d\t%.0f\t0\tlost\n", line, orb); continue; }
    double um = 0; for (int j = 0; j < NU; j++) { double q = cabs(j == 3 ? yc[3] * C[2] : yc[j]); if (q > um) um = q; }
    char tag[64]; snprintf(tag, sizeof tag, "q4L%d", line); TileOut to; tile_one(tag, yc, &B, DF, lim, 12, 0, NULL, NULL, &to);
    fprintf(fs, "%d\t%.0f\t%.4g\t%s\t%d\t%d\t%.4f\t%.4g\t%.3f\n", line, orb, um, to.why[0] ? to.why : "ok", to.boxes, to.tests, to.vol, to.wsp, cpu_now() - t0); fflush(fs); }
  fclose(EXPORT_FP); EXPORT_FP = NULL; fclose(fs); return 0; }
static int mode_follow(int argc, char **argv) {
  if (argc < 10) { fprintf(stderr, "usage: follow SEEDS.jsonl OUT.tsv w1 w2 s1 s2 n1 n2\n"); return 2; }
  Box B = {{atof(argv[4]), atof(argv[5])}, {atof(argv[6]), atof(argv[7])}, {atof(argv[8]), atof(argv[9])}}; double C[3]; ctr3(&B, C);
  FILE *f = fopen(argv[2], "r"); if (!f) { perror(argv[2]); return 2; }
  int cap = 4096, n = 0; cplx (*Y)[NU] = malloc(sizeof(cplx[NU]) * cap); int *ok = malloc(sizeof(int) * cap), *orb = malloc(sizeof(int) * cap);
  char *buf = NULL; size_t bc = 0;
  while (getline(&buf, &bc, f) > 0) { if (n >= cap) break;
    double v[32], s, mb, t, o = -1; jnums(jkey(buf, "z"), v, 20); jnums(jkey(buf, "s"), &s, 1); jnums(jkey(buf, "mb"), &mb, 1); jnums(jkey(buf, "t"), &t, 1); jnums(jkey(buf, "orbit"), &o, 1);
    cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {s, sqrt(a0), mb * t};
    ok[n] = newt(y, A[0], A[1] * A[1], A[2], 12) && go_to(y, A, C, Y[n]); orb[n] = (int)o; n++; }
  free(buf); fclose(f);
  int *dup = malloc(sizeof(int) * n); for (int i = 0; i < n; i++) dup[i] = -1;
  cplx W = cexp(2 * M_PI * I / 3); double *key = malloc(sizeof(double) * n); for (int i = 0; i < n; i++) { key[i] = 0; for (int j = 0; j < NU; j++) key[i] += cabs(Y[i][j]); }
  for (int i = 0; i < n; i++) { if (!ok[i]) continue;
    for (int k = 0; k < i; k++) { if (!ok[k] || dup[k] >= 0) continue; if (fabs(key[i] - key[k]) > 1e-6 * (1 + key[i])) continue;
      int hit = 0;
      for (int c = 0; c < 2 && !hit; c++) for (int r = 0; r < 3 && !hit; r++) for (int a = -1; a <= 1 && !hit; a += 2) {
        double dm = 0; for (int j = 0; j < NU; j++) { cplx z = c ? conj(Y[i][j]) : Y[i][j]; z *= j < 4 ? a : cpow(W, r); double d = cabs(z - Y[k][j]) / (1 + cabs(Y[k][j])); if (d > dm) dm = d; }
        if (dm < 1e-7) hit = 1; }
      if (hit) { dup[i] = k; break; } } }
  FILE *fo = fopen(argv[3], "w"); if (!fo) { perror(argv[3]); return 2; }
  fprintf(fo, "#line\torbit\tok\tumax\tdup_of_line\tzero_at_centre (d0 d1 d2 f3 R.., re im)\n"); int nd = 0;
  for (int i = 0; i < n; i++) { double um = 0; for (int j = 0; j < NU; j++) { double q = cabs(j == 3 ? Y[i][3] * C[2] : Y[i][j]); if (q > um) um = q; }
    fprintf(fo, "%d\t%d\t%d\t%.4g\t%d", i, orb[i], ok[i], um, dup[i]); for (int j = 0; j < NU; j++) fprintf(fo, "\t%.17g\t%.17g", creal(Y[i][j]), cimag(Y[i][j])); fprintf(fo, "\n"); if (dup[i] >= 0) nd++; }
  int nf = 0; for (int i = 0; i < n; i++) if (!ok[i]) nf++;
  fclose(fo); printf("follow: %d seeds, %d not followed, %d duplicates modulo G12\n", n, nf, nd); return 0; }
static int mode_fromtb(int argc, char **argv) {
  if (argc < 5) { fprintf(stderr, "usage: fromtb LINES.jsonl OUTPREFIX MODPREFIX [LEANDIR]\n"); return 2; }
  const char *ip = argv[2], *op = argv[3], *mp = argv[4], *ld = argc > 5 ? argv[5] : NULL;
  char p1[4096], p2[4096]; snprintf(p1, sizeof p1, "%s.certs.jsonl", op); snprintf(p2, sizeof p2, "%s.report.tsv", op);
  FILE *fc = fopen(p1, "w"), *fr = fopen(p2, "w"); if (!fc || !fr) { perror(op); return 2; }
  fprintf(fr, "#line\ttag\tok\titers\tmax_need_over_rd\tcpu_s\tnote\n");
  FILE *f = fopen(ip, "r"); if (!f) { perror(ip); return 2; }
  char *buf = NULL; size_t cap = 0; int k = 0; const Lay *L6 = &LAY[6];
  static double v[8192];
  while (getline(&buf, &cap, f) > 0) {
    if (!strchr(buf, '{')) { k++; continue; }
    double t0 = cpu_now(); char tag[96]; const char *note = "-";
    { double o = -1; if (jkey(buf, "orbit")) jnums(jkey(buf, "orbit"), &o, 1); const char *pt = jkey(buf, "tag");
      if (pt) { while (*pt == ' ' || *pt == '"') pt++; int n = 0; while (pt[n] && pt[n] != '"' && n < 80) { tag[n] = pt[n]; n++; } tag[n] = 0; }
      else if (o >= 0) snprintf(tag, sizeof tag, "o%.0f", o); else snprintf(tag, sizeof tag, "L%d", k); }
    for (char *q = tag; *q; q++) if (!((*q >= 'A' && *q <= 'Z') || (*q >= 'a' && *q <= 'z') || (*q >= '0' && *q <= '9') || *q == '_')) *q = '_';
    const char *gc = jkey(buf, "generic_chart"); int G[3][3], Eu[NU][3]; double rhoc[3], al[3], be[3], rd[NU]; cplx uc[NU];
    static cplx Cc[NMX][NU], Y[NU][NU][NY1]; memset(Y, 0, sizeof Y); int okp = gc != NULL;
    if (okp) okp = jnums(jkey(gc, "G"), v, 9) == 9; if (okp) for (int i = 0; i < 9; i++) G[i / 3][i % 3] = (int)v[i];
    if (okp) okp = jnums(jkey(gc, "rho_c"), rhoc, 3) == 3;
    if (okp) okp = jnums(jkey(gc, "u_c"), v, 20) == 20; if (okp) for (int j = 0; j < NU; j++) uc[j] = v[2 * j] + I * v[2 * j + 1];
    if (okp) okp = jnums(jkey(gc, "E_u"), v, 30) == 30; if (okp) for (int i = 0; i < 30; i++) Eu[i / 3][i % 3] = (int)v[i];
    if (okp) okp = jnums(jkey(buf, "x_alpha"), al, 3) == 3 && jnums(jkey(buf, "x_beta"), be, 3) == 3;
    int nm = 84, mono[NMX][3]; if (okp && jkey(buf, "mono")) { int n = jnums(jkey(buf, "mono"), v, 3 * NMX); nm = n / 3; for (int i = 0; i < nm; i++) for (int q = 0; q < 3; q++) mono[i][q] = (int)v[3 * i + q]; }
    else for (int i = 0; i < 84; i++) for (int q = 0; q < 3; q++) mono[i][q] = L6->e[i][q];
    if (okp) { int n = jnums(jkey(buf, "eta_coeff_by_unknown"), v, 8192); okp = n == NU * nm * 2;
      for (int i = 0; i < NMX; i++) for (int j = 0; j < NU; j++) Cc[i][j] = 0;
      if (okp) for (int j = 0; j < NU; j++) for (int i = 0; i < nm; i++) { int e0 = mono[i][0], e1 = mono[i][1], e2 = mono[i][2]; if (e0 + e1 + e2 > 6) continue;
          Cc[L6->idx[e0][e1][e2]][j] = v[(j * nm + i) * 2] + I * v[(j * nm + i) * 2 + 1]; } }
    if (okp) { int n = jnums(jkey(buf, "Y1_coeff"), v, 8192); okp = n == NU * NU * 4 * 2;
      if (okp) for (int a = 0; a < NU; a++) for (int b = 0; b < NU; b++) for (int m = 0; m < 4; m++) { int q = ((a * NU + b) * 4 + m) * 2; Y[a][b][m] = v[q] + I * v[q + 1]; } }
    if (okp) { const char *pr = jkey(buf, "check_Y1"); int n = pr ? jnums(jkey(pr, "radii"), rd, NU) : -1; if (n != NU) n = jnums(jkey(buf, "radii"), rd, NU); okp = n == NU; }
    if (!okp) { fprintf(fr, "%d\t%s\t0\t0\t0\t%.3f\tunreadable\n", k, tag, cpu_now() - t0); fflush(fr); k++; continue; }
    NKCert c; cert_init(&c); c.ver = CHECKVER; c.degY = CHECKVER == 3 ? 2 : 1; int okb = build_cert_raw((const int (*)[3])G, (const int (*)[3])Eu, rhoc, uc, al, be, L6, Cc, Y, 6, &c);
    ExactDiag dg; diag_init(&dg); TuneOut tu; tu.ok = 0; tu.iters = 0; tu.maxratio = 0;
    if (okb) tune_exact(&c, rd, &dg, &tu, NULL); else note = "field_overflow";
    if (okb && tu.ok) { char ex[256]; snprintf(ex, sizeof ex, "\"tag\": \"%s\", \"line\": %d, \"exact_need_over_rd\": %.4f", tag, k, tu.maxratio); write_cert_json(fc, &c, ex); fflush(fc);
      if (ld) { char mod[256], fp[4096], what[256]; snprintf(mod, sizeof mod, "%s.%s", mp, tag); snprintf(fp, sizeof fp, "%s/%s.lean", ld, tag); snprintf(what, sizeof what, "input line %d (%s)", k, tag); write_cert_lean(fp, mod, &c, what); } }
    else if (okb) note = dg.stage_ok ? "exact_refuses" : "exact_stage_flags";
    fprintf(fr, "%d\t%s\t%d\t%d\t%.4f\t%.3f\t%s\n", k, tag, okb && tu.ok, tu.iters, tu.maxratio, cpu_now() - t0, note); fflush(fr);
    diag_clear(&dg); cert_clear(&c); k++; }
  free(buf); fclose(f); fclose(fc); fclose(fr); return 0; }
static int mode_leaves(int argc, char **argv) {
  if (argc < 11) { fprintf(stderr, "usage: leaves SEEDS.jsonl LEAVES.tsv OUTPREFIX w1 w2 s1 s2 n1 n2 [DF]\n"); return 2; }
  const char *sp = argv[2], *lp = argv[3], *outp = argv[4]; Box B = {{atof(argv[5]), atof(argv[6])}, {atof(argv[7]), atof(argv[8])}, {atof(argv[9]), atof(argv[10])}};
  int DF = argc > 11 ? atoi(argv[11]) : 6; TREE = 1; tree_root2(&B); double C0[3]; ctr3(&B, C0);
  char p1[4096], p2[4096]; snprintf(p1, sizeof p1, "%s.certs.jsonl", outp); snprintf(p2, sizeof p2, "%s.leaves.tsv", outp);
  FILE *fc = fopen(p1, "w"), *fo = fopen(p2, "w"), *fl = fopen(lp, "r"); if (!fc || !fo || !fl) { perror(outp); return 2; }
  fprintf(fo, "#tag\tnode\tseedline\tfloat_ok\tcontraction\texact_ok\tneed_over_rd\titers\tcheck\tcpu_s\n");
  fprintf(stderr, "leaves: root chart rhoC/2^64 = %.17g %.17g %.17g, root x [%.17g %.17g] [%.17g %.17g] [%.17g %.17g], check V%d\n", TRHO[0], TRHO[1], TRHO[2],
          B.x[0][0], B.x[0][1], B.x[1][0], B.x[1][1], B.x[2][0], B.x[2][1], CHECKVER);
  char *buf = NULL; size_t cap = 0; int lastline = -1; cplx yroot[NU]; int haveroot = 0; CheckOut *o = malloc(sizeof(CheckOut)); CheckOpt opt = {DF, 3, NULL, NULL, NULL};
  while (getline(&buf, &cap, fl) > 0) {
    if (buf[0] == '#') continue;
    char tag[96]; int node, line; char xs[6][64];
    if (sscanf(buf, "%95s %d %d %63s %63s %63s %63s %63s %63s", tag, &node, &line, xs[0], xs[1], xs[2], xs[3], xs[4], xs[5]) != 9) continue;
    double t0 = cpu_now(); Box b = B; mpz_t z; mpz_init(z); int bad = 0;
    for (int k = 0; k < 6; k++) { if (mpz_set_str(z, xs[k], 10)) bad = 1; double v = ldexp(mpz_get_d(z), -64); mpz_t back; mpz_init(back); mpz_set_d(back, ldexp(v, 64)); if (mpz_cmp(back, z)) bad = 1; mpz_clear(back); b.x[k / 2][k % 2] = v; }
    mpz_clear(z); box_from_x(&b);
    if (bad) { fprintf(fo, "%s\t%d\t%d\tbad_x\n", tag, node, line); continue; }
    if (line != lastline) {
      char *L = read_line(sp, line); haveroot = 0; lastline = line;
      if (L) { double v[32], sv, mb, tt; jnums(jkey(L, "z"), v, 20); jnums(jkey(L, "s"), &sv, 1); jnums(jkey(L, "mb"), &mb, 1); jnums(jkey(L, "t"), &tt, 1); free(L);
        cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {sv, sqrt(a0), mb * tt};
        haveroot = newt(y, A[0], A[1] * A[1], A[2], 12) && go_to(y, A, C0, yroot);
        if (haveroot) { for (int j = 0; j < NU; j++) TNUL[j] = cabs(yroot[j]) < 1e-12; TNUL_SET = 1; } } }
    if (!haveroot) { fprintf(fo, "%s\t%d\t%d\tlost\n", tag, node, line); continue; }
    double C1[3]; ctr3(&b, C1); cplx yc[NU];
    if (!go_to(yroot, C0, C1, yc)) { fprintf(fo, "%s\t%d\t%d\ttrack\n", tag, node, line); continue; }
    int r = check_box(yc, &b, &opt, o); int xok = 0, it = 0; double mr = 0;
    if (r) { NKCert c; cert_init(&c); int okb = build_cert(o, DF, &c); ExactDiag dg; diag_init(&dg); TuneOut tu; tu.ok = 0; tu.iters = 0; tu.maxratio = 0; tu.ratio0 = 0;
      if (okb) tune_exact(&c, o->r, &dg, &tu, NULL); xok = okb && tu.ok; it = tu.iters; mr = tu.maxratio;
      if (xok) { char ex[1024]; int n = snprintf(ex, sizeof ex, "\"tag\": \"%s\", \"node\": %d, \"leaf_redo\": 1, \"tree_chart\": 1, \"x_2p64\": [", tag, node);
        for (int k = 0; k < 6; k++) n += snprintf(ex + n, sizeof ex - n, "%s%s", k ? ", " : "", xs[k]);
        snprintf(ex + n, sizeof ex - n, "], \"float_contraction\": %.4g, \"exact_need_over_rd\": %.4f", o->sp, tu.maxratio); write_cert_json(fc, &c, ex); fflush(fc); }
      diag_clear(&dg); cert_clear(&c); }
    fprintf(fo, "%s\t%d\t%d\t%d\t%.4g\t%d\t%.4f\t%d\tV%d\t%.3f\n", tag, node, line, r, o->sp, xok, mr, it, CHECKVER, cpu_now() - t0); fflush(fo); }
  TNUL_SET = 0; free(o); free(buf); fclose(fl); fclose(fc); fclose(fo); return 0; }
static int RETRY3 = 1;
static int mode_leaves2(int argc, char **argv) {
  if (argc < 11) { fprintf(stderr, "usage: leaves2 SEEDS.jsonl LEAVES.tsv OUTPREFIX w1 w2 s1 s2 n1 n2 [DF] [MAXSUB] [LIMIT]\n"); return 2; }
  const char *sp = argv[2], *lp = argv[3], *outp = argv[4]; Box B = {{atof(argv[5]), atof(argv[6])}, {atof(argv[7]), atof(argv[8])}, {atof(argv[9]), atof(argv[10])}};
  int DF = argc > 11 ? atoi(argv[11]) : 6, msub = argc > 12 ? atoi(argv[12]) : 5, lim = argc > 13 ? atoi(argv[13]) : 64;
  TREE = 1; tree_root2(&B); double C0[3]; ctr3(&B, C0); int ver0 = CHECKVER < 2 ? 2 : CHECKVER;
  char p1[4096], p2[4096], p3[4096], p4[4096]; snprintf(p1, sizeof p1, "%s.sub.certs.jsonl", outp); snprintf(p2, sizeof p2, "%s.leaves.tsv", outp);
  snprintf(p3, sizeof p3, "%s.sub.trees.jsonl", outp); snprintf(p4, sizeof p4, "%s.sub.tree.tsv", outp);
  FILE *fc = fopen(p1, "w"), *fo = fopen(p2, "w"), *fl = fopen(lp, "r"), *ft = fopen(p4, "w"); TREEJ = fopen(p3, "w");
  if (!fc || !fo || !fl || !ft || !TREEJ) { perror(outp); return 2; }
  fprintf(fo, "#tag\tnode\tseedline\tstate\tversion\tboxes\tcertificates\twithout\topen\tout\texact_floor\tcpu_s\n");
  char *buf = NULL; size_t cap = 0; int lastline = -1, haveroot = 0; cplx yroot[NU];
  while (getline(&buf, &cap, fl) > 0) {
    if (buf[0] == '#') continue;
    char tag[96]; int node, line; char xs[6][64];
    if (sscanf(buf, "%95s %d %d %63s %63s %63s %63s %63s %63s", tag, &node, &line, xs[0], xs[1], xs[2], xs[3], xs[4], xs[5]) != 9) continue;
    double t0 = cpu_now(); Box b = B; mpz_t z; mpz_init(z); int bad = 0;
    for (int k = 0; k < 6; k++) { if (mpz_set_str(z, xs[k], 10)) bad = 1; double v = ldexp(mpz_get_d(z), -64); mpz_t back; mpz_init(back); mpz_set_d(back, ldexp(v, 64)); if (mpz_cmp(back, z)) bad = 1; mpz_clear(back); b.x[k / 2][k % 2] = v; }
    mpz_clear(z); box_from_x(&b);
    if (bad) { fprintf(fo, "%s\t%d\t%d\tbad_x\n", tag, node, line); fflush(fo); continue; }
    if (line != lastline) {
      char *L = read_line(sp, line); haveroot = 0; lastline = line;
      if (L) { double v[32], sv, mb, tt; jnums(jkey(L, "z"), v, 20); jnums(jkey(L, "s"), &sv, 1); jnums(jkey(L, "mb"), &mb, 1); jnums(jkey(L, "t"), &tt, 1); free(L);
        cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; double a0 = 1 / mb; y[3] = a0 * y[3]; double A[3] = {sv, sqrt(a0), mb * tt};
        haveroot = newt(y, A[0], A[1] * A[1], A[2], 12) && go_to(y, A, C0, yroot); } }
    if (!haveroot) { fprintf(fo, "%s\t%d\t%d\tlost\n", tag, node, line); fflush(fo); continue; }
    for (int j = 0; j < NU; j++) TNUL[j] = cabs(yroot[j]) < 1e-12; TNUL_SET = 1; TNUL_KEEP = 1;
    double C1[3]; ctr3(&b, C1); cplx yc[NU]; int ok = go_to(yroot, C0, C1, yc);
    if (!ok) { double xr0[3], xl[3]; for (int l = 0; l < 3; l++) { xr0[l] = .5 * (B.x[l][0] + B.x[l][1]); xl[l] = .5 * (b.x[l][0] + b.x[l][1]); }
      cplx yy[NU]; memcpy(yy, yroot, sizeof yy); double Pp[3]; memcpy(Pp, C0, sizeof Pp); ok = 1;
      for (int q = 1; q <= 16 && ok; q++) { double xq[3], Pq[3]; for (int l = 0; l < 3; l++) xq[l] = xr0[l] * pow(xl[l] / xr0[l], q / 16.0);
        phys_from_x(xq, &Pq[0], &Pq[1], &Pq[2]); cplx yn[NU]; ok = go_to(yy, Pp, Pq, yn); if (ok) { memcpy(yy, yn, sizeof yy); memcpy(Pp, Pq, sizeof Pp); } }
      if (ok) { ok = go_to(yy, Pp, C1, yc); } }
    if (!ok) { TNUL_KEEP = 0; fprintf(fo, "%s\t%d\t%d\ttrack\n", tag, node, line); fflush(fo); continue; }
    char st[128]; TileOut to; int ver = ver0;
    snprintf(st, sizeof st, "%s#%d#%d", tag, node, ver); CHECKVER = ver; NYU = ver == 3 ? 10 : 4;
    tile_one2(st, yc, NULL, &b, DF, lim, msub, 1, fc, ft, &to);
    int wo2 = to.boxes - to.exact_ok + to.open;
    if (ver == 2 && (to.exact_floor == 1 || (RETRY3 && wo2 > 0))) {
      TileOut t2 = to; snprintf(st, sizeof st, "%s#%d#%d", tag, node, 3); CHECKVER = 3; NYU = 10; tile_one2(st, yc, NULL, &b, DF, lim, msub, 1, fc, ft, &to);
      int wo3 = to.boxes - to.exact_ok + to.open; if (wo3 <= wo2 || to.exact_floor != 1 && t2.exact_floor == 1) ver = 3; else to = t2; }
    CHECKVER = ver0; NYU = ver0 == 3 ? 10 : 4; TNUL_KEEP = 0;
    int without = to.boxes - to.exact_ok + to.open;
    fprintf(fo, "%s\t%d\t%d\t%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%.3f\n", tag, node, line, to.why[0] ? to.why : "ok", ver, to.boxes, to.exact_ok, without, to.open, to.outs, to.exact_floor, cpu_now() - t0);
    fflush(fo); fflush(fc); fflush(TREEJ); }
  TNUL_SET = 0; free(buf); fclose(fl); fclose(fc); fclose(fo); fclose(ft); fclose(TREEJ); TREEJ = NULL; return 0; }
static int mode_serve(int argc, char **argv) {
  if (argc < 9) { fprintf(stderr, "usage: serve CERTS.jsonl w1 w2 s1 s2 n1 n2 [DF] [G]\n"); return 2; }
  if (argc > 10) { int G[3][3]; if (sscanf(argv[10], "%d,%d,%d,%d,%d,%d,%d,%d,%d", &G[0][0], &G[0][1], &G[0][2], &G[1][0], &G[1][1], &G[1][2], &G[2][0], &G[2][1], &G[2][2]) != 9) return 2; set_chart((const int (*)[3])G); }
  FILE *fc = fopen(argv[2], "w"); if (!fc) { perror(argv[2]); return 2; }
  Box B = {{atof(argv[3]), atof(argv[4])}, {atof(argv[5]), atof(argv[6])}, {atof(argv[7]), atof(argv[8])}}; int DF = argc > 9 ? atoi(argv[9]) : 6; TREE = 1; tree_root2(&B);
  printf("ROOT"); for (int k = 0; k < 3; k++) { putchar(' '); fz64(stdout, TRHO[k]); } for (int k = 0; k < 3; k++) for (int e = 0; e < 2; e++) { putchar(' '); fz64(stdout, B.x[k][e]); } putchar('\n'); fflush(stdout);
  char *buf = NULL; size_t cap = 0; CheckOut *o = malloc(sizeof(CheckOut)); CheckOpt opt = {DF, 3, NULL, NULL, NULL};
  while (getline(&buf, &cap, stdin) > 0) {
    char tag[96], xs[6][64]; int node, off = 0, mask = 0; double t0 = cpu_now();
    if (sscanf(buf, "%95s %d %63s %63s %63s %63s %63s %63s %d%n", tag, &node, xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], &mask, &off) != 9) { printf("? 0 bad_line 0 9 0 9 0 0\n"); fflush(stdout); continue; }
    double v[20]; char *p = buf + off; int bad = 0; for (int j = 0; j < 20; j++) { char *e; v[j] = strtod(p, &e); if (e == p) bad = 1; p = e; }
    Box b = B; mpz_t z; mpz_init(z);
    for (int k = 0; k < 6; k++) { if (mpz_set_str(z, xs[k], 10)) bad = 1; double w = ldexp(mpz_get_d(z), -64); mpz_t back; mpz_init(back); mpz_set_d(back, ldexp(w, 64)); if (mpz_cmp(back, z)) bad = 1; mpz_clear(back); b.x[k / 2][k % 2] = w; }
    mpz_clear(z); if (bad) { printf("%s %d bad_x 0 9 0 9 0 0\n", tag, node); fflush(stdout); continue; }
    box_from_x(&b); double C1[3]; ctr3(&b, C1); cplx y[NU], y0[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; y[3] /= C1[2]; memcpy(y0, y, sizeof y);
    int ok = newt(y, C1[0], C1[1] * C1[1], C1[2], 12); double mv = 0; for (int j = 0; j < NU; j++) if (!(mask >> j & 1)) { double r = cabs(y[j] - y0[j]) / (cabs(y0[j]) + 1e-300); if (r > mv) mv = r; }
    if (!ok || !(mv < 1e-3)) { printf("%s %d %s 0 9 0 9 %d %.3f\n", tag, node, ok ? "moved" : "no_newton", long_axis(&b), cpu_now() - t0); fflush(stdout); continue; }
    for (int j = 0; j < NU; j++) TNUL[j] = mask >> j & 1; TNUL_SET = 1;
    int r = check_box(y, &b, &opt, o); int xok = 0; double mr = 9;
    if (r) { NKCert c; cert_init(&c); int okb = build_cert(o, DF, &c); cert_clear(&c);
      for (EZERO = 1; !okb && EZERO <= 3; EZERO++) { r = check_box(y, &b, &opt, o); if (r) { NKCert c2; cert_init(&c2); okb = build_cert(o, DF, &c2); cert_clear(&c2); } } EZERO = 0; }
    if (r) { NKCert c; cert_init(&c); int okb = build_cert(o, DF, &c); ExactDiag dg; diag_init(&dg); TuneOut tu; tu.ok = 0; tu.iters = 0; tu.maxratio = 9; tu.ratio0 = 0;
      if (okb) tune_exact(&c, o->r, &dg, &tu, NULL); xok = okb && tu.ok; mr = tu.maxratio;
      if (xok) { char ex[1024]; int n = snprintf(ex, sizeof ex, "\"tag\": \"%s\", \"node\": %d, \"tree_chart\": 1, \"x_2p64\": [", tag, node);
        for (int k = 0; k < 6; k++) n += snprintf(ex + n, sizeof ex - n, "%s%s", k ? ", " : "", xs[k]);
        snprintf(ex + n, sizeof ex - n, "], \"float_contraction\": %.4g, \"exact_need_over_rd\": %.4f", o->sp, tu.maxratio); write_cert_json(fc, &c, ex); fflush(fc); }
      diag_clear(&dg); cert_clear(&c); }
    printf("%s %d %s %d %.4g %d %.4f %d %.3f\n", tag, node, r ? (xok ? "ok" : "exact_fail") : o->why[0] ? o->why : "fail", r, o->sp, xok, mr, o->ax, cpu_now() - t0); fflush(stdout); }
  TNUL_SET = 0; free(o); free(buf); fclose(fc); return 0; }
#ifndef NKS_V3_NO_MAIN
int nks_v3_main(int argc, char **argv) {
  { const char *cv = getenv("NKS_CAREFUL"); CAREFUL = cv && atoi(cv) > 0; }
  region_init();
  { const char *tv = getenv("NKS_TREE"); TREE = tv && atoi(tv) > 0; }
  { const char *ev = getenv("NKS_ENDEXP"); ENDEXP = !ev || atoi(ev) > 0; endexp_atexit(); }
  { const char *cv = getenv("NKS_CHECK"); CHECKVER = cv && atoi(cv) == 3 ? 3 : cv && atoi(cv) == 2 ? 2 : 1; NYU = CHECKVER == 3 ? 10 : 4; }
  { const char *xv = getenv("NKS_EXACTOFF_TREE"); EXACTOFF_TREE = xv && atoi(xv) > 0; }
  { const char *hv = getenv("NKS_HALVE"); FORCE_SPLIT = hv ? atoi(hv) : 0; if (FORCE_SPLIT < 0) FORCE_SPLIT = 0; if (FORCE_SPLIT > 3) FORCE_SPLIT = 3; }
  { const char *xv = getenv("NKS_XNORM_O"); XNORM_O = xv && atoi(xv) > 0; }
  if (XNORM_O && argc >= 2 && (!strcmp(argv[1], "fromtb") || !strcmp(argv[1], "lean") || !strcmp(argv[1], "checkcert") || !strcmp(argv[1], "testcert"))) {
    fprintf(stderr, "NKS_XNORM_O=1 is a V2 planning switch; mode %s makes or checks V1 certificates: refused\n", argv[1]); return 2; }
  if (argc >= 2 && !strcmp(argv[1], "serve")) { init_all(); exact_init(); { const char *sv = getenv("NKS_SAFE"); SAFE = sv && atoi(sv) > 0; } return mode_serve(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "leaves2")) { { const char *rv = getenv("NKS_RETRY3"); RETRY3 = !rv || atoi(rv) > 0; } init_all(); exact_init(); { const char *sv = getenv("NKS_SAFE"); SAFE = sv && atoi(sv) > 0; } return mode_leaves2(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "leaves")) { init_all(); exact_init(); { const char *sv = getenv("NKS_SAFE"); SAFE = sv && atoi(sv) > 0; } return mode_leaves(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "fromtb")) { init_all(); exact_init(); return mode_fromtb(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "follow")) { init_all(); return mode_follow(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "export")) { init_all(); exact_init(); return mode_export(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "states")) { init_all(); exact_init(); { const char *sv = getenv("NKS_SAFE"); SAFE = sv && atoi(sv) > 0; } return mode_states(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "diag")) { init_all(); exact_init(); { const char *sv = getenv("NKS_SAFE"); SAFE = sv && atoi(sv) > 0; } return mode_diag(argc, argv); }
  if (argc >= 2 && !strcmp(argv[1], "lean")) { init_all(); exact_init(); return mode_lean(argc, argv); }
  return nks_v2_main(argc, argv); }
#endif
static void print_single(const NKCert *c) {
  FILE *f = stdout; fprintf(f, "{\"G\": "); wr_list_l(f, c->G, 9); fprintf(f, ", \"E\": "); wr_list_l(f, c->E, 30);
  fprintf(f, ", \"rhoC\": "); wr_list_z(f, (mpz_t *)c->rhoC, 3); fprintf(f, ", \"ucR\": "); wr_list_z(f, (mpz_t *)c->ucR, 10); fprintf(f, ", \"ucI\": "); wr_list_z(f, (mpz_t *)c->ucI, 10);
  fprintf(f, ", \"xA\": "); wr_list_z(f, (mpz_t *)c->xA, 3); fprintf(f, ", \"xB\": "); wr_list_z(f, (mpz_t *)c->xB, 3); fprintf(f, ", \"lam\": "); wr_list_z(f, (mpz_t *)c->lam, 4);
  fprintf(f, ", \"rd\": "); wr_list_z(f, (mpz_t *)c->rd, 10); fprintf(f, ", \"ell\": "); wr_list_z(f, (mpz_t *)c->ell, 10); fprintf(f, ", \"degUsed\": %d", c->degUsed);
  fprintf(f, ", \"uPolys\": "); wr_list_z(f, (mpz_t *)c->uPolys, 20); fprintf(f, ", \"ys\": "); wr_list_z(f, (mpz_t *)c->ys, 200); fprintf(f, ", \"kP\": "); wr_list_l(f, c->kP, 6); fprintf(f, "}\n"); }
static int DEGREE = 6, RULE = 'w';
static int task_single(char *s, int centre) {      /* centre = 1: the 20 numbers are the exact centre itself, not a start for Newton's method */
  char xs[6][64]; int off = 0, mask = 0; double v[20]; if (sscanf(s, "%63s %63s %63s %63s %63s %63s %d%n", xs[0], xs[1], xs[2], xs[3], xs[4], xs[5], &mask, &off) != 7) return 0;
  s += off; for (int j = 0; j < 20; j++) { char *e; v[j] = strtod(s, &e); if (e == s) return 0; s = e; }
  Box b; memset(&b, 0, sizeof b); b.tx = 1; mpz_t z; mpz_init(z); for (int k = 0; k < 6; k++) { if (mpz_set_str(z, xs[k], 10)) return 0; b.x[k / 2][k % 2] = ldexp(mpz_get_d(z), -64); } mpz_clear(z);
  box_from_x(&b); double C1[3]; ctr3(&b, C1); cplx y[NU]; for (int j = 0; j < NU; j++) y[j] = v[2 * j] + I * v[2 * j + 1]; if (!centre) y[3] /= C1[2];
  if (!centre && !newt(y, C1[0], C1[1] * C1[1], C1[2], 12)) return 0;
  for (int j = 0; j < NU; j++) TNUL[j] = mask >> j & 1; TNUL_SET = 1;
  static CheckOut *o = NULL; if (!o) o = malloc(sizeof(CheckOut)); CheckOpt opt = {DEGREE, 3, NULL, NULL, NULL}; int r = check_box(y, &b, &opt, o);
  if (r && RULE == 'a') {      /* a certificate that does not fit or is refused: once more with all powers 0 on the axes that do not begin at 0 */
    NKCert c; cert_init(&c); ExactDiag dg; diag_init(&dg); TuneOut tu; tu.ok = 0; int ok = build_cert(o, DEGREE, &c); if (ok) tune_exact(&c, o->r, &dg, &tu, NULL); ok = ok && tu.ok; if (ok) print_single(&c); diag_clear(&dg); cert_clear(&c); if (ok) return 1;
    static int E0[NU][3]; int other = 0; memcpy(E0, o->E, sizeof E0); for (int k = 0; k < 3; k++) if (o->X.lo[k] > 0) for (int j = 0; j < NU; j++) { int z = j == 3 ? -(GG[1][k] - GG[2][k]) : 0; if (E0[j][k] != z) { E0[j][k] = z; other = 1; } }
    if (!other) return 0; CheckOpt again = opt; again.Egiven = (void *)E0; r = check_box(y, &b, &again, o); }
  else if (r) { NKCert c; cert_init(&c); int okb = build_cert(o, DEGREE, &c); cert_clear(&c);
    for (EZERO = 1; !okb && EZERO <= 3; EZERO++) { r = check_box(y, &b, &opt, o); if (r) { NKCert c2; cert_init(&c2); okb = build_cert(o, DEGREE, &c2); cert_clear(&c2); } } EZERO = 0; }
  if (!r) return 0;
  NKCert c; cert_init(&c); ExactDiag dg; diag_init(&dg); TuneOut tu; tu.ok = 0; int ok = build_cert(o, DEGREE, &c); if (ok) tune_exact(&c, o->r, &dg, &tu, NULL); ok = ok && tu.ok; if (ok) print_single(&c); diag_clear(&dg); cert_clear(&c); return ok; }
int main(int argc, char **argv) {
  if (argc > 1) return nks_v3_main(argc, argv);
  CAREFUL = 1; TREE = 1; ENDEXP = 1; CHECKVER = 2; NYU = 4; { const char *q = getenv("SAFE"); SAFE = !q || atoi(q); q = getenv("RULE"); if (q) RULE = *q; } TWC = TSC = TAC = 1; init_all(); exact_init(); char *s = NULL; size_t cap = 0;
  while (getline(&s, &cap, stdin) > 0) { int ok = 0;
    if (!strncmp(s, "chart ", 6)) { int G[3][3], off = 0; char r[3][64]; if (sscanf(s + 6, "%d %d %d %d %d %d %d %d %d %63s %63s %63s%n", &G[0][0], &G[0][1], &G[0][2], &G[1][0], &G[1][1], &G[1][2], &G[2][0], &G[2][1], &G[2][2], r[0], r[1], r[2], &off) != 12) return 2;
      set_chart((const int (*)[3])G); mpz_t z; mpz_init(z); for (int k = 0; k < 3; k++) { mpz_set_str(z, r[k], 10); TRHO[k] = ldexp(mpz_get_d(z), -64); } mpz_clear(z); continue; }
    if (!strncmp(s, "single ", 7)) ok = task_single(s + 7, 0); else if (!strncmp(s, "centre ", 7)) ok = task_single(s + 7, 1);
    if (!ok) printf("none\n"); fflush(stdout); }
  free(s); return 0; }
