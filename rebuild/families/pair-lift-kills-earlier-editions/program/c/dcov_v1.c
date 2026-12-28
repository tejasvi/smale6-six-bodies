/*
 */
#include <math.h>
#include <string.h>
#define ND 64
static double VR[ND], VI[ND];
void dc_init(const int *vt) { for (int k = 0; k < ND; k++) { VR[k] = vt[2 * k]; VI[k] = vt[2 * k + 1]; } }
typedef struct { double q[4], sig[4], A3[4], A4[4], a3[4], op[4], m5[4], H0[4], H1[4], K1[4], K2[4], P[4][4], Q[4], X[4], D[4][4]; } RR;
typedef struct { RR R; int nk, k[8], hs; double L[10][5][ND], sc[10][ND], ts; } FC;
int dc_size(void) { return sizeof(FC); }
static inline double mn(double a, double b) { return a < b ? a : a > b ? b : a != a ? a : b != b ? b : a; }      /* numpy minimum / maximum */
static inline double mx(double a, double b) { return a > b ? a : a < b ? b : a != a ? a : b != b ? b : a; }
static inline double pmin(double a, double b) { return b < a ? b : a; }      /* Python min / max of two */
static inline double pmax(double a, double b) { return b > a ? b : a; }
static double relo(double vr, double vi, const double *b) { return mn(vr * b[0], vr * b[1]) - mx(vi * b[2], vi * b[3]); }
static double rehi(double vr, double vi, const double *b) { return mx(vr * b[0], vr * b[1]) - mn(vi * b[2], vi * b[3]); }
static void ng(const double *b, double *o) { double t[4] = {-b[1], -b[0], -b[3], -b[2]}; memcpy(o, t, 32); }
static void f1(const double *b, double *o) { if (!b) { memset(o, 0, ND * 8); return; } for (int k = 0; k < ND; k++) o[k] = relo(VR[k], VI[k], b); }
static void tform(const double *q, const double *a, const double *op, double s0, double s1, int sg, double (*L)[ND]) { double s3l = pow(s0, 3), s3h = pow(s1, 3); for (int k = 0; k < ND; k++) { double vr = VR[k], vi = VI[k], c0 = -mx(vr * s3l, vr * s3h), p1 = relo(vr, vi, q), p2 = rehi(vr, vi, q), r1 = mn(vr * q[2], vr * q[3]) + mn(vi * q[0], vi * q[1]), r2 = mx(vr * q[2], vr * q[3]) + mx(vi * q[0], vi * q[1]);
    double ri = mx(mx(r1 * a[2], r1 * a[3]), mx(r2 * a[2], r2 * a[3])), p = sg == 1 ? p1 : p2, ar = p >= 0 ? a[0] : a[1], o = p >= 0 ? op[0] : op[1]; L[0][k] = c0; L[1][k] = L[2][k] = 0 * c0; L[3][k] = p * ar - ri; L[4][k] = p * o; } }
/* has: bit 0 q, 1 P, 2 D, 3 Q, 4 sig; numbers in F->R */
void dc_new(FC *F, int has) { RR *R = &F->R; double h = 1e-300; { double *b[4] = {R->H0, R->H1, R->K1, R->K2}; h = 0; int first = 1; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { double z = fabs(b[i][j]); if (first || z > h) h = z; first = 0; } if (1e-300 > h) h = 1e-300; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) b[i][j] /= h; }
  F->nk = 0; double t[4]; static const double m1[4] = {-1., -1., 0., 0.}, z2[2] = {0., 0.};
  if (has & 1) { F->k[F->nk++] = 0; f1(m1, F->L[0][0]); f1(0, F->L[0][1]); f1(0, F->L[0][2]); f1(R->A3, F->L[0][3]); f1(R->A4, F->L[0][4]); F->k[F->nk++] = 2; tform(R->q, R->a3, R->op, R->sig[0], R->sig[1], 1, F->L[2]); F->k[F->nk++] = 3; tform(R->q, R->a3, R->op, R->sig[0], R->sig[1], -1, F->L[3]);
    if (has & 2) { F->k[F->nk++] = 1; for (int i = 0; i < 3; i++) { ng(R->P[i], t); f1(t, F->L[1][i]); } f1(R->P[3], F->L[1][3]); f1(0, F->L[1][4]); } }
  if (has & 4) { double m = 0, q[4][4]; int first = 1; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) { double z = fabs(R->D[i][j]); if (first || z > m) m = z; first = 0; } if (1e-300 > m) m = 1e-300; for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) q[i][j] = R->D[i][j] / m; F->k[F->nk++] = 9; for (int i = 0; i < 3; i++) { ng(q[i], t); f1(t, F->L[9][i]); } f1(0, F->L[9][3]); f1(q[3], F->L[9][4]); }
  if (has & 8) { for (int g = 0; g < 2; g++) { int k = 7 + g; F->k[F->nk++] = k; tform(R->Q, R->a3, R->op, z2[0], z2[1], g ? -1 : 1, F->L[k]); for (int i = 0; i < ND; i++) F->L[k][0][i] = -rehi(VR[i], VI[i], R->X); } }
  for (int i = 0; i < F->nk; i++) { int k = F->k[i]; for (int j = 0; j < ND; j++) F->sc[k][j] = 1e-9 * (fabs(F->L[k][0][j]) + 1e-300); } F->hs = (has >> 4) & 1; F->ts = F->hs ? R->sig[1] : 1.; }
static double lam(const RR *R, double t, int hi) { return hi ? R->a3[1] + R->op[1] * t : R->a3[0] + R->op[0] * t; }
static int val(const FC *F, int k, double a, double b, double *restrict o) { const RR *R = &F->R; if ((k == 2 || k == 7) && lam(R, a, 0) < 0) return 0; if ((k == 3 || k == 8) && lam(R, b, 1) > 0) return 0; if (k < 2) { a = a / R->sig[1]; b = b / R->sig[0]; }
  for (int i = 0; i < ND; i++) o[i] = 0; for (int n = 0; n < 5; n++) { double p = pow(a, n), q = pow(b, n); const double *c = F->L[k][n]; for (int i = 0; i < ND; i++) o[i] = o[i] + (c[i] >= 0 ? c[i] * p : c[i] * q); } const double *s = F->sc[k]; for (int i = 0; i < ND; i++) o[i] = o[i] - s[i]; return 1; }
static int any(const double *o) { int n = 0; for (int i = 0; i < ND; i++) n += o[i] > 0; return n; }
static int amax(const double *o) { int b = 0; if (isnan(o[0])) return 0; for (int k = 1; k < ND; k++) { if (isnan(o[k])) return k; if (o[k] > o[b]) b = k; } return b; }
static double sq(double x) { return pow(x, 2); }
static double U2(const double *b) { return pmax(sq(b[0]), sq(b[1])) + pmax(sq(b[2]), sq(b[3])); }
static double dz(double l, double h) { double m = 0; if (l > m) m = l; if (-h > m) m = -h; return m; }
static double L2(const double *b) { return sq(dz(b[0], b[1])) + sq(dz(b[2], b[3])); }
static void lin(const double *p, const double *q, double a, double b, double *o) { o[0] = pmin(p[0] + q[0] * a, p[0] + q[0] * b); o[1] = pmax(p[1] + q[1] * a, p[1] + q[1] * b); o[2] = pmin(p[2] + q[2] * a, p[2] + q[2] * b); o[3] = pmax(p[3] + q[3] * a, p[3] + q[3] * b); }
static int size(const RR *R, int k, double a, double b) { double s[4], h[4], d[4], n[4]; lin(R->a3, R->op, a, b, s); lin(R->H0, R->H1, a, b, h); ng(R->K1, n); lin(n, R->K2, a, b, d); if (k == 5) return L2(R->m5) * L2(s) * pow(L2(h), 3) > pow(b, 6) * pow(U2(d), 3); return U2(R->m5) * U2(s) * pow(U2(h), 3) < pow(a, 6) * pow(L2(d), 3); }
static double u1(const double *b) { return pmax(fabs(b[0]), fabs(b[1])) + pmax(fabs(b[2]), fabs(b[3])); }
static int sizeT(const RR *R, double T) { if (T <= 0) return 0; const double *b = R->K2; double l = pmax(pmax(pmax(b[0], -b[1]), b[2]), -b[3]), k = l - u1(R->K1) / T; return k > 0 && u1(R->m5) * (u1(R->a3) / pow(T, 3) + u1(R->op) / pow(T, 2)) * pow(u1(R->H0) / T + u1(R->H1), 3) < pow(k, 3); }
static double reach(const FC *F, int k, double a, int *d) { double v[ND], x = a != 0 ? a * (1 + 1e-6) : 1e-7 * F->ts, y = pmax(pmax(a * 1e4, 1e6 * F->ts), 1e4); *d = 0;
  if (k == 3 || k == 8) y = pmin(y, -F->R.a3[1] / pmax(F->R.op[1], 1e-300));
  if (k == 5 || k == 6) { if (a > 0) y = pmin(y, a * 3); if (k == 6 && a <= 0) return a; x = a != 0 ? a * 1.002 : 1e-7 * F->ts; if (y <= x || !size(&F->R, k, a, x)) return a; for (int i = 0; i < 30; i++) { double m = sqrt(x * y); if (size(&F->R, k, a, m)) x = m; else y = m; } return x; }
  if (y <= x) return a; if (!val(F, k, a, x, v) || !any(v)) return a; for (int i = 0; i < 40; i++) { double m = sqrt(x * y); if (val(F, k, a, m, v) && any(v)) x = m; else y = m; } val(F, k, a, x, v); *d = amax(v); return x; }
/* candidates of a last ray in the order of FC.tails; returns their number */
int dc_tails(const FC *F, double a, int *kd, int *dd) { int n = 0; for (int i = 0; i < F->nk; i++) { int k = F->k[i], I[ND], m = 0; if (k == 3 || k == 8 || ((k == 2 || k == 7) && lam(&F->R, a, 0) < 0)) continue; double T = k < 2 ? a / F->R.sig[1] : a;
    for (int j = 0; j < ND; j++) { double h = F->L[k][4][j]; int ok = h >= 0; for (int c = 3; c > 0; c--) { h = h * T + F->L[k][c][j]; ok &= h >= 0; } h = h * T + F->L[k][0][j]; if (ok && h > F->sc[k][j]) I[m++] = j; } if (m) { kd[n] = k; dd[n++] = I[m / 2]; } }
  if (sizeT(&F->R, a)) { kd[n] = 6; dd[n++] = 0; } return n; }
double dc_best(const FC *F, double a, int *kd, int *dd) { double b = 0; int f = 1; for (int i = 0; i < F->nk + 2; i++) { int k = i < F->nk ? F->k[i] : 5 + i - F->nk, d; double x = reach(F, k, a, &d); if (f || x > b) { b = x; *kd = k; *dd = d; f = 0; } } return b; }
/* number of segments (the last one is the ray) or 0; *ra = where it ends */
int dc_cover(const FC *F, double *b, int *kd, int *dd, double *ra) { double a = 0; int n = 0, tk[10], td[10]; while (n < 40) { if (dc_tails(F, a, tk, td)) { b[n] = -1; kd[n] = tk[0]; dd[n] = td[0]; *ra = a; return n + 1; } int k, d; double x = dc_best(F, a, &k, &d); if (x <= a * 1.005 || x <= 0) { *ra = a; return 0; } b[n] = x; kd[n] = k; dd[n++] = d; a = x; } *ra = a; return 0; }
