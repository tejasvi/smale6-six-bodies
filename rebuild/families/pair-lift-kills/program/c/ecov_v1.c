/*


 */
#include <math.h>
#include <string.h>
#include <stdint.h>
typedef __float128 Q; typedef __int128 i128; typedef unsigned long long u64;
#define ND 64
#define NP 125
typedef union { Q q; struct { u64 lo, hi; } b; } QU;
static double V0[ND], V1[ND], VN[ND]; static int I0[ND], I1[ND]; static __thread int unsure;
void ec_init(const int *vt) { for (int k = 0; k < ND; k++) { I0[k] = vt[2 * k]; I1[k] = vt[2 * k + 1]; V0[k] = I0[k]; V1[k] = I1[k]; VN[k] = fabs(V0[k]) + fabs(V1[k]); } }
static inline Q qabs(Q x) { return x < 0 ? -x : x; }
static inline int qexp(Q x) { QU u; u.q = x; int e = (int)((u.b.hi >> 48) & 0x7fff); return e ? e - 16383 : -20000; }
static inline Q qp2(int e) { if (e < -16000 || e > 16000) { unsure = 1; e = 0; } QU u; u.b.lo = 0; u.b.hi = (u64)(e + 16383) << 48; return u.q; }
static inline Q qmax(Q a, Q b) { return a > b ? a : b; }
static inline Q qmin(Q a, Q b) { return a < b ? a : b; }
static double l2(Q x) { int e = qexp(x); return e + log2((double)(x * qp2(-e))); }
static double ff(Q x) { if (x == 0) return 0.; int e = qexp(x); if (e < -989 || e > 988) { double q = l2(qabs(x)); if (!(-990 < q && q < 990)) return q > 0 ? (x > 0 ? 1e300 : -1e300) : (x > 0 ? 0. : -0.); } return (double)x; }
static double third(Q q, Q c) { double z = (q != 0 ? 2 * l2(q) / 3 : -3000.) + (c != 0 ? l2(c) : -3000.); return pow(2., fmin(900., fmax(-900., z))); }
typedef struct { int j, e, h5, hr4, nP[2]; Q B[7][4], P4[4], S[3][4], C, uA, O5[4][4], uW, l3, uS[3], uQ[2];
  double p4[ND], fW[3], fq[2], r4[2], X[ND], Qp[ND], Qm[ND], g[ND], Sp[3][ND], Sm[3][ND], P[2][5][ND], o5[4][ND]; } ROW;
static Q uB(const Q *b) { return qmax(qabs(b[0]), qabs(b[1])) + qmax(qabs(b[2]), qabs(b[3])); }
static Q lBn(const Q *b) { Q m = 0; m = qmax(m, b[0]); m = qmax(m, -b[1]); m = qmax(m, b[2]); return qmax(m, -b[3]); }
static Q mxa(int n, const Q (*b)[4]) { Q m = 1e-400Q; for (int i = 0; i < n; i++) for (int k = 0; k < 4; k++) m = qmax(m, qabs(b[i][k])); return m; }
static void lo(const Q *b, Q c, int sg, double *o) { double x[4]; for (int i = 0; i < 4; i++) x[i] = ff(b[i] / c); double s = sg; for (int k = 0; k < ND; k++) { double p = s * V0[k] * x[0], q = s * V0[k] * x[1], r = s * V1[k] * x[2], t = s * V1[k] * x[3]; o[k] = (p < q ? p : q) - (r > t ? r : t); } }
/* ERow.__init__; B, P4, S, C, uA, O5, FH and uH given */
static void setrow(ROW *r, const Q *FH, Q uH) { Q f = uB(FH), l = lBn(FH); r->uW = f * uH * uH; r->l3 = l * l * l; for (int i = 0; i < 3; i++) r->uS[i] = uB(r->S[i]); r->uQ[0] = uB(r->B[1]); r->uQ[1] = r->j ? uB(r->B[2]) : 0;
  Q m = mxa(4, (const Q(*)[4])(r->B + 3)), mx = mxa(1, (const Q(*)[4])r->B), mp = mxa(1, (const Q(*)[4])&r->P4); lo(r->P4, mp, 1, r->p4); for (int i = 0; i < 3; i++) r->fW[i] = ff(r->uW * r->uS[i] / mp);
  r->hr4 = r->l3 != 0;
  if (r->j == 0) { r->fq[0] = third(r->uQ[0], r->C / m); if (r->hr4) r->r4[0] = ff(r->uQ[0] / r->l3); lo(r->B[0], mx, 1, r->X); lo(r->B[1], mx, 1, r->Qp); lo(r->B[1], mx, -1, r->Qm); lo(r->B[3], m, 1, r->g); for (int i = 0; i < 3; i++) { lo(r->B[4 + i], m, 1, r->Sp[i]); lo(r->B[4 + i], m, -1, r->Sm[i]); } }
  else { r->fq[0] = third(r->uQ[0], r->C * r->uA / m); r->fq[1] = r->uQ[0] != 0 ? ff(r->uQ[1] / r->uQ[0]) : 0.; if (r->hr4) { r->r4[0] = ff(r->uQ[0] / r->l3); r->r4[1] = ff(r->uQ[1] / r->l3); }
    r->nP[0] = 5; r->nP[1] = 4; lo(r->B[0], mx, 1, r->P[0][0]); memset(r->P[0][1], 0, sizeof r->P[0][1]); memset(r->P[0][2], 0, sizeof r->P[0][2]); lo(r->B[1], mx, -1, r->P[0][3]); lo(r->B[2], mx, -1, r->P[0][4]); lo(r->B[3], m, -1, r->P[1][0]); lo(r->B[4], m, 1, r->P[1][1]); lo(r->B[5], m, -1, r->P[1][2]); lo(r->B[6], m, -1, r->P[1][3]); }
  if (r->h5) { Q m5 = mxa(4, (const Q(*)[4])r->O5); lo(r->O5[0], m5, 1, r->o5[0]); for (int i = 1; i < 4; i++) lo(r->O5[i], m5, -1, r->o5[i]); } }
#define W(l, p, q) ((l) >= 0 ? (l) * (p) : (l) * (q))
/* fl2: float lower bounds for all directions; ga < 0 = not given; 0 = None */
static int fl(const ROW *r, int kd, double a, double b, int hg, double ga, double gb, double *restrict o) {
  double f0 = 0, f1 = 0; int g = 0, hf = 0;
  if (hg) { hf = 1; if (a < 1. || gb < ga) { f0 = gb; f1 = ga; g = -1; } else { f0 = ga; f1 = gb; g = 1; } }
  else if (r->j == 0) { if (r->e > 0) { hf = 1; f0 = a + 1; f1 = b + 1; g = 1; } else if (b <= 1) { hf = 1; f0 = 1 - b; f1 = 1 - a; g = -1; } else if (a >= 1) { hf = 1; f0 = a - 1; f1 = b - 1; g = 1; } }
  if (kd == 4) { if (!r->hr4) return 0; double v; if (r->j) v = 1. - (r->r4[0] + r->r4[1] * b) * pow(b, 3); else { if (!hf) return 0; v = 1. - r->r4[0] * f1 * pow(b, 3); } for (int k = 0; k < ND; k++) o[k] = v; return 1; }
  if (kd == 2) { double p = pow(a, 4), q = pow(b, 4), c = r->fW[0] + r->fW[1] * b + r->fW[2] * b * b; for (int k = 0; k < ND; k++) o[k] = W(r->p4[k], p, q) - VN[k] * c; return 1; }
  if (kd == 5) { if (!r->h5) return 0; double p = pow(a, 4), q = pow(b, 4), a2 = a * a, b2 = b * b; for (int k = 0; k < ND; k++) o[k] = W(r->o5[0][k], p, q) + r->o5[1][k] + W(r->o5[2][k], a, b) + W(r->o5[3][k], a2, b2); return 1; }
  if (kd == 3) {
    if (r->j) { double w = pow(1. + r->fq[1] * b, 2 / 3.), a2 = a * a, b2 = b * b, q0 = r->fq[0]; for (int k = 0; k < ND; k++) o[k] = r->P[1][1][k] + W(r->P[1][2][k], a, b) + W(r->P[1][3][k], a2, b2) - VN[k] * q0 * w * 1.002 * b; return 1; }
    if (!hf) return 0; const double (*S)[ND] = g > 0 ? r->Sm : r->Sp; double w = pow(f1, 5 / 3.), p = a * f0, q = b * f1, q0 = r->fq[0]; for (int k = 0; k < ND; k++) o[k] = r->g[k] + W(S[1][k], f0, f1) + W(S[2][k], p, q) - VN[k] * q0 * w * 1.002 * b; return 1; }
  if (r->j) { for (int k = 0; k < ND; k++) o[k] = 0; for (int i = 0; i < r->nP[kd]; i++) { double p = pow(a, i), q = pow(b, i); const double *l = r->P[kd][i]; for (int k = 0; k < ND; k++) o[k] = o[k] + W(l[k], p, q); } return 1; }
  if (!hf) return 0;
  if (kd == 0) { const double *l = g > 0 ? r->Qm : r->Qp; double p = pow(a, 3) * f0, q = pow(b, 3) * f1; for (int k = 0; k < ND; k++) o[k] = r->X[k] + W(l[k], p, q); return 1; }
  const double (*S)[ND] = g > 0 ? r->Sm : r->Sp; double p1 = a * f0, q1 = b * f1, p2 = a * a * f0, q2 = b * b * f1; for (int k = 0; k < ND; k++) o[k] = W(r->g[k], a, b) + W(S[0][k], f0, f1) + W(S[1][k], p1, q1) + W(S[2][k], p2, q2); return 1; }
static int any(const double *o) { int n = 0; for (int k = 0; k < ND; k++) n += o[k] > 1e-9; return n; }
static int amax(const double *o) { int b = 0; if (isnan(o[0])) return 0; for (int k = 1; k < ND; k++) { if (isnan(o[k])) return k; if (o[k] > o[b]) b = k; } return b; }
/* values with a bound of the size of the terms */
typedef struct { Q v, t; } Vmid;
static const Q EPS = 0x1p-70Q;
static int sg(Vmid x) { if (x.t == 0) return 0; if (x.v > EPS * x.t) return 1; if (x.v < -EPS * x.t) return -1; unsure = 1; return 0; }
static Vmid relo(int s, int k, const Q *b) { Q x = s * I0[k], y = s * I1[k], p = x * b[0], q = x * b[1], r = y * b[2], t = y * b[3], l = qmin(p, q), h = qmax(r, t); return (Vmid){l - h, qmax(qabs(p), qabs(q)) + qmax(qabs(r), qabs(t))}; }
static Vmid wg(Vmid l, Q p, Q q) { return (Vmid){l.v >= 0 ? l.v * p : l.v * q, l.t * q}; }
static Vmid ad(Vmid a, Vmid b) { return (Vmid){a.v + b.v, a.t + b.t}; }
static Vmid sc(Vmid a, Q c) { return (Vmid){a.v * c, a.t * qabs(c)}; }
static Vmid sb(Vmid a, Q c) { return (Vmid){a.v - c, a.t + qabs(c)}; }
static Q cbrt_up(Q x) { if (x <= 0) return 0; double y = (double)x, r = y < 1e300 && y > 1e-300 ? pow(y, 1 / 3.) : 0; if (r == 0) { r = l2(x) / 3; if (r > 1000 || r < -1000) { unsure = 1; return 0; } r = exp(l2(x) * M_LN2 / 3); } r *= 1.0005; int f; frexp(r, &f); int e = 24 - f; Q u = (Q)(floor(ldexp(r, e)) + 1) * qp2(-e); if (u * u * u < x) unsure = 1; return u; }
static int fac(const ROW *r, Q a, Q b, Q *f0, Q *f1) { if (r->e > 0) { *f0 = a + 1; *f1 = b + 1; return 1; } if (b <= 1) { *f0 = 1 - b; *f1 = 1 - a; return -1; } if (a >= 1) { *f0 = a - 1; *f1 = b - 1; return 1; } return 0; }
static int seg(const ROW *r, int kd, int k, Q a, Q b) { if (!(a < b)) return 0; Q vn = (Q)VN[k], f0 = 0, f1 = 0; int g = 0; if (!r->j) g = fac(r, a, b, &f0, &f1);
  if (kd == 4) { Q w; if (r->j) w = (r->uQ[0] + r->uQ[1] * b) * b * b * b; else { if (!g) return 0; w = r->uQ[0] * f1 * b * b * b; } return sg((Vmid){r->l3 - w, r->l3 + w}) > 0; }
  if (kd == 2) return sg(sb(wg(relo(1, k, r->P4), a * a * a * a, b * b * b * b), vn * r->uW * (r->uS[0] + r->uS[1] * b + r->uS[2] * b * b))) > 0;
  if (kd == 5) return r->h5 && sg(ad(ad(ad(wg(relo(1, k, r->O5[0]), a * a * a * a, b * b * b * b), relo(-1, k, r->O5[1])), wg(relo(-1, k, r->O5[2]), a, b)), wg(relo(-1, k, r->O5[3]), a * a, b * b))) > 0;
  if (kd == 3) {
    if (r->j) { Q q = r->uQ[0] + r->uQ[1] * b, u = cbrt_up(q * q); return sg(sb(ad(ad(relo(1, k, r->B[4]), wg(relo(-1, k, r->B[5]), a, b)), wg(relo(-1, k, r->B[6]), a * a, b * b)), vn * r->C * r->uA * u * b)) > 0; }
    if (!g) return 0; Q q = r->uQ[0] * f1, u = cbrt_up(q * q); int s = g > 0 ? -1 : 1; return sg(sb(ad(ad(relo(1, k, r->B[3]), wg(relo(s, k, r->B[5]), f0, f1)), wg(relo(s, k, r->B[6]), a * f0, b * f1)), vn * r->C * f1 * u * b)) > 0; }
  if (r->j) { if (kd == 0) return sg(ad(ad(relo(1, k, r->B[0]), wg(relo(-1, k, r->B[1]), a * a * a, b * b * b)), wg(relo(-1, k, r->B[2]), a * a * a * a, b * b * b * b))) > 0;
    return sg(ad(ad(ad(relo(-1, k, r->B[3]), wg(relo(1, k, r->B[4]), a, b)), wg(relo(-1, k, r->B[5]), a * a, b * b)), wg(relo(-1, k, r->B[6]), a * a * a, b * b * b))) > 0; }
  if (!g) return 0; int s = g > 0 ? -1 : 1;
  if (kd == 0) return sg(ad(relo(1, k, r->B[0]), wg(relo(s, k, r->B[1]), a * a * a * f0, b * b * b * f1))) > 0;
  return sg(ad(ad(ad(wg(relo(1, k, r->B[3]), a, b), wg(relo(s, k, r->B[4]), f0, f1)), wg(relo(s, k, r->B[5]), a * f0, b * f1)), wg(relo(s, k, r->B[6]), a * a * f0, b * b * f1))) > 0; }
static int tl(const ROW *r, int kd, int k, Q a) {
  if (r->j) { Vmid P[5], h; int n; if (kd == 0) { n = 5; P[0] = relo(1, k, r->B[0]); P[1] = P[2] = (Vmid){0, 0}; P[3] = relo(-1, k, r->B[1]); P[4] = relo(-1, k, r->B[2]); } else { n = 4; P[0] = relo(-1, k, r->B[3]); P[1] = relo(1, k, r->B[4]); P[2] = relo(-1, k, r->B[5]); P[3] = relo(-1, k, r->B[6]); }
    h = P[n - 1]; for (int i = n - 2; i > 0; i--) { if (sg(h) < 0) return 0; h = ad(P[i], sc(h, a)); } return sg(h) >= 0 && sg(ad(P[0], sc(h, a))) > 0; }
  if (r->e < 0 && a < 1) return 0;
  if (kd == 0) { Vmid q = relo(-1, k, r->B[1]); return sg(q) >= 0 && sg(ad(relo(1, k, r->B[0]), sc(q, a * a * a * (a + r->e)))) > 0; }
  Vmid h = relo(-1, k, r->B[6]); if (sg(h) < 0) return 0; h = ad(relo(-1, k, r->B[5]), sc(h, a)); if (sg(h) < 0) return 0; h = ad(relo(-1, k, r->B[4]), sc(h, a)); Vmid g = relo(1, k, r->B[3]); return sg(h) >= 0 && sg(ad(g, h)) >= 0 && sg(ad(sc(ad(g, h), a), sc(h, r->e))) > 0; }
static int tails(const ROW *r, double a, int *okd, int *ok) { int n = 0;
  for (int kd = 1; kd >= 0; kd--) { int I[ND], m = 0;
    if (r->j) { const double (*P)[ND] = r->P[kd]; int L = r->nP[kd]; for (int k = 0; k < ND; k++) { double h = P[L - 1][k]; int o = h >= 0; for (int i = L - 2; i > 0; i--) { h = P[i][k] + a * h; o &= h >= 0; } o &= P[0][k] + a * h > 1e-9; if (o) I[m++] = k; } }
    else { if (r->e < 0 && a < 1) continue;
      if (kd == 0) { double c = pow(a, 3) * (a + r->e); for (int k = 0; k < ND; k++) if (r->Qm[k] >= 0 && r->X[k] + r->Qm[k] * c > 1e-9) I[m++] = k; }
      else for (int k = 0; k < ND; k++) { double h = r->Sm[2][k]; int o = h >= 0; h = r->Sm[1][k] + a * h; o &= h >= 0; h = r->Sm[0][k] + a * h; o &= h >= 0; o &= r->g[k] + h >= 0 && a * (r->g[k] + h) + r->e * h > 1e-9; if (o) I[m++] = k; } }
    if (m) { okd[n] = kd; ok[n++] = I[m / 2]; } }
  return n; }
typedef struct { int n, kd[30], k[30], tkd, tk; Q b[30]; } COV;
/* ERow.cover: 1 = cover found (c), 0 = none; *reach */
static int cover(const ROW *r, COV *c, double *reach) { double a = 0., v[ND]; Q aF = 0; int z1 = r->j == 0 && r->e < 0; c->n = 0;
  while (c->n < 30) { int tk[2], tz[2], nt = tails(r, a, tk, tz); for (int i = 0; i < nt; i++) if (tl(r, tk[i], tz[i], aF)) { c->tkd = tk[i]; c->tk = tz[i]; *reach = a; return !unsure; }
    int cap = z1 && aF < 1, hg = z1; double ga = cap ? (double)(1 - aF) : 0., gp = z1 && !cap ? (double)(aF - 1) : 0.; double L, H; if (cap) { L = 1e-14; H = 1. - 1e-3; } else { L = z1 ? gp * 1e-3 + 1e-16 : a != 0. ? a * 1e-3 : 1e-9; H = fmax(a * 1e5, 1e8); }
#define VAL(kd, u) (cap ? fl(r, kd, a, 1. - ga * (u), 1, ga, ga * (u), v) : fl(r, kd, a, a + (u), hg, gp, gp + (u), v))
    static const int KD[6] = {4, 0, 1, 3, 2, 5}; int bkd = -1, bk = 0; double bg = 0., bu = 0.;
    for (int q = 0; q < 6; q++) { int kd = KD[q]; double u, gain; if (kd == 5 && !r->h5) continue;
      if (cap) { if (fl(r, kd, a, 1., 1, ga, 0., v) && any(v)) u = 0.; else { if (!VAL(kd, H) || !any(v)) continue; double x = H, y = L; for (int i = 0; i < 40; i++) { double m = sqrt(x * y); VAL(kd, m); if (any(v)) x = m; else y = m; } u = x; } gain = -u; }
      else { if (!VAL(kd, L) || !any(v)) continue; VAL(kd, H); if (any(v)) u = H; else { double x = L, y = H; for (int i = 0; i < 45; i++) { double m = sqrt(x * y); VAL(kd, m); if (any(v)) x = m; else y = m; } u = x; } gain = u; }
      if (bkd < 0 || gain > bg + fabs(bg) * (kd < 2 || kd == 4 ? 0. : .05)) { if (u != 0.) VAL(kd, u); else fl(r, kd, a, 1., 1, ga, 0., v); bg = gain; bkd = kd; bk = amax(v); bu = u; } }
    *reach = a; if (bkd < 0) return 0; int done = 0; double u = bu; Q bF = 0; static const double SH[6] = {0., 1e-3, 1e-2, .05, .2, .5};
    for (int q = 0; q < 6; q++) { double s = SH[q], w; int f;
      if (cap) { if (u == 0.) { if (s > 0.) break; bF = 1; } else { w = s != 0. ? u + (1. - u) * s : u * 1.002; w = ga * w; frexp(w, &f); int e = 14 - f; Q t = (Q)(floor(ldexp(w, e)) + 1) * qp2(-e); bF = 1 - t; if (1 - bF != t) unsure = 1; } }
      else { if (s == 0.) continue; w = u * (1 - s); frexp(w, &f); int e = 14 - f; Q st = (Q)floor(ldexp(w, e)) * qp2(-e); bF = aF + st; if (bF - aF != st) unsure = 1; frexp((double)bF, &f); int E = 22 - f; if (E < 0) E = 0; Q x = bF * qp2(E); if (x >= 0x1p100Q) unsure = 1; Q qq = (Q)(i128)x * qp2(-E); if (qq > aF + st / 2) bF = qq; }
      if (unsure) return 0; if (bF > aF && seg(r, bkd, bk, aF, bF)) { done = 1; break; } if (unsure) return 0; }
    if (!done) return 0; c->b[c->n] = bF; c->kd[c->n] = bkd; c->k[c->n++] = bk; a = (double)bF; aF = bF; *reach = a; }
  return 0; }
/* the exact rows of a run (tryrows): H = centres and radii (re, im, rr, ri) of the slots from n0 on, ex = exponents of all slots. S = slots {n, TH, FS, H_, OFS, Gp}. 1 = cover, 0 = none, 2 = first number of slot n + 3 not positive (row 0), 3 = unsure */
static void hv(const i128 *H, const int *ex, int n0, int k, Q *o) { const i128 *h = H + 4 * (size_t)(k - n0); Q s = qp2(-64 - ex[k]); o[0] = (Q)(h[0] - h[2]) * s; o[1] = (Q)(h[0] + h[2]) * s; o[2] = (Q)(h[1] - h[3]) * s; o[3] = (Q)(h[1] + h[3]) * s; }
static void imul(Q a, Q b, Q c, Q d, Q *l, Q *h) { Q p = a * c, q = a * d, r = b * c, s = b * d; *l = qmin(qmin(p, q), qmin(r, s)); *h = qmax(qmax(p, q), qmax(r, s)); }
static void rmul(const Q *A, const Q *B, Q *o) { Q p0, p1, q0, q1, r0, r1, t0, t1; imul(A[0], A[1], B[0], B[1], &p0, &p1); imul(A[2], A[3], B[2], B[3], &q0, &q1); imul(A[0], A[1], B[2], B[3], &r0, &r1); imul(A[2], A[3], B[0], B[1], &t0, &t1); o[0] = p0 - q1; o[1] = p1 - q0; o[2] = r0 + t0; o[3] = r1 + t1; }
int ec_row(int j, int e, const int *S, const i128 *H, const int *ex, int n0, int *nseg, int *kd, int *kk, i128 *bm, int *be, int *tail, double *reach) { static __thread ROW r; COV c; int n = S[0]; Q t[4], FH[4], a[4], b[4], h[4]; unsure = 0; r.j = j; r.e = e;
  if (j == 0) { hv(H, ex, n0, n + 3, t); if (t[0] <= 0) return 2; }
  static const int B0[7] = {9, 10, 10, 12, 13, 14, 15}, B1[7] = {7, 9, 10, 12, 13, 14, 15}; for (int i = 0; i < 7; i++) hv(H, ex, n0, n + (j ? B1[i] : B0[i]), r.B[i]); hv(H, ex, n0, n + 16, r.P4); hv(H, ex, n0, n + 17, FH); for (int i = 0; i < 3; i++) hv(H, ex, n0, n + (j ? 4 : 6) + i, r.S[i]);
  hv(H, ex, n0, S[1], a); hv(H, ex, n0, S[2], b); hv(H, ex, n0, n + 11, t); r.C = 3 * uB(a) * uB(b) * uB(t); hv(H, ex, n0, S[3], h); if (j) { hv(H, ex, n0, n + 1, t); r.uA = uB(t); }
  r.h5 = j == 0; if (r.h5) { Q w[4], u[4]; hv(H, ex, n0, S[4], a); rmul(a, h, u); rmul(h, h, b); rmul(u, b, w); hv(H, ex, n0, n + 10, a); hv(H, ex, n0, n + 2, b); rmul(a, b, u); hv(H, ex, n0, S[5], b); rmul(u, b, r.O5[0]); for (int i = 0; i < 3; i++) { hv(H, ex, n0, n + 6 + i, b); rmul(w, b, r.O5[1 + i]); } }
  setrow(&r, FH, uB(h)); if (unsure) return 3; int ok = cover(&r, &c, reach); if (unsure) return 3; if (!ok) return 0;
  *nseg = c.n; for (int i = 0; i < c.n; i++) { kd[i] = c.kd[i]; kk[i] = c.k[i]; int x = qexp(c.b[i]) - 112; be[i] = x; bm[i] = (i128)(c.b[i] * qp2(-x)); } tail[0] = c.tkd; tail[1] = c.tk; return 1; }
/* a row of the pre-test. A = values of 23 slots at the 125 points: n .. n + 17, OFS, H_, TH, FS, Gp. want: up to two pivots (good), first with the margin MW, then m. 1 = fine, 0 = none, 2 = tz, 3 = not finite, 4 = unsure */
typedef struct { double r, i; } CD;
static int hull(const CD *z, const CD *f, double m, Q *o) { double a = INFINITY, b = -INFINITY, c = INFINITY, d = -INFINITY; int bad = 0; for (int k = 0; k < NP; k++) { double x, y; if (f) { x = z[k].r * f[k].r - z[k].i * f[k].i; y = z[k].r * f[k].i + z[k].i * f[k].r; } else { x = z[k].r; y = z[k].i; } bad |= !(isfinite(x) && isfinite(y)); a = x < a ? x : a; b = x > b ? x : b; c = y < c ? y : c; d = y > d ? y : d; }
  double e = m * fmax(b - a, d - c) / 2; o[0] = a - e; o[1] = b + e; o[2] = c - e; o[3] = d + e; return !bad && isfinite(a - e) && isfinite(b + e) && isfinite(c - e) && isfinite(d + e); }
static inline CD cm(CD a, CD b) { return (CD){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline CD cinv(CD a) { if (fabs(a.r) >= fabs(a.i)) { double t = a.i / a.r, s = 1. / (a.r + a.i * t); return (CD){s, -t * s}; } double t = a.r / a.i, s = 1. / (a.i + a.r * t); return (CD){t * s, -s}; }
int ec_pre(int j, int e, const CD (*A)[NP], double m, double MW, int want, int *good, int *ngood, double *far) { static __thread ROW r; COV c; Q t[4], FH[4], h[4], a[4], b[4], A3[3][4], uTF, uH; CD w5[NP], x5[4][NP], ip[NP]; unsure = 0; r.j = j; r.e = e; *ngood = 0; *far = 0.; int fin = 1;
  if (j == 0) { if (!hull(A[3], 0, m, t)) return 3; if (t[0] <= 0) return 2; }
  static const int B0[3] = {9, 10, 10}, B1[3] = {7, 9, 10}; const int *BS = j ? B1 : B0; for (int i = 0; i < 3; i++) fin &= hull(A[BS[i]], 0, m, A3[i]);
  r.h5 = j == 0; if (r.h5) { for (int k = 0; k < NP; k++) { CD z = A[19][k]; w5[k] = cm(A[18][k], cm(z, cm(z, z))); x5[0][k] = cm(cm(A[10][k], A[2][k]), A[22][k]); for (int i = 0; i < 3; i++) x5[1 + i][k] = cm(w5[k], A[6 + i][k]); } for (int i = 0; i < 4; i++) fin &= hull(x5[i], 0, m, r.O5[i]); }
  fin &= hull(A[16], 0, m, r.P4) & hull(A[17], 0, m, FH) & hull(A[20], 0, m, a) & hull(A[21], 0, m, b) & hull(A[19], 0, m, h); for (int i = 0; i < 3; i++) fin &= hull(A[(j ? 4 : 6) + i], 0, m, r.S[i]); if (j) { fin &= hull(A[1], 0, m, t); r.uA = uB(t); } if (!fin) return 3; uTF = 3 * uB(a) * uB(b); uH = uB(h);
  int nr[5] = {6}, np = 1; double w[5] = {0.}; const CD *q4[5] = {0}; for (int p = 0; p < 4; p++) { const CD *x = A[(j ? 3 : 5) + p]; CD z = x[62]; if (!(hypot(z.r, z.i) > 0)) continue; z = cinv(z); double g = 0; int nan = 0; for (int k = 0; k < NP; k++) { CD y = cm(x[k], z); double d = hypot(y.r - 1, y.i); if (!isfinite(d)) nan = 1; g = d > g ? d : g; } if (nan || !(g < .9)) continue; int i = np++; g += 1e-9; while (i > 0 && w[i - 1] > g) { w[i] = w[i - 1]; nr[i] = nr[i - 1]; q4[i] = q4[i - 1]; i--; } w[i] = g; nr[i] = 7 + p; q4[i] = x; }
  int ok = 0; for (int im = want ? 0 : 1; im < 2; im++) { double mm = im ? m : MW;
    for (int p = 0; p < np; p++) { int sk = *ngood > 1; for (int i = 0; i < *ngood; i++) sk |= good[i] == nr[p]; if (sk) continue; double u, v; const CD *f = 0; if (!q4[p]) { u = 1.; v = 0.; } else { u = v = 0.; for (int k = 0; k < NP; k++) { ip[k] = cinv(q4[p][k]); u = fmax(u, fabs(ip[k].r)); v = fmax(v, fabs(ip[k].i)); } f = ip; }
      if (mm != m) { for (int i = 0; i < 3; i++) fin &= hull(A[BS[i]], 0, mm, r.B[i]); } else memcpy(r.B, A3, sizeof A3); for (int i = 0; i < 4; i++) fin &= hull(A[12 + i], f, mm, r.B[3 + i]); if (!fin || !isfinite(u + v)) return 3; r.C = uTF * (Q)(u + v); setrow(&r, FH, uH); if (unsure) return 4;
      double rc; int o = cover(&r, &c, &rc); if (unsure) return 4; if (o) { ok = 1; good[(*ngood)++] = nr[p]; } else *far = fmax(*far, rc); if (*ngood && !want) break; } }
  return ok; }
