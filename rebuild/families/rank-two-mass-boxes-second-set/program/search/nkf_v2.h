#ifndef NKF_V2
#define NKF_V2
#include <complex.h>
#include <math.h>
typedef double complex nkc; typedef struct { nkc v, s[5]; double r, l, a; } nkj;
static double NK_SL = 1.01;
static inline double nk_hy(double x, double y) { return sqrt(x * x + y * y); }
static inline double nk_ab(nkc z) { double x = creal(z), y = cimag(z); return sqrt(x * x + y * y); }
static inline void nk_fin(nkj *j, const double *H) { double l = 0; for (int i = 0; i < 5; i++) l += nk_ab(j->s[i]) * H[i]; j->l = l; j->a = nk_ab(j->v); }
static inline void nk_mul(nkj *o, const nkj *x, const nkj *y, const double *H) { nkj z; z.v = x->v * y->v; for (int i = 0; i < 5; i++) z.s[i] = x->s[i] * y->v + x->v * y->s[i]; z.r = x->a * y->r + y->a * x->r + (x->l + x->r) * (y->l + y->r); nk_fin(&z, H); *o = z; }
static const int NK_A[6] = {0, 0, 0, 1, 1, 2}, NK_B[6] = {1, 2, 3, 2, 3, 3};
static inline int nk_sb(int cl, int i, int j) { int k = i < j ? (i == 0 ? j - 1 : i == 1 ? j + 1 : 5) : (j == 0 ? i - 1 : j == 1 ? i + 1 : 5), b = (cl >> (5 - k)) & 1; return i < j ? b : !b; }
static int nk_minors(int cl, int ch, const double *c, const double *h, nkj *E, double *H) {
  nkc W = c[3] + I * c[4], V = c[5] + I * c[6], p[4]; int iw = ch == 0 ? 2 : 1, iv = ch == 2 ? 2 : 3; p[0] = 0; p[ch + 1] = 1; p[iw] = W; p[iv] = V; H[0] = nk_hy(h[3], h[4]); H[1] = nk_hy(h[5], h[6]); for (int i = 0; i < 3; i++) H[2 + i] = h[i]; double m[4] = {c[0], c[1], c[2], 1};
  nkj q[4], R[4]; for (int i = 0; i < 4; i++) { q[i].v = R[i].v = 0; q[i].r = R[i].r = 0; for (int k = 0; k < 5; k++) q[i].s[k] = R[i].s[k] = 0; }
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (j != i) { nkc d = p[i] - p[j]; double sw = (i == iw) - (j == iw), sv = (i == iv) - (j == iv), r = fabs(sw) * H[0] + fabs(sv) * H[1], a = nk_ab(d); if (a <= r) return 0;
    nkc u = 1 / (d * d), t = -2 * u / d; double ur = r * r * (3 * a + 2 * r) / (a * a * a * (a - r) * (a - r)), ul = nk_ab(t) * r, hj = j < 3 ? h[j] : 0, sg = nk_sb(cl, i, j) ? -1 : 1;
    q[i].v += m[j] * d; q[i].s[0] += m[j] * sw; q[i].s[1] += m[j] * sv; if (j < 3) q[i].s[2 + j] += d; q[i].r += hj * r;
    R[i].v += sg * m[j] * u; R[i].s[0] += sg * m[j] * t * sw; R[i].s[1] += sg * m[j] * t * sv; if (j < 3) R[i].s[2 + j] += sg * u; R[i].r += m[j] * ur + hj * (ul + ur); }
  for (int i = 0; i < 4; i++) { nk_fin(q + i, H); nk_fin(R + i, H); }
  for (int e = 0; e < 6; e++) { nkj x, y; int a = NK_A[e], b = NK_B[e]; nk_mul(&x, R + a, q + b, H); nk_mul(&y, R + b, q + a, H); E[e].v = x.v - y.v; for (int k = 0; k < 5; k++) E[e].s[k] = x.s[k] - y.s[k]; E[e].r = x.r + y.r; nk_fin(E + e, H); }
  return 1; }
static double nk_best(int cl, int ch, const double *c, const double *h, int *code) {
  nkj E[6]; double H[5], best = -9; *code = -1; if (!nk_minors(cl, ch, c, h, E, H)) return -99; int z = 0;
  for (int x = 0; x < 6; x++) for (int y = x + 1; y < 6; y++, z++) for (int k = 0; k < 2; k++) { int o = 1 - k; nkc b1 = E[y].s[o], b2 = -E[x].s[o], D = b1 * E[x].s[k] + b2 * E[y].s[k]; if (D == 0) continue; nkc iD = 1 / D; double aD = nk_ab(iD), rest = (nk_ab(b1) * E[x].r + nk_ab(b2) * E[y].r) * aD * NK_SL; nkc v = (b1 * E[x].v + b2 * E[y].v) * iD; double hr = h[3 + 2 * k], hi = h[4 + 2 * k];
      double mr = 0, mi = 0; for (int j = 0; j < 3; j++) { nkc t = (b1 * E[x].s[2 + j] + b2 * E[y].s[2 + j]) * iD; mr += fabs(creal(t)) * H[2 + j]; mi += fabs(cimag(t)) * H[2 + j]; }
      double a = (fabs(creal(v)) - hr - rest - mr) / hr, b = (fabs(cimag(v)) - hi - rest - mi) / hi; if (a > best) { best = a; *code = 4 * z + 2 * k; } if (b > best) { best = b; *code = 4 * z + 2 * k + 1; } }
  return best; }
#endif
