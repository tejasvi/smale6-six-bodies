#include "linleaf_v1.c"
static reg R_(reg a) { reg z; re_(&z, &a); return z; }
static reg C_J(reg a) { reg z; conj_(&z, &a); return z; }
static reg pick_(int q, const reg *t) { return q == 0 ? A_(A_(t[0], t[1]), t[2]) : G_(1, t[q - 1]); }
static double mrg_(const reg *x) { if (x->g >= GX) return 0; double a = (double)x->d[5], b = (double)x->d[11]; return sqrt(a * a + b * b) / ((double)x->S + (double)x->r + 1); }
int mk_try(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, int *p, double *mg) {
  lset(ch, lo, hi); const reg *m = LB.m, *P = LB.p; const int xa = ch == 0 ? 2 : 1, xb = ch == 2 ? 2 : 3; struct { reg rr, a1, a2, qr, b1, b2; } w[4];
  for (int i = 0; i < 4; i++) { int o[3], q1, q2; for (int e = 0; e < 3; e++) o[e] = e < i ? e : e + 1; q1 = xa == i ? 0 : xa < i ? xa + 1 : xa; q2 = xb == i ? 0 : xb < i ? xb + 1 : xb; reg d[3], v[3], W[3], r[3], g[3], M[3]; for (int e = 0; e < 3; e++) { int s = sb_(cl, i, o[e]); M[e] = m[o[e]]; d[e] = S_(P[i], P[o[e]]); v[e] = I_(d[e]); W[e] = Q_(v[e]); r[e] = G_(s, M_(M[e], R_(W[e]))); g[e] = G_(s, M_(M[e], R_(M_(W[e], C_J(v[e]))))); }
    w[i].rr = A_(A_(r[0], r[1]), r[2]); w[i].a1 = pick_(q1, g); w[i].a2 = pick_(q2, g); w[i].qr = R_(A_(A_(M_(M[0], d[0]), M_(M[1], d[1])), M_(M[2], d[2]))); w[i].b1 = pick_(q1, M); w[i].b2 = pick_(q2, M); }
  static const int CE[6] = {2, 1, 1, 0, 0, 0}, DE[6] = {3, 3, 2, 3, 2, 1}; reg L[6][2]; for (int y = 0; y < 6; y++) { int c = CE[y], d = DE[y]; for (int x = 0; x < 2; x++) { reg ac = x ? w[c].a2 : w[c].a1, bc = x ? w[c].b2 : w[c].b1, ad = x ? w[d].a2 : w[d].a1, bd = x ? w[d].b2 : w[d].b1; L[y][x] = S_(A_(M_(w[c].rr, bd), D_(M_(ad, w[c].qr))), A_(M_(w[d].rr, bc), D_(M_(ac, w[d].qr)))); } }
  double best = 0; int n = 0, hit = -1; for (int y = 0; y < 6; y++) for (int z = y + 1; z < 6; z++, n++) { reg D = S_(M_(L[y][0], L[z][1]), M_(L[y][1], L[z][0])); double g = mrg_(&D); if (test_(&D, 2)) { if (hit < 0 || g > best) hit = n; } if (g > best) best = g; } *mg = best; *p = hit; return hit >= 0; }
int mk_try64(int cl, int ch, const unsigned __int128 *lo, const unsigned __int128 *hi, int *p, double *mg) { unsigned __int128 a[7], b[7]; for (int i = 0; i < 7; i++) { a[i] = lo[i] << 32; b[i] = hi[i] << 32; } return mk_try(cl, ch, a, b, p, mg); }
