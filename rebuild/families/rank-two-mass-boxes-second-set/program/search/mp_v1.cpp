#include <gmpxx.h>
typedef mpz_class Z; typedef unsigned __int128 u128;
static Z fr(u128 x) { Z a = (unsigned long)(x >> 64); a <<= 64; a += (unsigned long)x; return a; }
static Z fd(const Z &a, const Z &b) { Z q; if (b == 0) return q; mpz_fdiv_q(q.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return q; }
static Z up(const Z &n) { Z s = 1; if (n == 0) s <<= 1; else s <<= (mpz_sizeinbase(n.get_mpz_t(), 2) - 1) / 2 + 1; for (int i = 0; i < 4; i++) { s = ((s + fd(n, s)) >> 1) + 1; } return s; }
static Z mx0(const Z &a) { return a > 0 ? a : Z(0); }
struct rv { Z v, e; }; struct bd { Z c, h, x, y, r; };
static const int SH = 65;
static Z dv(const Z &a) { Z q; mpz_fdiv_q_2exp(q.get_mpz_t(), a.get_mpz_t(), SH); return q; }
static rv ad(const rv &a, const rv &b) { return {a.v + b.v, a.e + b.e}; } static rv sb_(const rv &a, const rv &b) { return {a.v - b.v, a.e + b.e}; } static rv sg(bool b, const rv &a) { return {b ? Z(-a.v) : a.v, a.e}; } static rv db(const rv &a) { return {2 * a.v, 2 * a.e}; }
static Z er(const rv &x, const rv &y) { return abs(x.v) * y.e + abs(y.v) * x.e + x.e * y.e; } static rv mu(const rv &x, const rv &y) { return {dv(x.v * y.v), 2 + dv(er(x, y))}; }
static int bt(int cl, int k) { return (cl >> (5 - k)) & 1; } static int pk(int i, int j) { return i == 0 ? j - 1 : i == 1 ? j + 1 : 5; } static bool sgb(int cl, int i, int j) { return i < j ? bt(cl, pk(i, j)) : !bt(cl, pk(j, i)); }
static const int EU[6] = {2, 1, 1, 0, 0, 0}, EV[6] = {3, 3, 2, 3, 2, 1};
struct cof { rv c[6][2]; bool ok; };
static void coefs(int cl, int ch, const u128 *lo, const u128 *hi, cof &K) {
  const Z O = Z(1) << 64; Z a[7], b[7]; for (int i = 0; i < 7; i++) { a[i] = fr(lo[i]); b[i] = fr(hi[i]); } auto nu = [](const Z &x, const Z &y) { return up(x * x + y * y); }; bd B[4]; const int f = ch + 1, w = ch == 0 ? 2 : 1, v = ch == 2 ? 2 : 3;
  B[0].x = 4 * O; B[0].y = 4 * O; B[0].r = 0; B[f].x = 6 * O; B[f].y = 4 * O; B[f].r = 0; B[w].x = a[3] + b[3]; B[w].y = a[4] + b[4]; B[w].r = nu(b[3] - a[3], b[4] - a[4]); B[v].x = a[5] + b[5]; B[v].y = a[6] + b[6]; B[v].r = nu(b[5] - a[5], b[6] - a[6]);
  for (int i = 0; i < 3; i++) { B[i].c = a[i] + b[i]; B[i].h = mx0(b[i] - a[i]); } B[3].c = 2 * O; B[3].h = 0;
  Z N[4][4], U[4][4], L[4][4], R[4][4]; K.ok = true; for (int i = 0; i < 4; i++) for (int j = 0; j < i; j++) { Z dx = B[i].x - B[j].x, dy = B[i].y - B[j].y, n = dx * dx + dy * dy, u = up(n), r = B[i].r + B[j].r, l = mx0(fd(n, u) - r); if (l == 0) { K.ok = false; return; } N[i][j] = N[j][i] = n; U[i][j] = U[j][i] = u; L[i][j] = L[j][i] = l; R[i][j] = R[j][i] = r; }
  const Z D3 = Z(1) << (3 * SH), D4 = Z(1) << (4 * SH); int un[2] = {w, v}; rv rr[4], qr[4], ic[4][2], iq[4][2];
  for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (j != i) { bool s = sgb(cl, i, j); rv m = {B[j].c, B[j].h}; Z dx = B[i].x - B[j].x, dy = B[i].y - B[j].y; const Z &n = N[i][j], &l = L[i][j]; Z n2 = n * n;
    rv k = {fd(D3 * (dx * dx - dy * dy), n2), 2 + mx0(fd(D3, l * l) - fd(D3, n))}, g = {fd(D4 * dx, n2), 2 + mx0(fd(D4, l * l * l) - fd(D4, n * U[i][j]))}, t = {dx, R[i][j]};
    rr[i] = ad(rr[i], sg(s, mu(m, k))); qr[i] = ad(qr[i], mu(m, t)); rv h = db(sg(s, mu(m, g)));
    for (int x = 0; x < 2; x++) { if (un[x] == i) { ic[i][x] = sb_(ic[i][x], h); iq[i][x] = ad(iq[i][x], m); } if (un[x] == j) { ic[i][x] = ad(ic[i][x], h); iq[i][x] = sb_(iq[i][x], m); } } }
  for (int y = 0; y < 6; y++) { int p = EU[y], q = EV[y]; for (int x = 0; x < 2; x++) K.c[y][x] = sb_(ad(mu(ic[p][x], qr[q]), mu(rr[p], iq[q][x])), ad(mu(ic[q][x], qr[p]), mu(rr[q], iq[p][x]))); } }
static int ratio(const cof &K, int z, double &q) { int y = z <= 4 ? 0 : z <= 8 ? 1 : z <= 11 ? 2 : z <= 13 ? 3 : 4, t = z <= 4 ? z + 1 : z <= 8 ? z - 3 : z <= 11 ? z - 6 : z <= 13 ? z - 8 : 5; const rv &a = K.c[y][0], &b = K.c[t][1], &c = K.c[y][1], &d = K.c[t][0];
  Z v = abs(a.v * b.v - c.v * d.v), e = er(a, b) + er(c, d); if (v == 0) { q = 1e9; return 0; } long ev, ee; double mv = mpz_get_d_2exp(&ev, v.get_mpz_t()), me = mpz_get_d_2exp(&ee, e.get_mpz_t()); long s = ee - ev; q = s > 60 ? 1e9 : s < -60 ? 0 : __builtin_ldexp(me / mv, (int)s); return e < v; }
extern "C" int mp_try64(int cl, int ch, const u128 *lo, const u128 *hi, int *zb, double *mg) { cof K; coefs(cl, ch, lo, hi, K); *zb = -1; *mg = 1e9; if (!K.ok) return 0; int ok = 0; for (int z = 0; z < 15; z++) { double q; int r = ratio(K, z, q); if ((r && !ok) || (r == ok && q < *mg)) { *mg = q; *zb = z; ok = r; } } return ok; }
extern "C" int mp_ratio64(int cl, int ch, const u128 *lo, const u128 *hi, int z, double *q) { cof K; coefs(cl, ch, lo, hi, K); if (!K.ok) { *q = 1e9; return 0; } return ratio(K, z, *q); }
