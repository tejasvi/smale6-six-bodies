#include <gmpxx.h>
typedef mpz_class Z; typedef unsigned __int128 u128;
static Z fr(u128 x) { Z a = (unsigned long)(x >> 64); a <<= 64; a += (unsigned long)x; return a; }
static inline Z fdiv(const Z &a, const Z &b) { Z q; mpz_tdiv_q(q.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return q; }
static inline Z mx0(const Z &a) { return a > 0 ? a : Z(0); }
static inline Z ns(const Z &n, const Z &s) { Z t = s + fdiv(n, s); return (t >> 1) + 1; }
static Z rt3(const Z &n, const Z &s) { Z a = s + 1; a = ns(n, a); a = ns(n, a); return ns(n, a); }
struct bd { Z l, u, x, y, r, c; };
static Z pn(const Z &x, const Z &y, const Z &a, const Z &b) { Z p = x - a, q = y - b; return p * p + q * q; }
static Z pv(const Z &x, const Z &y, const Z &a, const Z &b) { Z p = x - a, q = y - b; return rt3(p * p + q * q, abs(p) + abs(q)); }
static Z up2(const Z &n, const Z &v, const Z &r) { return n + r * (2 * v + r); }
static Z lo2(const Z &n, const Z &v, const Z &r) { if (r * r >= n) return 0; Z t = mx0(2 * v - r); return mx0(n - r * t); }
struct md { unsigned k; Z T, S, N; explicit md(unsigned k_) : k(k_) { T = 1; T <<= k; S = 1; S <<= 2 * k; N = S + 1; }
  void red(Z &x) const { while (x >= N) { Z h = x >> (2 * k); mpz_fdiv_r_2exp(x.get_mpz_t(), x.get_mpz_t(), 2 * k); x -= h; if (x < 0) x += N; } if (x < 0) mpz_fdiv_r(x.get_mpz_t(), x.get_mpz_t(), N.get_mpz_t()); }
  Z mm(const Z &a, const Z &b) const { Z r = a * b; red(r); return r; } };
static const md &M1() { static const md m(740); return m; } static const md &M2() { static const md m(2560); return m; }
static inline Z hn(const Z &T, const Z &a) { Z b = T - a; return mx0((a < b ? a : b) - 1); }
static inline Z hx(const Z &T, const Z &a) { Z b = T - a; return (a < b ? a : b) + 1; }
static const int PT[24][4] = {{0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1},{1,0,2,3},{1,0,3,2},{1,2,0,3},{1,2,3,0},{1,3,0,2},{1,3,2,0},{2,0,1,3},{2,0,3,1},{2,1,0,3},{2,1,3,0},{2,3,0,1},{2,3,1,0},{3,0,1,2},{3,0,2,1},{3,1,0,2},{3,1,2,0},{3,2,0,1},{3,2,1,0}};
static int bt(int cl, int k) { return (cl >> (5 - k)) & 1; } static int pk(int i, int j) { return i == 0 ? j - 1 : i == 1 ? j + 1 : 5; } static int sb(int cl, int i, int j) { return i < j ? bt(cl, pk(i, j)) : 1 - bt(cl, pk(j, i)); }
static void bodies(int ch, const u128 *lo, const u128 *hi, bd B[4]) {
  const u128 O = (u128)1 << 64; Z a[7], b[7]; for (int i = 0; i < 7; i++) { a[i] = fr(lo[i]); b[i] = fr(hi[i]); } Z P[4][3]; int w = ch == 0 ? 2 : 1, v = ch == 2 ? 2 : 3, f = ch + 1;
  P[0][0] = fr(4 * O); P[0][1] = P[0][0]; P[0][2] = 0; P[f][0] = fr(6 * O); P[f][1] = fr(4 * O); P[f][2] = 0; P[w][0] = a[3] + b[3]; P[w][1] = a[4] + b[4]; P[w][2] = pv(b[3], b[4], a[3], a[4]); P[v][0] = a[5] + b[5]; P[v][1] = a[6] + b[6]; P[v][2] = pv(b[5], b[6], a[5], a[6]);
  for (int i = 0; i < 4; i++) { B[i].l = i < 3 ? a[i] : fr(O); B[i].u = i < 3 ? b[i] : fr(O); B[i].x = P[i][0]; B[i].y = P[i][1]; B[i].r = P[i][2]; B[i].c = B[i].l + B[i].u; } }
static Z tau(const bd &A, const bd &B, const bd &K, const bd &L) { return (abs(A.x + L.x - B.x - K.x) + abs(A.y + L.y - B.y - K.y)) * (abs(A.x + K.x - B.x - L.x) + abs(A.y + K.y - B.y - L.y)); }
static int test_(const int sg[3], const bd &K, const bd &L, const bd &I, const bd &J, int star) {
  const md &m = M1(); const Z &T = m.T; const Z &ck = K.c, &cl = L.c, &ci = I.c, &cj = J.c;
#define N_(P, Q) pn(P.x, P.y, Q.x, Q.y)
#define V_(P, Q) pv(P.x, P.y, Q.x, Q.y)
  Z nl = N_(K, L), ni = N_(K, I), nj = N_(K, J), nli = N_(L, I), nlj = N_(L, J), nij = N_(I, J), vl = V_(K, L), vi = V_(K, I), vj = V_(K, J), rl = K.r + L.r, ri = K.r + I.r, rj = K.r + J.r;
  auto X = [](const md &q, const bd &P) { return Z(P.x + (P.y << q.k)); }; auto dq = [&](const md &q, const bd &P, const bd &Q) { Z t = X(q, P) + (X(q, Q) << (2 * q.k)); q.red(t); return q.mm(t, t); }; auto sgn = [](const md &q, int s, const Z &x) { return s ? Z(x << (2 * q.k)) : x; };
  Z dl = dq(m, K, L), di = dq(m, K, I), dj = dq(m, K, J), dli = dq(m, L, I), dlj = dq(m, L, J), dij = dq(m, I, J), M = ck + cl + ci + cj, Bx = ck * K.x + cl * L.x + ci * I.x + cj * J.x, By = ck * K.y + cl * L.y + ci * I.y + cj * J.y, Mx = M * K.x, My = M * K.y, nq = pn(Mx, My, Bx, By), vq = pv(Mx, My, Bx, By);
  Z pl = cl * (ni * nj), pi = ci * (nl * nj), pj = cj * (nl * ni); if (2 * (pl + pi + pj) >= T) return 0;
  Z R = sgn(m, sg[0], cl * m.mm(di, dj)) + sgn(m, sg[1], ci * m.mm(dl, dj)) + sgn(m, sg[2], cj * m.mm(dl, di)); m.red(R); Z a = hx(T, R & Z(T - 1)), b = hx(T, R >> m.k), ux = rt3(a * a + b * b, a + b);
  Z Ll = lo2(nl, vl, rl), Li = lo2(ni, vi, ri), Lj = lo2(nj, vj, rj), Ul = up2(nl, vl, rl), P2 = 2 * L.l * (Li * Lj), aN = mx0(P2 * ux + pl * (Ul * (2 * I.u * Lj + 2 * J.u * Li)) - P2 * (pi + pj)), aD = pl * P2; if (aD == 0) return 0;
  auto lw = [](const Z &n, const Z &v) { return v == 0 ? Z(0) : fdiv(n, v); }; Z dL = mx0(lw(nl, vl) - rl), t2 = 2 * L.l * dL, bN = mx0(t2 * (lw(nq, vq) + (ci * lw(ni, vi) + cj * lw(nj, vj))) - cl * vl * (2 * I.u * (vi + ri) + 2 * J.u * (vj + rj))), bD = cl * vl * t2; if (bN == 0) return 0;
  Z wkl = ck * cl, wki = ck * ci, wkj = ck * cj, wli = cl * ci, wlj = cl * cj, wij = ci * cj, S0 = wkl + wki + wkj + wli + wlj + wij, SU = 4 * (K.u * L.u + K.u * I.u + K.u * J.u + L.u * I.u + L.u * J.u + I.u * J.u), SL = mx0(2 * S0 - SU);
  if (2 * (wkl * nl + wki * ni + wkj * nj + wli * nli + wlj * nlj + wij * nij) >= T) return 0;
  Z W = wkl * dl + wki * di + wkj * dj + wli * dli + wlj * dlj + wij * dij; m.red(W); a = hx(T, W & Z(T - 1)); b = hx(T, W >> m.k); Z uw = rt3(a * a + b * b, a + b), vli = V_(L, I), vlj = V_(L, J), vij = V_(I, J), hiS = 0, loS = 0;
  auto pr = [&](const bd &A, const bd &B, const Z &n, const Z &v, const Z &w) { Z t = tau(A, B, K, L); hiS += 4 * A.u * B.u * mx0(t * Ll + up2(n, v, A.r + B.r) * nl - n * Ll); loS += w * t; }; pr(K, I, ni, vi, wki); pr(K, J, nj, vj, wkj); pr(L, I, nli, vli, wli); pr(L, J, nlj, vlj, wlj); pr(I, J, nij, vij, wij);
  Z E = SL * Ll, vN = mx0(E * uw + S0 * hiS - E * loS), vD = S0 * SL * (nl * Ll), u = aN * aN * (vN * (vN * vN)) * (bD * bD), w = aD * aD * (vD * (vD * vD)) * (bN * bN); if (w == 0) return 0; if (!star) return u <= w;
  Z FF = 1; FF <<= 60; Z U = fdiv(u << 60, w) + 1;
  const md &q = M2(); const Z &TT = q.T; Z Zd = nq * nq * (S0 * S0 * S0); { Z t = nl * ni * nj; t = t * t; Zd *= t * t; } if (U * Zd >= (TT << 60)) return 0;
  { Z e0 = dq(q, K, L), e1 = dq(q, K, I), e2 = dq(q, K, J); Z R2 = sgn(q, sg[0], cl * q.mm(e1, e2)) + sgn(q, sg[1], ci * q.mm(e0, e2)) + sgn(q, sg[2], cj * q.mm(e0, e1)); q.red(R2); Z W2 = wkl * e0 + wki * e1 + wkj * e2 + wli * dq(q, L, I) + wlj * dq(q, L, J) + wij * dq(q, I, J); q.red(W2);
    Z Tb = q.N - TT; auto Xc = [&](const bd &P) { Z t = P.x + P.y * Tb; q.red(t); return t; }; auto dc = [&](const bd &P, const bd &Q) { Z t = Xc(P) + (Xc(Q) << (2 * q.k)); q.red(t); return q.mm(t, t); }; Z Qc = M * Xc(K); { Z t = Bx + By * Tb; q.red(t); Qc += t << (2 * q.k); } q.red(Qc);
    Z g = q.mm(q.mm(dc(K, L), q.mm(dc(K, I), dc(K, J))), Qc), Zr = q.mm(q.mm(q.mm(R2, R2), q.mm(W2, q.mm(W2, W2))), q.mm(g, g)); a = hn(TT, Zr & Z(TT - 1)); b = hn(TT, Zr >> q.k); }
  Z m2 = a * a + b * b, s0 = rt3(m2, a + b), zl = s0 == 0 ? Z(0) : fdiv(m2, s0), y = mx0(fdiv((b + zl) << 60, Zd) - U); if (y == 0) return 0;
  Z z = mx0(U - fdiv(y, 3) - FF), n3 = FF * (7056 * FF + 8256 * z), gg = fdiv(mx0(rt3(n3, 84 * FF + 50 * z) - 84 * FF), 129) + 1, g1 = FF + gg, y3 = y * y * y; Z g2 = gg * gg;
  if ((3 * U - y) * (8 * FF + 3 * gg) * FF > 24 * (g1 * g1 * g1)) return 0; return 1263 * (U * U) * (g2 * g2 * gg) <= ((32768 * y3) << 240); }
static int go_(int cl, int ch, const u128 *lo, const u128 *hi, int p, int star) { if (p < 0 || p > 23) return 0; bd B[4]; bodies(ch, lo, hi, B); const int *i = PT[p]; int sg[3] = {sb(cl, i[0], i[1]), sb(cl, i[0], i[2]), sb(cl, i[0], i[3])}; return test_(sg, B[i[0]], B[i[1]], B[i[2]], B[i[3]], star); }
extern "C" int hs_try64(int cl, int ch, const u128 *lo, const u128 *hi, int p) { return go_(cl, ch, lo, hi, p, 1); }
extern "C" int hh_try64(int cl, int ch, const u128 *lo, const u128 *hi, int p) { return go_(cl, ch, lo, hi, p, 0); }
extern "C" int hs_best64(int cl, int ch, const u128 *lo, const u128 *hi, int *p) { for (int k = 22; k >= 0; k -= 2) if (go_(cl, ch, lo, hi, k, 1)) { *p = k; return 1; } return 0; }
