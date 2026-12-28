// lists6.h : systems with six unknowns: the zero over a box as polynomials of degree 8 and the inverse of the Jacobian as polynomials of degree 4, coefficients = whole numbers over 2^64.
// The zero at the centre of the box is found to 2^-64 from a rough one; after that everything is whole-number arithmetic, the same steps as the function newton of the Lean files.
#pragma once
#include "taylor.h"
#include <fstream>
#include <memory>
#include <sstream>
namespace six {
enum { N = 6, CD = 8, YD = 4 };
struct Eq { vector<Ins> in; int out[N]; };
inline std::map<string, Eq> equations(const string& file) {           // lines: P name count 3 6, then the instructions op a b c, then O and the six rows
  std::map<string, Eq> M; std::ifstream f(file); string l; Eq* e = nullptr; while (getline(f, l)) { std::istringstream s(l); string w; if (!(s >> w) || w[0] == '#') continue; if (w == "P") { s >> w; e = &M[w]; continue; } if (w == "O") { for (int& o : e->out) s >> o; continue; }
    long a, b, c; s >> a >> b >> c; Ins t{w[0], 0, 0, 0, 0}; if (w[0] == 'c') { t.kr = a; t.ki = b; } else if (w[0] == 'k') { t.a = a; t.kr = b; t.ki = c; } else { t.a = a; t.b = b; } e->in.push_back(t); }
  return M;
}
template <class F> void eval(const Eq& P, const Cx<F>* E, vector<Cx<F>>& R, vector<Cx<F>>* G) {
  int n = P.in.size(); R.resize(n); if (G) G->assign(n * N, mk<F>(0));
  for (int i = 0; i < n; i++) {
    const Ins& t = P.in[i]; Cx<F>* g = G ? &(*G)[N * i] : nullptr; auto D = [&](int r) { return &(*G)[N * r]; };
    switch (t.op) {
      case 'v': R[i] = E[t.a]; if (g && t.a >= 3) g[t.a - 3] = mk<F>(1); break;
      case 'c': R[i] = mk<F>(t.kr, t.ki); break;
      case 'n': R[i] = scl(R[t.a], -1); if (g) for (int j = 0; j < N; j++) g[j] = scl(D(t.a)[j], -1); break;
      case 'a': R[i] = R[t.a] + R[t.b]; if (g) for (int j = 0; j < N; j++) g[j] = D(t.a)[j] + D(t.b)[j]; break;
      case 's': R[i] = R[t.a] - R[t.b]; if (g) for (int j = 0; j < N; j++) g[j] = D(t.a)[j] - D(t.b)[j]; break;
      case 'm': R[i] = R[t.a] * R[t.b]; if (g) for (int j = 0; j < N; j++) g[j] = D(t.a)[j] * R[t.b] + R[t.a] * D(t.b)[j]; break;
      case 'k': { Cx<F> k = mk<F>(t.kr, t.ki); R[i] = R[t.a] * k; if (g) for (int j = 0; j < N; j++) g[j] = D(t.a)[j] * k; break; }
      case 'p': { Cx<F> x = R[t.a], q = x; for (int j = 2; j < t.b; j++) q = q * x; R[i] = q * x; if (g) { q = scl(q, t.b); for (int j = 0; j < N; j++) g[j] = q * D(t.a)[j]; } break; }
      default: FAIL("instruction");
    }
  }
}
template <class F> bool inverse(Cx<F> M[N][N], Cx<F> Y[N][N]) {
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) Y[i][j] = mk<F>(i == j);
  for (int i = 0; i < N; i++) { double m = 0; for (int j = 0; j < N; j++) m = std::max(m, ab(M[i][j])); if (!(m > 0) || !std::isfinite(m)) return false; double s = exp2(-ilogb(m)); for (int j = 0; j < N; j++) M[i][j] = scl(M[i][j], s); Y[i][i] = mk<F>(s); }
  for (int c = 0; c < N; c++) {
    int p = c; for (int i = c + 1; i < N; i++) if (ab(M[i][c]) > ab(M[p][c])) p = i; if (!(ab(M[p][c]) > 0)) return false; if (p != c) for (int j = 0; j < N; j++) { std::swap(M[p][j], M[c][j]); std::swap(Y[p][j], Y[c][j]); }
    Cx<F> d = mk<F>(1) / M[c][c]; for (int j = 0; j < N; j++) { M[c][j] = M[c][j] * d; Y[c][j] = Y[c][j] * d; }
    for (int i = 0; i < N; i++) if (i != c) { Cx<F> f = M[i][c]; for (int j = 0; j < N; j++) { M[i][j] = M[i][j] - f * M[c][j]; Y[i][j] = Y[i][j] - f * Y[c][j]; } }
  }
  return true;
}
// the zero near U0 (twelve numbers) and the inverse of the Jacobian there, both rounded to 2^-64
inline bool zero(const Eq& P, const I128* pc, const double* U0, I128* x0, I128* y0, I128* fine = nullptr) {      // fine: the zero over 2^104
  Cx<double> E[3 + N], J1[N][N]; vector<Cx<double>> R, G; for (int i = 0; i < 3; i++) E[i] = {(double)pc[i] / 18446744073709551616., 0}; for (int j = 0; j < N; j++) E[3 + j] = {U0[2 * j], U0[2 * j + 1]}; double last = 9;
  for (int k = 0; k < 40; k++) {
    eval(P, E, R, &G); Cx<double> M[N][N]; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) M[i][j] = G[N * P.out[i] + j]; if (!inverse(M, J1)) return false; if (k && last < 1e-12) break; double m = 0;
    for (int j = 0; j < N; j++) { Cx<double> d{0, 0}; for (int i = 0; i < N; i++) d = d + J1[j][i] * R[P.out[i]]; E[3 + j] = E[3 + j] - d; m = std::max(m, ab(d) / (ab(E[3 + j]) + 1e-3)); } if (!(m < 1e6)) return false; if (k > 8 && m < 1e-7 && m > last * .5) last = 0; else last = m;
  }
  if (last > 1e-6) return false; Cx<QQ> Z[3 + N]; vector<Cx<QQ>> S, H; for (int i = 0; i < 3; i++) Z[i] = {Num<QQ>::par(pc[i]), QQ(0.)}; for (int j = 0; j < N; j++) Z[3 + j] = {QQ(E[3 + j].r), QQ(E[3 + j].i)};
  double old = 1e300; for (int k = 0; k < 40; k++) { eval(P, Z, S, (vector<Cx<QQ>>*)nullptr); double m = 0; Cx<double> r[N]; for (int i = 0; i < N; i++) r[i] = {dbl(S[P.out[i]].r), dbl(S[P.out[i]].i)};
    for (int j = 0; j < N; j++) { Cx<double> d{0, 0}; for (int i = 0; i < N; i++) d = d + J1[j][i] * r[i]; m = std::max(m, ab(d) / (ab(E[3 + j]) + 1e-3)); Z[3 + j] = {Z[3 + j].r - QQ(d.r), Z[3 + j].i - QQ(d.i)}; } if (!(m < 1e300)) return false; if (m < 1e-40 || (k > 3 && m > old * .3)) break; old = m; }
  eval(P, Z, S, &H); Cx<QQ> M[N][N], Y[N][N]; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) M[i][j] = H[N * P.out[i] + j]; if (!inverse(M, Y)) return false;
  if (fine) for (int j = 0; j < N; j++) { const QQ* q[2] = {&Z[3 + j].r, &Z[3 + j].i}; for (int k = 0; k < 2; k++) { Q h = scalbnq(q[k]->h, 104), z = rintq(h); fine[2 * j + k] = (I128)z + (I128)rintq((h - z) + scalbnq(q[k]->l, 104)); } }
  for (int j = 0; j < N; j++) { Num<QQ>::rnd(Z[3 + j].r, 0, x0[2 * j]); Num<QQ>::rnd(Z[3 + j].i, 0, x0[2 * j + 1]); for (int k = 0; k < N; k++) { Num<QQ>::rnd(Y[j][k].r, 0, y0[2 * (N * j + k)]); Num<QQ>::rnd(Y[j][k].i, 0, y0[2 * (N * j + k) + 1]); } }
  return true;
}
struct Series {                                                       // X: six polynomials of degree 8; Y: 6 x 6 polynomials of degree 4
  const Eq* P = nullptr; const I128 *pc = nullptr, *hh = nullptr; vector<CP> V, S; vector<uint8_t> H; CP X[N], X2[N], Y0[N][N], Y[N][N], Y2[N][N], J[N][N], Jm[N][N], Pr[N][N], Z[N][N]; bool jh[N][N];
  Series() { tm_init(); }
  void pw(int D, const CP& x, int b, CP& p) { cpy(D, x, p); CP t; for (int k = 2; k < b; k++) { mul(D, true, p, x, t); cpy(D, t, p); } }
  void run(int D, const CP* E, bool jac) {
    CP p, q, t1, t2; size_t n = P->in.size(); if (V.size() < n) { V.resize(n); S.resize(N * n); H.resize(N * n); }
    for (size_t i = 0; i < n; i++) {
      const Ins& t = P->in[i]; CP &z = V[i], *s = &S[N * i], *sa = &S[N * t.a], *sb = &S[N * t.b]; uint8_t *h = &H[N * i], *ha = &H[N * t.a], *hb = &H[N * t.b]; memset(h, 0, N);
      switch (t.op) {
        case 'v': if (t.a < 3) plin(D, pc[t.a], hh[t.a], t.a, z); else { cpy(D, E[t.a - 3], z); if (jac) { h[t.a - 3] = 1; cst(D, 1, 0, s[t.a - 3]); } } break;
        case 'c': cst(D, t.kr, t.ki, z); break;
        case 'n': kmul(D, V[t.a], -1, 0, z); if (jac) for (int j = 0; j < N; j++) if (ha[j]) { kmul(D, sa[j], -1, 0, s[j]); h[j] = 1; } break;
        case 'a': case 's': { int sg = t.op == 'a' ? 1 : -1; add(D, V[t.a], V[t.b], sg, z); if (jac) for (int j = 0; j < N; j++) { if (ha[j] && hb[j]) add(D, sa[j], sb[j], sg, s[j]); else if (ha[j]) cpy(D, sa[j], s[j]); else if (hb[j]) { if (sg > 0) cpy(D, sb[j], s[j]); else kmul(D, sb[j], -1, 0, s[j]); } else continue; h[j] = 1; } break; }
        case 'm': mul(D, true, V[t.a], V[t.b], z); if (jac) for (int j = 0; j < N; j++) { if (ha[j] && hb[j]) { mul(D, true, V[t.a], sb[j], t1); mul(D, true, sa[j], V[t.b], t2); add(D, t1, t2, 1, s[j]); } else if (hb[j]) mul(D, true, V[t.a], sb[j], s[j]); else if (ha[j]) mul(D, true, sa[j], V[t.b], s[j]); else continue; h[j] = 1; } break;
        case 'k': kmul(D, V[t.a], t.kr, t.ki, z); if (jac) for (int j = 0; j < N; j++) if (ha[j]) { kmul(D, sa[j], t.kr, t.ki, s[j]); h[j] = 1; } break;
        default: pw(D, V[t.a], t.b, p); mul(D, true, p, V[t.a], z); if (jac) { kmul(D, p, t.b, 0, q); for (int j = 0; j < N; j++) if (ha[j]) { mul(D, true, q, sa[j], s[j]); h[j] = 1; } } } }
  }
  void matmul(int D, CP (*L)[N], bool (*HL)[N], CP (*M)[N], CP (*O)[N]) { CP t; for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { zero_(D, O[i][j]); for (int l = 0; l < N; l++) if (!HL || HL[i][l]) { mul(D, true, L[i][l], M[l][j], t); add(D, O[i][j], t, 1, O[i][j]); } } }
  static void zero_(int D, CP& z) { rzero(D, z.r); rzero(D, z.i); }
  void newton(const Eq& p, const I128* pc_, const I128* h_, const I128* x0, const I128* y0, bool inv = true) {
    P = &p; pc = pc_; hh = h_; CP t; for (int a = 0; a < N; a++) { rcon(0, x0[2 * a], X[a].r); rcon(0, x0[2 * a + 1], X[a].i); for (int b = 0; b < N; b++) { rcon(0, y0[2 * (N * a + b)], Y0[a][b].r); rcon(0, y0[2 * (N * a + b) + 1], Y0[a][b].i); } }
    for (int i = 1; i <= CD; i++) { for (int a = 0; a < N; a++) cast(i - 1, i, X[a], X2[a]); run(i, X2, false); for (int a = 0; a < N; a++) { CP s, y; zero_(i, s); for (int j = 0; j < N; j++) { cast(0, i, Y0[a][j], y); mul(i, true, y, V[P->out[j]], t); add(i, s, t, 1, s); } add(i, X2[a], s, -1, X[a]); } }
    if (!inv) return; for (int a = 0; a < N; a++) cast(CD, YD, X[a], X2[a]); run(YD, X2, true); for (int a = 0; a < N; a++) for (int j = 0; j < N; j++) { size_t k = N * P->out[a] + j; jh[a][j] = H[k]; if (H[k]) cpy(YD, S[k], J[a][j]); cpy(0, Y0[a][j], Y[a][j]); }
    for (int cur = 0, m = 0; m < YD; cur = m) { m = std::min(2 * m + 1, (int)YD); for (int a = 0; a < N; a++) for (int j = 0; j < N; j++) { if (jh[a][j]) cast(YD, m, J[a][j], Jm[a][j]); cast(cur, m, Y[a][j], Y2[a][j]); }
      matmul(m, Jm, jh, Y2, Pr); for (int a = 0; a < N; a++) for (int j = 0; j < N; j++) { cst(m, a == j ? 2 : 0, 0, t); add(m, t, Pr[a][j], -1, Z[a][j]); } matmul(m, Y2, nullptr, Z, Y); }
  }
};
}
