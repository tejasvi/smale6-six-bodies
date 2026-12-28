// uk_rule.h : C++ version of the PHASE RULE (mass rule with the power of u taken out), the generator : one_box / ratios / chain.
// Same numbers, same error formulas (order-2 models of the packed numbers, RT0A.P384), same order of the operations, same splitting. A search program: numbers, no proof.
// Use: uk::Chart c; uk::read_charts(file, map); uk::Rec D (pc h cR cI rR rI V, divided by 2^80); bool ok = uk::one_box(c, D, side, lo, hi, tube, score); closed <=> Im m5/m1 has one sign on the box.
// Charts of class 0, 1, 2 with body 2 far (G3, GZ, GZ3; G7 closes too); not for G2, M2 (body 2 has a free phase).
#pragma once
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <string>
#include <vector>
namespace uk {
struct Bad { const char* s; };
struct Dag { struct N { char o; int a, b; double x, y; }; std::vector<N> L; std::vector<int> o; };
struct Chart { std::string tag; int cls, eU, A0, nA, wo, kp, E0, nE, S0, S1, nS, D1, D2, D3; Dag P; };
struct Rec { double pc[3], h[3], cR[6], cI[6], rR[6], rI[6], V[12][3]; };
struct Box { double c[3], h[3], H[10]; int eU; };
inline thread_local Box BX;
static const int PA[6][2] = {{0, 0}, {0, 1}, {0, 2}, {1, 1}, {1, 2}, {2, 2}};
// real number sigma^p r^q (model of order 2 in the box coordinates + error); none = exact 0
struct RW {
  double v[10], e, n0, n1, n2; int p, q; bool none;
  RW() : none(true) {}
  void norms() { n0 = std::fabs(v[0]); n1 = 0; for (int i = 1; i < 4; i++) n1 += std::fabs(v[i]) * BX.H[i]; n2 = 0; for (int i = 4; i < 10; i++) n2 += std::fabs(v[i]) * BX.H[i]; none = false; }
  double dev() const { return n1 + n2 + e; }
  double mag() const { return n0 + dev(); }
};
inline RW cst(double x, int p = 0, int q = 0) { RW r; std::memset(r.v, 0, sizeof r.v); r.v[0] = x; r.e = 0; r.p = p; r.q = q; r.norms(); return r; }
inline RW par(int t) { RW r = cst(BX.c[t]); r.v[1 + t] = 1; r.norms(); return r; }
inline RW mul(const RW& a, const RW& b) {
  RW r; if (a.none || b.none) return r; const double *x = a.v, *y = b.v; r.v[0] = x[0] * y[0]; for (int i = 1; i < 10; i++) r.v[i] = x[0] * y[i] + y[0] * x[i];
  for (int k = 0; k < 6; k++) { int s = PA[k][0], t = PA[k][1]; r.v[4 + k] += x[1 + s] * y[1 + t] + (s != t ? x[1 + t] * y[1 + s] : 0.); }
  double f = b.e; r.e = a.n0 * f + a.n1 * (b.n2 + f) + a.n2 * (b.n1 + b.n2 + f) + a.e * (b.n0 + b.n1 + b.n2 + f) + 1e-22 * (1 + std::fabs(r.v[0])); r.p = a.p + b.p; r.q = a.q + b.q; r.norms(); return r;
}
inline RW pw(int t, int n) { RW r = par(t); for (int i = 1; i < n; i++) r = mul(r, par(t)); return r; }
inline RW sh(const RW& s, int p, int q) {
  int a = s.p - p, b = s.q - q; if (a == 0 && b == 0) return s; if (a < 0 || b < 0 || a % BX.eU) throw Bad{"weight"}; RW r = s; r.p = r.q = 0;
  if (b) r = mul(pw(1, b), r); if (a) r = mul(pw(0, a / BX.eU), r); r.p = p; r.q = q; return r;
}
inline RW add(const RW& a, const RW& b) {
  if (a.none) return b; if (b.none) return a; int p = std::min(a.p, b.p), q = std::min(a.q, b.q); RW x = sh(a, p, q), y = sh(b, p, q); for (int i = 0; i < 10; i++) x.v[i] += y.v[i]; x.e += y.e; x.norms(); return x;
}
inline RW neg(RW a) { if (!a.none) for (double& z : a.v) z = -z; return a; }
inline RW sub(const RW& a, const RW& b) { return add(a, neg(b)); }
inline RW scal(RW a, double c) { if (a.none || c == 0) return RW(); for (double& z : a.v) z *= c; a.e *= std::fabs(c); a.norms(); return a; }
inline RW inv(const RW& a) {
  if (a.none || a.v[0] == 0) throw Bad{"inv 0"}; double c = 1 / a.v[0]; RW e = a; for (double& z : e.v) z = -z * c; e.v[0] = 0; e.e = a.e * std::fabs(c); e.p = e.q = 0; e.norms(); double m = e.mag(); if (!(m < 1)) throw Bad{"inv"};
  RW r = add(add(cst(1.), e), mul(e, e)); r.e = (r.e + m * m * m / (1 - m)) * std::fabs(c); for (double& z : r.v) z *= c; r.p = -a.p; r.q = -a.q; r.norms(); return r;
}
// e^(i pi t / 6) (A + i (B0 + sum B_l y_l)), t in Z / 12, y_l enclosed by Y_
inline thread_local RW Y_[6];
struct Tab { double c[12], s[12]; Tab() { for (int k = 0; k < 12; k++) { c[k] = std::cos(M_PI * k / 6); s[k] = std::sin(M_PI * k / 6); if (k % 3 == 0) { c[k] = std::round(c[k]); s[k] = std::round(s[k]); } } } };
inline const Tab TB;
struct LA { int t = 0; RW A, B[7]; bool zero() const { if (!A.none) return false; for (auto& x : B) if (!x.none) return false; return true; }
  RW full() const { RW r = B[0]; for (int l = 0; l < 6; l++) if (!B[1 + l].none) r = add(r, mul(B[1 + l], Y_[l])); return r; } };
inline int m12(int t) { return ((t % 12) + 12) % 12; }
inline LA conv(const LA& z, int t) {
  int k = m12(z.t - t); if (k == 0) return z; LA r; r.t = m12(t); if (k == 6) { r.A = neg(z.A); for (int i = 0; i < 7; i++) r.B[i] = neg(z.B[i]); return r; }
  double c = TB.c[k], s = TB.s[k]; r.A = s != 0 ? sub(scal(z.A, c), scal(z.full(), s)) : scal(z.A, c); r.B[0] = add(scal(z.A, s), scal(z.B[0], c)); for (int i = 1; i < 7; i++) r.B[i] = scal(z.B[i], c); return r;
}
inline LA operator*(const LA& a, const LA& b) { LA r; r.t = m12(a.t + b.t); r.A = sub(mul(a.A, b.A), mul(a.full(), b.full())); for (int i = 0; i < 7; i++) r.B[i] = add(mul(a.A, b.B[i]), mul(a.B[i], b.A)); return r; }
inline LA operator+(const LA& a0, const LA& b0) {
  LA a = a0, b = b0;
  if (a.t != b.t) {
    if (a.zero()) return b; if (b.zero()) return a; int pa = a.A.none ? 1000000 : a.A.p, pb = b.A.none ? 1000000 : b.A.p; double ma = a.A.none ? 0 : -a.A.mag(), mb = b.A.none ? 0 : -b.A.mag();
    if ((a.t - b.t) % 6 == 0 || pb > pa || (pb == pa && mb >= ma)) b = conv(b, a.t); else a = conv(a, b.t);
  }
  a.A = add(a.A, b.A); for (int i = 0; i < 7; i++) a.B[i] = add(a.B[i], b.B[i]); return a;
}
inline LA operator-(LA a) { a.t = m12(a.t + 6); return a; }
inline LA operator-(const LA& a, const LA& b) { return a + (-b); }
inline LA inv(const LA& a) {
  if (a.A.none) throw Bad{"inv: no real part"}; RW f = a.full(), ia = inv(a.A); LA r; r.t = m12(-a.t); if (f.none) { r.A = ia; return r; }
  RW q = mul(f, ia), n = inv(add(cst(1.), mul(q, q))), c = mul(ia, n), d = mul(ia, c); r.A = c; for (int i = 0; i < 7; i++) r.B[i] = neg(mul(a.B[i], d)); return r;
}
inline LA wt(LA a, int p, int q) { auto w = [&](RW& x) { if (!x.none) { x.p += p; x.q += q; } }; w(a.A); for (auto& x : a.B) w(x); return a; }
inline LA re(const RW& A) { LA r; r.A = A; return r; }
inline LA flat(const LA& z) { LA r; r.t = z.t; r.A = z.A; r.B[0] = z.full(); return r; }
inline LA powa(LA x, const LA& y, int n) { for (int i = 0; i < n; i++) x = x * y; return x; }
inline LA cn(double x, double y) { LA r; if (x != 0) { r.A = cst(x); if (y != 0) r.B[0] = cst(y); } else if (y != 0) { r.t = 3; r.A = cst(y); } return r; }
inline std::vector<LA> dag(const Dag& D, const std::vector<LA>& env) {
  std::vector<LA> v; v.reserve(D.L.size());
  for (auto& n : D.L) switch (n.o) { case 'c': v.push_back(cn(n.x, n.y)); break; case 'v': v.push_back(env[n.a]); break; case 'n': v.push_back(-v[n.a]); break; case 'a': v.push_back(v[n.a] + v[n.b]); break; case 's': v.push_back(v[n.a] - v[n.b]); break; default: v.push_back(v[n.a] * v[n.b]); }
  std::vector<LA> r; for (int i : D.o) r.push_back(v[i]); return r;
}
// z^n = w: imaginary part of z by exact division
inline LA lift(const LA& z, const LA& w0, int n) {
  LA w = conv(w0, m12(n * z.t)); RW b = w.full(), y = z.full(); LA r; r.t = z.t; r.A = z.A; if (b.none) return r;
  if (n == 2) r.B[0] = mul(b, inv(scal(z.A, 2.))); else { RW d = scal(mul(z.A, z.A), 3.); r.B[0] = mul(b, inv(y.none ? d : sub(d, mul(y, y)))); } return r;
}
inline LA im(const LA& z, const LA& w) { LA r; r.t = z.t; r.A = z.A; r.B[0] = conv(w, z.t).full(); return r; }
inline LA cu(const LA& d) { return d * d * d; }
struct In { LA r2, r3, a2, a3, h, k, q, d12, d13; };
inline LA chain(const In& I, int cls, int reg, int ps = 2) {
  LA one = re(cst(1.)), a2 = I.a2, a3 = I.a3, h = I.h, k = I.k, q = I.q, d12 = I.d12, d13 = I.d13; const LA &r2 = I.r2, &r3 = I.r3;
  LA t = re(par(2)), X1 = re(cst(1.)); X1.B[0] = par(2); LA be = X1 * X1 * inv(one + t * t), x2, x3;
  for (int i = 0; i < ps; i++) {
    LA X = r2 * a2, P = cls == 0 ? one + be * X : cls == 1 ? (one + be * X) * inv(be) : be * (one + X);
    a3 = im(a3, -(P * inv(r3))); x3 = inv(a3 * a3); x2 = -((one + r3 * x3) * inv(r2)); a2 = lift(a2, inv(x2), 2);
  }
  LA A2 = a2 * a2, A3 = a3 * a3, h2, h3, k2; x2 = inv(A2); x3 = inv(A3); LA S3 = A3 + r3;
  for (int i = 0; i < ps; i++) {
    k2 = k * k; h2 = h * h; LA s3 = A3 * A3 * h2, s2 = A2 * A2 * (k2 * h2), T = cu(q) * (A2 * A2 * k2 - A3 * A3);
    if (reg == 1) h = lift(h, (one - (cu(d12) * (one - s2) + T * inv(h)) * inv(cu(d13))) * inv(A3 * A3), 2); else h = im(h, T * inv(cu(d13) * (one - s3) - cu(d12) * (one - s2)));
    h2 = h * h; h3 = h2 * h; k = lift(k, S3 * inv(A3 * h3 + r3), 3); k2 = k * k; d13 = lift(d13, inv((one - x3) * (one - A3 * h2)), 2); d12 = lift(d12, inv((one - x2) * (one - A2 * (k2 * h2))), 2); q = lift(q, inv((x2 - x3) * (A2 * k2 - A3)), 2);
  }
  return (h3 * (cu(d13) * (one - A3) - cu(d12) * (one - A2)) + cu(q) * (A3 - A2)) * S3 * inv(A3 * (h3 - one));
}
struct Res { bool ok = false; double m[3] = {0, 0, 0}, rel = 1e9; int om[6] = {0, 0, 0, 0, 0, 0}; const char* bad = nullptr; };
inline Res one_box(const Chart& C, const Rec& D, char side, const double* lo, const double* hi, double tube = 1.) {
  Res R; Box& B = BX; for (int t = 0; t < 3; t++) { B.c[t] = (lo[t] + hi[t]) / 2; B.h[t] = (hi[t] - lo[t]) / 2; } B.eU = C.eU; B.H[0] = 1; for (int t = 0; t < 3; t++) B.H[1 + t] = B.h[t]; for (int k = 0; k < 6; k++) B.H[4 + k] = B.h[PA[k][0]] * B.h[PA[k][1]];
  try {
    std::vector<LA> env(9); env[0] = re(cst(1., C.eU, 0)); env[1] = re(cst(1., 0, 1)); env[2] = re(par(2)); double d[3]; for (int t = 0; t < 3; t++) d[t] = B.c[t] - D.pc[t]; RW Yn[6];
    for (int j = 0; j < 6; j++) {
      auto w = [&](double c0, const double* V, double r) { RW z = cst(c0 + (V[0] * d[0] + V[1] * d[1] + V[2] * d[2])); z.v[1] = V[0]; z.v[2] = V[1]; z.v[3] = V[2]; z.e = r * tube; z.norms(); return z; };
      RW x = w(D.cR[j], D.V[j], D.rR[j]), y = w(D.cI[j], D.V[6 + j], D.rI[j]); int t = m12((int)std::nearbyint(std::atan2(y.v[0], x.v[0]) * 6 / M_PI)); R.om[j] = t;
      RW X = add(scal(x, TB.c[t]), scal(y, TB.s[t])), Y = add(scal(y, TB.c[t]), scal(x, -TB.s[t])); Yn[j] = cst(0.); Yn[j].e = Y.mag(); Yn[j].norms(); env[3 + j].t = t; env[3 + j].A = X; env[3 + j].B[1 + j] = cst(1.);
    }
    for (int j = 0; j < 6; j++) Y_[j] = Yn[j];
    std::vector<LA> o = dag(C.P, env); LA A = o[0], Wn = o[1], En = o[2], Sn = o[3], m1 = o[4], m2 = o[5], m3 = o[6], one = re(cst(1.)), O = one + env[2] * env[2], iO = inv(O), P; int nw = C.kp ? C.wo - 1 : C.wo;
    if (C.kp) { LA z = re(cst(1.)); z.B[0] = C.kp == 1 ? par(2) : neg(par(2)); LA K = z * z; P = powa(Wn * inv(K), iO, nw); } else P = powa(Wn, iO, nw);
    if (side == 'N') { m1 = -m1; m2 = -m2; m3 = -m3; }
    In I; I.r2 = wt(one, 12, 0); I.r3 = wt(one, 0, 2); I.a2 = wt(powa(A, iO, C.nA), C.A0, 0); I.a3 = -wt(P, 0, -2); I.d12 = wt(m1, C.D1, 0); I.d13 = wt(m2, C.D2, 0);
    if (C.nS < 0) { I.h = wt(Sn, -C.S0, -C.S1); I.k = wt(inv(En), C.S0 - C.E0, C.S1); I.q = wt(m3, C.D3 - C.S0, -C.S1); }
    else { LA f = wt(powa(Sn, iO, C.nS), C.S0, C.S1), ie = wt(powa(inv(En), O, C.nE), -C.E0, 0); I.h = wt(powa(inv(Sn), O, C.nS), -C.S0, -C.S1); I.k = f * ie; I.q = wt(m3, C.D3, 0) * I.h; }
    for (LA* z : {&I.r2, &I.r3, &I.a2, &I.a3, &I.h, &I.k, &I.q, &I.d12, &I.d13}) *z = flat(*z);
    LA mu = chain(I, C.cls, C.nS < 0 && C.S0 < 0 ? 2 : 1); RW b = conv(mu, 0).full(); if (b.none) throw Bad{"imag 0"}; double a = std::fabs(b.v[0]); if (a == 0) a = 1e-300;
    for (int t = 0; t < 3; t++) R.m[t] += 3 * std::min(9., std::fabs(b.v[1 + t]) * B.h[t] / a); R.rel = b.v[0] == 0 ? 1e9 : b.dev() / std::fabs(b.v[0]); R.ok = R.rel < .999;
  } catch (const Bad& e) { R.bad = e.s; }
  return R;
}
// one_box with the six numbers of the tube given as models ; text otherwise that of one_box
inline Res one_env(const Chart& C, const RW* XE, const RW* YE, char side, const double* lo, const double* hi) {
  Res R; Box& B = BX; for (int t = 0; t < 3; t++) { B.c[t] = (lo[t] + hi[t]) / 2; B.h[t] = (hi[t] - lo[t]) / 2; } B.eU = C.eU; B.H[0] = 1; for (int t = 0; t < 3; t++) B.H[1 + t] = B.h[t]; for (int k = 0; k < 6; k++) B.H[4 + k] = B.h[PA[k][0]] * B.h[PA[k][1]];
  try {
    std::vector<LA> env(9); env[0] = re(cst(1., C.eU, 0)); env[1] = re(cst(1., 0, 1)); env[2] = re(par(2)); RW Yn[6];
    for (int j = 0; j < 6; j++) {
      RW x = XE[j], y = YE[j]; x.norms(); y.norms(); int t = m12((int)std::nearbyint(std::atan2(y.v[0], x.v[0]) * 6 / M_PI)); R.om[j] = t;
      RW X = add(scal(x, TB.c[t]), scal(y, TB.s[t])), Y = add(scal(y, TB.c[t]), scal(x, -TB.s[t])); Yn[j] = cst(0.); Yn[j].e = Y.mag(); Yn[j].norms(); env[3 + j].t = t; env[3 + j].A = X; env[3 + j].B[1 + j] = cst(1.);
    }
    for (int j = 0; j < 6; j++) Y_[j] = Yn[j];
    std::vector<LA> o = dag(C.P, env); LA A = o[0], Wn = o[1], En = o[2], Sn = o[3], m1 = o[4], m2 = o[5], m3 = o[6], one = re(cst(1.)), O = one + env[2] * env[2], iO = inv(O), P; int nw = C.kp ? C.wo - 1 : C.wo;
    if (C.kp) { LA z = re(cst(1.)); z.B[0] = C.kp == 1 ? par(2) : neg(par(2)); LA K = z * z; P = powa(Wn * inv(K), iO, nw); } else P = powa(Wn, iO, nw);
    if (side == 'N') { m1 = -m1; m2 = -m2; m3 = -m3; }
    In I; I.r2 = wt(one, 12, 0); I.r3 = wt(one, 0, 2); I.a2 = wt(powa(A, iO, C.nA), C.A0, 0); I.a3 = -wt(P, 0, -2); I.d12 = wt(m1, C.D1, 0); I.d13 = wt(m2, C.D2, 0);
    if (C.nS < 0) { I.h = wt(Sn, -C.S0, -C.S1); I.k = wt(inv(En), C.S0 - C.E0, C.S1); I.q = wt(m3, C.D3 - C.S0, -C.S1); }
    else { LA f = wt(powa(Sn, iO, C.nS), C.S0, C.S1), ie = wt(powa(inv(En), O, C.nE), -C.E0, 0); I.h = wt(powa(inv(Sn), O, C.nS), -C.S0, -C.S1); I.k = f * ie; I.q = wt(m3, C.D3, 0) * I.h; }
    for (LA* z : {&I.r2, &I.r3, &I.a2, &I.a3, &I.h, &I.k, &I.q, &I.d12, &I.d13}) *z = flat(*z);
    LA mu = chain(I, C.cls, C.nS < 0 && C.S0 < 0 ? 2 : 1); RW b = conv(mu, 0).full(); if (b.none) throw Bad{"imag 0"}; double a = std::fabs(b.v[0]); if (a == 0) a = 1e-300;
    for (int t = 0; t < 3; t++) R.m[t] += 3 * std::min(9., std::fabs(b.v[1 + t]) * B.h[t] / a); R.rel = b.v[0] == 0 ? 1e9 : b.dev() / std::fabs(b.v[0]); R.ok = R.rel < .999;
  } catch (const Bad& e) { R.bad = e.s; }
  return R;
}
// ---------- second chain of the phase rule (py/uk/uk2_twin_v5.py, Lean U0AK.ChainV2 / UkV3; C++ ): body 2 light and far (M2, M2u2, M2u3, G2, G2n2, G2n3): everything through delta = r2 / a2^2
inline LA inv2(const LA& a0) { LA a = flat(a0); try { return inv(a); } catch (const Bad&) { return inv(conv(a, m12(a.t + 3))); } }      // division; on the other axis if the real part is not accepted
inline LA chain2(const LA& r2, const LA& r3, LA a2, LA a3, const LA& e, const LA& h0, const LA& q, const LA& d12, const LA& d13, int cls, int& ta, int& tc, int ps = 2) {
  LA one = re(cst(1.)), r = re(cst(1., 0, 1)), t = re(par(2)), X = re(cst(1.)); X.B[0] = neg(par(2)); LA ga = X * X * inv2(one + t * t), v2 = cls == 2 ? one : ga, v3 = cls == 1 ? one : ga; auto fl = [](const LA& z, int k) { return flat(conv(z, k)); };
  LA z = conv(a3, 3); a3 = flat(!z.A.none && z.A.v[0] > 0 ? z : conv(a3, 9)); LA y = conv(a2, 0); RW yf = y.full(); ta = m12((int)std::nearbyint(std::atan2(yf.none ? 0. : yf.v[0], y.A.none ? 0. : y.A.v[0]) * 6 / M_PI)); a2 = fl(a2, ta);
  LA k3 = cu(e * h0), c = re(cst(1.)); c.t = a3.t; LA cr = c * r, de;
  for (int i = 0; i < ps; i++) { de = r2 * inv2(a2 * a2); a3 = cr + r3 * de * inv2((one + de) * (a3 + cr)); a2 = fl(-((v2 + v3 * (a3 * r3)) * inv2(r2)), ta); }
  de = r2 * inv2(a2 * a2); LA D1 = one + de, A2 = a2 * a2, A3 = a3 * a3, ek = de * k3, h = h0; for (int i = 0; i < ps; i++) h = one + (de - ek) * inv2(one + h + h * h);
  LA Q = one - ek * inv2(D1), G = one + r3 * Q * inv2(h), F2 = Q * Q * cu(r3) * inv2((D1 + r3) * cu(G)), h3 = cu(h), F = lift(h3 * cu(d13) * (one - A3), F2, 2), N = F - h3 * cu(d12) * (one - A2) + cu(q) * (A3 - A2); tc = a3.t; return N * inv2(k3 - one); }
// one_box with the six numbers of the tube given as models ; text otherwise that of one_box
// the same with the second chain
inline Res one_env2(const Chart& C, const RW* XE, const RW* YE, char side, const double* lo, const double* hi, int& ta, int& tc) {
  Res R; Box& B = BX; for (int t = 0; t < 3; t++) { B.c[t] = (lo[t] + hi[t]) / 2; B.h[t] = (hi[t] - lo[t]) / 2; } B.eU = C.eU; B.H[0] = 1; for (int t = 0; t < 3; t++) B.H[1 + t] = B.h[t]; for (int k = 0; k < 6; k++) B.H[4 + k] = B.h[PA[k][0]] * B.h[PA[k][1]];
  try {
    std::vector<LA> env(9); env[0] = re(cst(1., C.eU, 0)); env[1] = re(cst(1., 0, 1)); env[2] = re(par(2)); RW Yn[6];
    for (int j = 0; j < 6; j++) {
      RW x = XE[j], y = YE[j]; x.norms(); y.norms(); int t = m12((int)std::nearbyint(std::atan2(y.v[0], x.v[0]) * 6 / M_PI)); R.om[j] = t;
      RW X = add(scal(x, TB.c[t]), scal(y, TB.s[t])), Y = add(scal(y, TB.c[t]), scal(x, -TB.s[t])); Yn[j] = cst(0.); Yn[j].e = Y.mag(); Yn[j].norms(); env[3 + j].t = t; env[3 + j].A = X; env[3 + j].B[1 + j] = cst(1.);
    }
    for (int j = 0; j < 6; j++) Y_[j] = Yn[j];
    std::vector<LA> o = dag(C.P, env); LA A = o[0], Wn = o[1], En = o[2], Sn = o[3], m1 = o[4], m2 = o[5], m3 = o[6], one = re(cst(1.)), O = one + env[2] * env[2], iO = inv(O), P; int nw = C.kp ? C.wo - 1 : C.wo;
    if (C.kp) { LA z = re(cst(1.)); z.B[0] = C.kp == 1 ? par(2) : neg(par(2)); LA K = z * z; P = powa(Wn * inv(K), iO, nw); } else P = powa(Wn, iO, nw);
    if (side == 'N') { m1 = -m1; m2 = -m2; m3 = -m3; }
    LA r2 = flat(wt(one, 12, 0)), r3 = flat(wt(one, 0, 2)), a2 = flat(wt(powa(A, iO, C.nA), C.A0, 0)), a3 = flat(-wt(P, 0, -2)), iff = wt(inv2(Sn), -C.S0, -C.S1), e = flat(wt(En, C.E0, 0)), q = flat(wt(m3, C.D3, 0) * iff), d12 = flat(wt(m1, C.D1, 0)), d13 = flat(wt(m2, C.D2, 0));
    LA mu = chain2(r2, r3, a2, a3, e, flat(iff), q, d12, d13, C.cls, ta, tc); RW b = conv(mu, 0).full(); if (b.none) throw Bad{"imag 0"}; double a = std::fabs(b.v[0]); if (a == 0) a = 1e-300;
    for (int t = 0; t < 3; t++) R.m[t] += 3 * std::min(9., std::fabs(b.v[1 + t]) * B.h[t] / a); R.rel = b.v[0] == 0 ? 1e9 : b.dev() / std::fabs(b.v[0]); R.ok = R.rel < .999;
  } catch (const Bad& e) { R.bad = e.s; }
  return R;
}
inline void read_charts(const char* fn, std::map<std::string, Chart>& M) {
  std::ifstream f(fn); std::string w; auto rd = [&](Dag& D, int no) { int n; f >> n; for (int i = 0; i < n; i++) { std::string o; f >> o; Dag::N z{o[0], 0, 0, 0, 0}; if (o == "c") f >> z.x >> z.y; else if (o == "v" || o == "n") f >> z.a; else f >> z.a >> z.b; D.L.push_back(z); } for (int i = 0; i < no; i++) { int q; f >> q; D.o.push_back(q); } };
  while (f >> w) { Chart c; f >> c.tag >> c.cls >> c.eU >> c.A0 >> c.nA >> c.wo >> c.kp >> c.E0 >> c.nE >> c.S0 >> c.S1 >> c.nS >> c.D1 >> c.D2 >> c.D3; Dag F; rd(c.P, 7); rd(F, 6); M[c.tag] = c; }
}
}  // namespace uk
