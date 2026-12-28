// killtree.cpp   usage: killtree CERTS FORMS OUT FROM TO [MAXBOX]: for every pair certificate the search of the tree of its kernel check GKF.killF
// Doubles that follow the integer forms of the check (linear forms, squares, cell test) with a small reserve; the kernel is the judge. CERTS: the lines of certmaker; FORMS: one form name a certificate, in the same order.
// OUT: one line a certificate: OK number form degree boxes full | 11 polynomials (real parts; imaginary parts; two radii) | tree in Lean notation;  or OPEN .. for a certificate with a box that does not close.
// Compile with -ffp-contract=off. Every fused multiply-add is written out as mad(a, b, c) = a b + c with one rounding; the length and the square root of a complex number are written out too: the numbers of a tree are then the same with every compiler and on every machine.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <vector>
#include <algorithm>
#include <fstream>
#include <functional>
using namespace std;
typedef __int128 I;
static string pr(I v) { if (v == 0) return "0"; bool n = v < 0; if (n) v = -v; string s; while (v > 0) { s.push_back('0' + (int)(v % 10)); v /= 10; } if (n) s.push_back('-'); reverse(s.begin(), s.end()); return s; }
static string pz(I v) { return v < 0 ? "(" + pr(v) + ")" : pr(v); }
static inline double mad(double a, double b, double c) { return __builtin_fma(a, b, c); }
struct G { double x, y; };
static inline G gadd(G a, G b) { return {a.x + b.x, a.y + b.y}; }
static inline G gsub(G a, G b) { return {a.x - b.x, a.y - b.y}; }
static inline G gmul(G a, G b) { double u = a.y * b.y, v = a.y * b.x; return {mad(a.x, b.x, -u), mad(a.x, b.y, v)}; }
static inline double nU(G a) { double p = fabs(a.x), q = fabs(a.y); return p <= q ? q + p / 2 : p + q / 2; }
static inline double nL(G a) { double p = fabs(a.x), q = fabs(a.y); return max(max(p, q), (p + q) * 45 / 64); }
const double E0 = 1e-17;
struct LF { G c, g1, g2, g3, g4; double r; double l() const { return nU(g1) + nU(g2) + nU(g3) + nU(g4); } };
static LF add(const LF &a, const LF &b) { return {gadd(a.c, b.c), gadd(a.g1, b.g1), gadd(a.g2, b.g2), gadd(a.g3, b.g3), gadd(a.g4, b.g4), a.r + b.r}; }
static LF sub(const LF &a, const LF &b) { return {gsub(a.c, b.c), gsub(a.g1, b.g1), gsub(a.g2, b.g2), gsub(a.g3, b.g3), gsub(a.g4, b.g4), a.r + b.r}; }
static LF neg(const LF &a) { auto n = [](G g) { return G{-g.x, -g.y}; }; return {n(a.c), n(a.g1), n(a.g2), n(a.g3), n(a.g4), a.r}; }
static LF cst(double v) { return {{v, 0}, {0, 0}, {0, 0}, {0, 0}, {0, 0}, 0}; }
static LF mul(const LF &a, const LF &b) {
  auto m = [&](G x, G y) { return gadd(gmul(a.c, y), gmul(b.c, x)); }; double al = a.l(), bl = b.l();
  return {gmul(a.c, b.c), m(a.g1, b.g1), m(a.g2, b.g2), m(a.g3, b.g3), m(a.g4, b.g4), mad(al, bl, mad(nU(a.c) + al + a.r, b.r, (nU(b.c) + bl) * a.r)) + E0};
}
static double mag(const LF &f) { return nU(f.c) + f.l() + f.r; }
static double low(const LF &f) { return nL(f.c) - (f.l() + f.r); }
static bool inv(const LF &z, LF &o) {
  double n = mad(z.c.x, z.c.x, z.c.y * z.c.y); if (!(n > 1e-28)) return false; G k = {z.c.x / n, -z.c.y / n}; auto h = [&](G g) { G t = gmul(gmul(g, k), k); return G{-t.x, -t.y}; };
  LF c = {k, h(z.g1), h(z.g2), h(z.g3), h(z.g4), 0}; double e = mag(sub(mul(z, c), cst(1))); if (!(e * 2.0001 < 1)) return false; c.r = mag(c) * e / (1 - e) + E0; o = c; return true;
}
static double sre(const LF &f) { return fabs(f.g1.x) + fabs(f.g2.x) + fabs(f.g3.x) + nU(f.g4) + f.r; }
static double sim(const LF &f) { return fabs(f.g1.y) + fabs(f.g2.y) + fabs(f.g3.y) + nU(f.g4) + f.r; }
struct RF { double c, g1, g2, g3, r; };
static RF mv(const RF &f, int k, double A, double W) {
  RF o; o.c = f.c * A; double e = f.c * W; o.g1 = mad(f.g1, A, k == 1 ? e : 0); o.g2 = mad(f.g2, A, k == 2 ? e : 0); o.g3 = mad(f.g3, A, k == 3 ? e : 0);
  o.r = mad(fabs(W), fabs(f.g1) + fabs(f.g2) + fabs(f.g3), f.r * (fabs(A) + fabs(W))) + E0; return o;
}
static const int PL[34][2] = {{0,1},{0,2},{0,3},{1,1},{1,2},{1,3},{2,2},{2,3},{3,3},{4,1},{4,2},{4,3},{5,2},{5,3},{6,3},{7,2},{7,3},{8,3},{9,3},{10,1},{10,2},{10,3},{11,2},{11,3},{12,3},{13,2},{13,3},{14,3},{15,3},{16,2},{16,3},{17,3},{18,3},{19,3}};
static const int ND[5] = {0, 4, 10, 20, 35};
struct Bx { I a[3], w[3]; };
static const double T64 = 18446744073709551616.0;
struct Cert { int id, S, SX; string form; vector<double> pc, h; vector<I> pci, hi; vector<vector<vector<I>>> X; vector<I> rad; bool fam, sp; };
struct CPd { vector<double> re, im; double rr, ri; };
// a coefficient list goes as far as its highest degree with a coefficient that is not zero: 1, 4, 10, 20, 35, .. entries
static int used(const vector<I> &x) { int n = x.size(), m = 0, d = 0, k = 1; for (int i = 0; i < n; i++) if (x[i]) m = i + 1; while (k < m) { d++; k = (d + 1) * (d + 2) * (d + 3) / 6; } return k < n ? k : n; }
static vector<CPd> mkcps(const Cert &c, int dg, vector<vector<I>> *out) {
  vector<CPd> R; int nd = ND[dg];
  for (int j = 0; j < 11; j++) { CPd P; for (int t = 0; t < 2; t++) { const auto &x = c.X[j][t]; I tail = c.rad[j + 11 * t]; int n = used(x); vector<I> q;
      for (int i = 0; i < n; i++) { I v = x[i] << c.SX; if (i < nd) q.push_back(v); else tail += v < 0 ? -v : v; }
      tail += 4096; vector<double> d; for (I v : q) d.push_back((double)v / T64); if (t == 0) { P.re = d; P.rr = (double)tail / T64; } else { P.im = d; P.ri = (double)tail / T64; }
      if (out) { out->push_back(q); out->push_back({tail}); } } R.push_back(P); }
  return R;
}
static LF cplf(const CPd &P, const vector<RF> &F) {
  auto ws = [&](const vector<double> &cs) { RF o = {0, 0, 0, 0, 0}; for (size_t i = 0; i < cs.size(); i++) { const RF &m = F[i]; o.c = mad(cs[i], m.c, o.c); o.g1 = mad(cs[i], m.g1, o.g1); o.g2 = mad(cs[i], m.g2, o.g2); o.g3 = mad(cs[i], m.g3, o.g3); o.r = mad(fabs(cs[i]), m.r, o.r); } return o; };
  RF a = ws(P.re), b = ws(P.im); return {{a.c, b.c}, {a.g1, b.g1}, {a.g2, b.g2}, {a.g3, b.g3}, {0, 0}, a.r + b.r + P.rr + P.ri + E0};
}
static LF parLF(int k, double p, double h, double A, double W) { LF o = cst(mad(h, A, p)); G g = {h * W, 0}; if (k == 1) o.g1 = g; if (k == 2) o.g2 = g; if (k == 3) o.g3 = g; o.r = E0; return o; }
// the integer cell test, in doubles with a reserve
struct ZB { double x, y, r; };
static ZB zb(const LF &f) { return {f.c.x, f.c.y, mad(f.l() + f.r, 1 + 1e-9, 1e-8)}; }
struct ZC { ZB om, xi, Y; double al, l3, h3; };
static double hyp(double x, double y) { return sqrt(mad(x, x, y * y)); }
static bool cellZ(const ZC &o, int s, double a, double b, double p, double q) {
  if (b * 7472 > 2528 * (1 + p + o.l3) * (1 - 1e-7)) return false; double L = 1 + o.l3 + min(p * o.al, q * o.al); if (!(L > 1e-6)) return false;
  double W = 0; for (double l : {o.l3, o.h3}) for (double t : {p, q}) W = max(W, hyp(mad(t, o.om.x, l), t * o.om.y)); W = mad(q, o.om.r, W);
  double Gm = 0; for (double l : {o.l3, o.h3}) for (double t : {p, q}) for (double m : {a, b}) Gm = max(Gm, hyp(mad(s * m, o.Y.x, mad(t, o.xi.x, 1 + l)), mad(t, o.xi.y, s * m * o.Y.y))); Gm += mad(q, o.xi.r, b * o.Y.r);
  double R = mad(1 + p + o.l3, a, mad(p, o.l3, p + o.l3)), RL = R * L; return (1 + q + o.h3 + b) * W * W * W * Gm * Gm * (1 + 1e-6) < RL * RL * RL;
}
static bool autoZ(const ZC &o, int s, int n, double a, double b, double p, double q) {
  if (cellZ(o, s, a, b, p, q)) return true; if (n == 0) return false; if (q - p <= b - a) { double m = (a + b) / 2; return autoZ(o, s, n - 1, a, m, p, q) && autoZ(o, s, n - 1, m, b, p, q); }
  double m = (p + q) / 2; return autoZ(o, s, n - 1, a, b, p, m) && autoZ(o, s, n - 1, a, b, m, q);
}
static bool lptF(const LF &R2, const LF &R3, const LF &az, const LF &om, const LF &xi, const LF &Y, const LF &mu) {
  if (mad(sim(mu), 1 + 1e-9, 1e-14) < fabs(mu.c.y)) return true; ZC o = {zb(om), zb(xi), zb(Y), az.c.x - sre(az) - 2e-9, max(0.0, R3.c.x - sre(R3) - 2e-9), R3.c.x + sre(R3) + 2e-9};
  double p = max(0.0, R2.c.x - sre(R2) - 2e-9), q = R2.c.x + sre(R2) + 2e-9, lo = mu.c.x - sre(mu), hi = mu.c.x + sre(mu);
  if (!(hi < -1e-15) && !autoZ(o, 1, 6, max(0.0, lo - 2e-9), max(0.0, hi) + 2e-9, p, q)) return false;
  if (!(lo > 1e-15) && !autoZ(o, -1, 6, max(0.0, -hi - 2e-9), max(0.0, -lo) + 2e-9, p, q)) return false; return true;
}
struct Sh { LF R2, R3, iq, s3, cA, cB, c1, sq, kp; };
static bool shared(bool fam, const LF &Sg, const LF &W, const LF &x0, Sh &S) {
  LF one = cst(1), q = mul(x0, x0); S.R2 = mul(Sg, Sg); S.R3 = mul(W, W); if (!inv(q, S.iq)) return false;
  if (!fam) { S.s3 = mul(S.R2, Sg); LF A2 = mul(S.R2, q); S.cA = mul(sub(A2, one), S.s3); S.cB = mul(add(A2, add(S.R2, S.R3)), S.s3); S.c1 = add(one, S.iq); S.sq = S.R2; }
  else { LF v; S.sq = mul(S.R2, S.R2); S.s3 = mul(S.sq, S.R2); S.cA = sub(q, S.sq); S.cB = S.cA; S.c1 = add(one, S.R3); if (!inv(add(q, S.s3), v)) return false; LF o2 = mul(mul(S.R3, S.R3), mul(q, v)); S.kp = mul(o2, o2); }
  return true;
}
static LF cub(const LF &x) { return mul(mul(x, x), x); }
// margin of the mass test (> 1: passes); mu0 = the form (for the choice of the cut); full: pass of the size test
static double pt(bool fam, bool full, const Sh &S, const LF &X2, const LF &X1, const LF &X3, const LF &X4, const LF &X5, LF &mu, bool &ok) {
  ok = false; if (!(low(X2) > 1e-12)) return 0; LF one = cst(1), X2c = cub(X2), X1c = cub(X1), X3c = cub(X3), X4q = mul(X4, X4), X4c = mul(X4q, X4), X5c = cub(X5), t, N, D, iD;
  if (!fam) { t = add(X4c, mul(S.cA, X3c)); N = sub(mul(X2c, add(mul(t, S.c1), mul(S.R3, X4c))), mul(S.cB, X5c)); D = sub(X1c, X2c); }
  else { t = add(mul(S.sq, X4c), mul(S.cA, X3c)); LF br = add(mul(X2, sub(X3c, X4c)), mul(S.kp, sub(mul(X4c, X2c), X5c)));   // the fifth row takes the factor sigma^4 out
    N = add(add(mul(S.iq, mul(mul(X1, X1), br)), sub(mul(X2c, sub(mul(X4c, S.c1), X3c)), mul(S.R3, X5c))), mul(S.R2, sub(mul(X2c, mul(S.iq, t)), X5c))); D = sub(X1c, mul(S.s3, X2c)); }
  if (!inv(D, iD)) return 0; mu = mul(N, iD); double mg = fabs(mu.c.y) / (sim(mu) + 1e-300); if (!full) { ok = mg > 1.0002; return mg; }
  LF iX1, Y; if (!inv(X1, iX1) || !inv(X4c, Y)) return mg; LF iE = mul(X2, iX1), az, xi, om;
  if (!fam) { LF is; if (!inv(S.R2, is)) return mg; az = mul(S.iq, is); xi = add(az, mul(sub(one, az), mul(S.s3, mul(X3c, Y)))); om = sub(mul(S.R3, az), mul(mul(add(add(one, S.R3), S.iq), X4q), sub(az, mul(iE, iE)))); ok = lptF(S.R2, S.R3, az, om, xi, Y, mu); }
  else { az = mul(S.sq, S.iq); xi = add(az, mul(sub(one, az), mul(X3c, Y))); om = sub(mul(S.R3, az), mul(mul(add(add(one, S.R3), mul(S.s3, S.iq)), X4q), sub(az, mul(S.sq, mul(iE, iE))))); ok = lptF(S.R2, S.R3, az, om, xi, Y, mul(S.s3, mu)); }
  return mg;
}
// Length and square root of a complex number, written out of published formulas (no code of another library), so that they do not hang on the C library.
// Length: C. F. Borges, An Improved Algorithm for hypot(a,b), arXiv:1904.09481 (2019): where b is more than half of a, a^2 + b^2 = 2ab + (a - b)^2, and only one of the two products is rounded.
static double length2(double x, double y) { double a = fabs(x), b = fabs(y); if (a < b) swap(a, b); if (b * 0x1p54 <= a) return a + b; double d = a - b; return sqrt(2 * b >= a ? mad(2 * b, a, d * d) : mad(a, a, b * b)); }
// Root of x + iy: with t = sqrt((|z| + |x|) / 2) and w = |y| / (2t) it is t + iw or w + it, by the sign of x, with the sign of y.
static G root2(G z) { double t = sqrt(.5 * (length2(z.x, z.y) + fabs(z.x))); if (t == 0) return {0, z.y}; double w = fabs(z.y) / (2 * t); return z.x > 0 ? G{t, copysign(w, z.y)} : G{w, copysign(t, z.y)}; }
struct Ev { bool ok; int mode; I x, y; double mg; double cut[3]; };
static Ev evalBox(const Cert &c, const vector<CPd> &cp, int dg, const Bx &B, bool tryfull) {
  Ev R; R.ok = false; R.mode = -1; R.x = R.y = 0; R.mg = 0; double a[3], w[3]; for (int i = 0; i < 3; i++) { a[i] = (double)B.a[i] / T64; w[i] = (double)B.w[i] / T64; R.cut[i] = w[i]; }
  vector<RF> F = {{1, 0, 0, 0, 0}}; for (int i = 0; i < ND[dg] - 1; i++) { int k = PL[i][1]; F.push_back(mv(F[PL[i][0]], k, a[k - 1], w[k - 1])); }
  LF u[11]; for (int j = 0; j < 11; j++) u[j] = cplf(cp[j], F); LF Sg = parLF(1, c.pc[0], c.h[0], a[0], w[0]), W = parLF(2, c.pc[1], c.h[1], a[1], w[1]); Sh S; if (!shared(c.fam, Sg, W, u[0], S)) return R;
  auto root = [&](const LF &h, bool full, double &mg, LF &mu, bool &ok) { LF P = add(u[1], h), Q = add(u[3], mul(u[4], h)), X3 = add(u[5], mul(u[6], h)), X4 = add(u[7], mul(u[8], h)), X5 = add(u[9], mul(u[10], h)); mg = c.sp ? pt(c.fam, full, S, Q, P, X3, X4, X5, mu, ok) : pt(c.fam, full, S, P, Q, X3, X4, X5, mu, ok); };
  // two separate zeros
  G tg = root2(u[2].c); double n2 = 2 * mad(tg.x, tg.x, tg.y * tg.y); double best = -1; double gg[3] = {0, 0, 0};
  if (n2 > 1e-24) { I xi = (I)(tg.x * T64), yi = (I)(tg.y * T64); auto gd = [&](G g) { return G{mad(g.x, tg.x, g.y * tg.y) / n2, mad(g.y, tg.x, -(g.x * tg.y)) / n2}; }; LF Rt = {tg, gd(u[2].g1), gd(u[2].g2), gd(u[2].g3), {0, 0}, 0};
    if (low(Rt) > 1e-9) { double rd = mad(mag(sub(u[2], mul(Rt, Rt))) / low(Rt), 1 + 1e-9, 1e-17); LF hp = Rt, hm = neg(Rt); hp.g4 = {rd, 0}; hm.g4 = {rd, 0}; double m1, m2; LF mu1, mu2; bool o1, o2; mu1 = mu2 = cst(0); root(hp, false, m1, mu1, o1); root(hm, false, m2, mu2, o2); best = min(m1, m2);
      for (const LF &m : {mu1, mu2}) { double d = fabs(m.c.y) + 1e-300; gg[0] = max(gg[0], fabs(m.g1.y) / d); gg[1] = max(gg[1], fabs(m.g2.y) / d); gg[2] = max(gg[2], fabs(m.g3.y) / d); }
      if (o1 && o2) { R.ok = true; R.mode = 1; R.x = xi; R.y = yi; R.mg = best; return R; }
      if (tryfull) { bool f1 = false, f2 = false; root(hp, true, m1, mu1, f1); if (f1) root(hm, true, m2, mu2, f2); if (f1 && f2) { R.ok = true; R.mode = 3; R.x = xi; R.y = yi; R.mg = best; return R; } } } }
  { double x = mad(sqrt(mag(u[2])), 1 + 1e-9, 1e-12); LF h = cst(0); h.g4 = {x, 0}; double m1; LF mu1 = cst(0); bool o1; root(h, false, m1, mu1, o1); if (o1) { R.ok = true; R.mode = 0; R.x = (I)(x * T64); R.mg = m1; return R; }
    if (tryfull) { root(h, true, m1, mu1, o1); if (o1) { R.ok = true; R.mode = 2; R.x = (I)(x * T64); R.mg = m1; return R; } }
    if (m1 > best) { best = m1; double d = fabs(mu1.c.y) + 1e-300; gg[0] = fabs(mu1.g1.y) / d; gg[1] = fabs(mu1.g2.y) / d; gg[2] = fabs(mu1.g3.y) / d; } }
  R.mg = best; for (int i = 0; i < 3; i++) R.cut[i] = gg[i]; return R;
}
struct Tr { string s; int n, nf, no; };
static int MAXB = 64;
static bool half(const Bx &B, int k, Bx &l, Bx &r) { if (B.w[k] & 1) return false; I h = B.w[k] >> 1; l = r = B; l.a[k] -= h; l.w[k] = h; r.a[k] += h; r.w[k] = h; return true; }
static Tr grow(const Cert &c, const vector<CPd> &cp, int dg, const Bx &B, int depth, int &budget, const Ev *pre) {
  Ev e = pre ? *pre : evalBox(c, cp, dg, B, true); if (e.ok) return {string("(.leaf ") + to_string(e.mode) + " " + pz(e.x) + " " + pz(e.y) + ")", 1, e.mode >= 2, 0};
  if (depth == 0 || budget <= 0) return {"OPEN", 0, 0, 1}; budget--;
  // cut: the axis whose halves have the best smaller margin
  int bk = -1; double bs = -1; Ev bl, br; Bx Bl, Br; for (int k = 0; k < 3; k++) { Bx l, r; if (!half(B, k, l, r)) continue; Ev el = evalBox(c, cp, dg, l, true), er = evalBox(c, cp, dg, r, true); double s = (el.ok ? 4 + min(el.mg, 1.0) : el.mg) + (er.ok ? 4 + min(er.mg, 1.0) : er.mg); if (!el.ok && !er.ok) s = mad(.1, max(el.mg, er.mg), min(el.mg, er.mg)); if (s > bs) { bs = s; bk = k; bl = el; br = er; Bl = l; Br = r; } }
  if (bk < 0) return {"OPEN", 0, 0, 1}; Tr a = grow(c, cp, dg, Bl, depth - 1, budget, &bl), b = grow(c, cp, dg, Br, depth - 1, budget, &br); return {"(.n" + to_string(bk + 1) + " " + a.s + " " + b.s + ")", a.n + b.n, a.nf + b.nf, a.no + b.no};
}
static const char *skipto(const char *p, const char *k) { const char *q = strstr(p, k); return q ? q + strlen(k) : nullptr; }
static I rdI(const char *&p) { while (*p != '-' && (*p < '0' || *p > '9')) p++; bool n = *p == '-'; if (n) p++; I v = 0; while (*p >= '0' && *p <= '9') v = v * 10 + (*p++ - '0'); return n ? -v : v; }
static void rdL(const char *&p, vector<I> &o) { while (*p != '[') p++; p++; while (*p == ' ') p++; if (*p == ']') { p++; return; } while (true) { o.push_back(rdI(p)); while (*p == ' ') p++; if (*p == ']') { p++; return; } } }
int main(int ac, char **av) {
  ifstream f(av[1]), g(av[2]); FILE *o = fopen(av[3], "w"); int from = atoi(av[4]), to = atoi(av[5]); if (ac > 6) MAXB = atoi(av[6]); vector<string> fm; string s; while (getline(g, s)) if (s.size()) fm.push_back(s);
  int id = -1; long tot = 0, box = 0, opn = 0, full = 0; while (getline(f, s)) { size_t ct = s.find("\"cert\""); if (ct == string::npos || ct > 20) continue; id++; if (id < from || id >= to) continue; Cert c; c.id = id; c.form = fm.at(id); const char *p = s.c_str(), *q;
    c.S = 64; c.SX = 20; if ((q = skipto(p, "\"S\":"))) c.S = (int)rdI(q); if ((q = skipto(p, "\"SX\":"))) c.SX = (int)rdI(q); q = skipto(p, "\"pc\":"); rdL(q, c.pci); q = skipto(p, "\"h\":"); rdL(q, c.hi); q = skipto(p, "\"rad\":"); rdL(q, c.rad);
    q = skipto(p, "\"X\":"); while (*q != '[') q++; q++; for (int j = 0; j < 11; j++) { while (*q != '[') q++; q++; vector<vector<I>> z(2); rdL(q, z[0]); rdL(q, z[1]); c.X.push_back(z); }
    if (c.S != 64) { fprintf(o, "S80 %d %s\n", id, c.form.c_str()); opn++; tot++; continue; }
    for (int i = 0; i < 3; i++) { c.pc.push_back((double)c.pci[i] / T64); c.h.push_back((double)c.hi[i] / T64); } c.fam = c.form == "HZ" || c.form == "NZ1" || c.form == "NZ2"; c.sp = c.form == "MZ1S" || c.form == "MZ2S";
    Bx B; I one = (I)1 << 64; B.a[0] = B.a[1] = B.a[2] = 0; B.w[0] = one + ((I)1 << 31); B.w[1] = one + ((I)3 << 30); B.w[2] = one + ((I)5 << 29);
    double bc = 1e300; Tr bt; int bd = 0; for (int dg = 1; dg <= 4; dg++) { vector<CPd> cp = mkcps(c, dg, nullptr); int bud = MAXB; if (bc < 1e299) bud = min(MAXB, (int)(bc / mad(.12, ND[dg], 1.0)) + 1); Tr t = grow(c, cp, dg, B, 14, bud, nullptr); if (t.no) { if (bc > 1e299 && dg == 4) { bt = t; bd = dg; } continue; } double cost = mad(t.n, mad(.12, ND[dg], 1.0), t.nf); if (cost < bc) { bc = cost; bt = t; bd = dg; } }
    tot++; box += bt.n; full += bt.nf; if (bc > 1e299) { opn++; fprintf(o, "OPEN %d %s %d %d\n", id, c.form.c_str(), bt.n, bt.no); continue; }
    vector<vector<I>> P; mkcps(c, bd, &P); fprintf(o, "OK %d %s %d %d %d |", id, c.form.c_str(), bd, bt.n, bt.nf); for (int j = 0; j < 11; j++) { for (int t = 0; t < 2; t++) { fprintf(o, " ["); const auto &v = P[4 * j + 2 * t]; for (size_t i = 0; i < v.size(); i++) fprintf(o, "%s%s", i ? ", " : "", pr(v[i]).c_str()); fprintf(o, "]"); } fprintf(o, " %s %s;", pr(P[4 * j + 1][0]).c_str(), pr(P[4 * j + 3][0]).c_str()); } fprintf(o, "| %s\n", bt.s.c_str()); }
  fclose(o); printf("%s certs %ld boxes %ld full %ld open %ld\n", av[1], tot, box, full, opn); return 0;
}
