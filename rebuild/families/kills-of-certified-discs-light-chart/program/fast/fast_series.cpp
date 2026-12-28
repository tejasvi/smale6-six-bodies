// fast_series.cpp: the centre of a certificate as polynomials in the three parameters (the Newton steps of mixcore_twin_v4.newton, only their coefficients), coefficient by coefficient with 128 bit whole numbers.
// The same whole numbers as in the Python program.  Build: see build.sh .  The arithmetic is that of program/fast_certificates.cpp in the folder certified-discs-light-chart.
#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <string>
#include <sys/stat.h>
#include <thread>
#include <vector>
using namespace std;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
struct Bad { const char *why; };

// ---------------------------------------------------------------- 256 bits without a sign
struct U256 {
  u128 lo = 0, hi = 0;
  void add(u128 v) { u128 t = lo + v; if (t < lo) hi++; lo = t; }
  void add(const U256 &v) { add(v.lo); hi += v.hi; }
  void mul(u128 x, u128 y) { if (!x || !y) return; u64 xl = (u64)x, xh = (u64)(x >> 64), yl = (u64)y, yh = (u64)(y >> 64); if (!xh && !yh) { add((u128)xl * yl); return; } u128 b = (u128)xh * yl, c = (u128)xl * yh; add((u128)xl * yl); add(b << 64); add(c << 64); hi += (b >> 64) + (c >> 64) + (u128)xh * yh; }
  u128 shr64() const { if (hi >> 64) throw Bad{"too large"}; return (lo >> 64) | (hi << 64); }
  u128 ceil64() const { U256 t = *this; t.add((((u128)1) << 64) - 1); return t.shr64(); }
  bool operator<(const U256 &o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
  double dbl() const { // the nearest double, ties to even
    if (!hi) return (double)lo; int b = 128 - ((u64)(hi >> 64) ? __builtin_clzll((u64)(hi >> 64)) : 64 + __builtin_clzll((u64)hi)); u128 top = b == 128 ? hi : (hi << (128 - b)) | (lo >> b); bool rest = b == 128 ? lo != 0 : (lo << (128 - b)) != 0; if (rest) top |= 1; return ldexp((double)top, b); }
};
static inline u128 ab(i128 v) { return v < 0 ? -(u128)v : (u128)v; }

// ---------------------------------------------------------------- monomials, by degree and in the order of the Lean files
static const int GX = 9; struct Mono { int a[3]; }; struct Pr { short i, j; }; static vector<Mono> MX; static int NX[GX + 2];
// for the largest degrees dx, dy that occur in the two factors: the pairs of monomials for each monomial of the product, one behind the other
struct Pairs { vector<Pr> p; vector<int> from; }; static Pairs PL[GX + 1][GX + 1]; static once_flag PO[GX + 1][GX + 1];
static const int WT[13][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}, {92, 118}, {114, 162}, {166, 196}, {221, 255}, {221, 261}};
static map<array<int, 3>, int> INDEX;
static void tables() { map<array<int, 3>, int> IX; for (int d = 0; d <= GX; d++) { NX[d] = MX.size(); for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { IX[{a, b, d - a - b}] = MX.size(); MX.push_back({{a, b, d - a - b}}); } } NX[GX + 1] = MX.size(); INDEX = IX; }
static const Pairs &pairs(int dx, int dy) { call_once(PO[dx][dy], [&]() { vector<vector<Pr>> q(MX.size()); auto deg = [](const Mono &m) { return m.a[0] + m.a[1] + m.a[2]; }; for (int i = 0; i < NX[dx + 1]; i++) for (int j = 0; j < NX[dy + 1]; j++) if (deg(MX[i]) + deg(MX[j]) <= GX) q[INDEX[{MX[i].a[0] + MX[j].a[0], MX[i].a[1] + MX[j].a[1], MX[i].a[2] + MX[j].a[2]}]].push_back({(short)i, (short)j}); Pairs &P = PL[dx][dy]; P.from.push_back(0); for (auto &v : q) { P.p.insert(P.p.end(), v.begin(), v.end()); P.from.push_back(P.p.size()); } }); return PL[dx][dy]; }
static inline int nmon(int D) { return NX[D + 1]; }

// ---------------------------------------------------------------- one real polynomial: coefficients, error bound; a complex one: two of them
struct P { array<i128, 220> d; };
typedef vector<i128> V; struct Tm { V d; u128 e = 0; }; struct Ct { Tm r, i; };
static u128 l1(const V &x, int a, int b) { u128 s = 0; for (int k = a; k < b; k++) s += ab(x[k]); return s; }
static inline i128 sm(i128 v) { if (v >= ((i128)1 << 125) || v <= -((i128)1 << 125)) throw Bad{"coefficient too large"}; return v; }
static Tm tzero(int D) { return {V(nmon(D), 0), 0}; }
static Tm tconst(int D, i128 v) { Tm z = tzero(D); z.d[0] = v; return z; }
static Ct ccst(int D, i64 a, i64 b) { return {tconst(D, (i128)a << 64), tconst(D, (i128)b << 64)}; }
static Tm tadd(const Tm &x, const Tm &y, int s) { Tm z; size_t n = x.d.size(); z.d.resize(n); if (s > 0) for (size_t k = 0; k < n; k++) z.d[k] = sm(x.d[k] + y.d[k]); else for (size_t k = 0; k < n; k++) z.d[k] = sm(x.d[k] - y.d[k]); z.e = x.e + y.e; return z; }
static Ct cadd(const Ct &x, const Ct &y, int s = 1) { return {tadd(x.r, y.r, s), tadd(x.i, y.i, s)}; }
static Tm tneg(const Tm &x) { Tm z = x; for (i128 &v : z.d) v = -v; return z; }
static Tm tscale(i64 v, const Tm &x) { Tm z; z.d.resize(x.d.size()); for (size_t k = 0; k < x.d.size(); k++) z.d[k] = sm(x.d[k] * v); z.e = x.e * ab(v); return z; }
static Ct ckmul(const Ct &x, i64 a, i64 b) { if (b == 0) return {tscale(a, x.r), tscale(a, x.i)}; if (a == 0) return {tneg(tscale(b, x.i)), tscale(b, x.r)}; return {tadd(tscale(a, x.r), tscale(b, x.i), -1), tadd(tscale(a, x.i), tscale(b, x.r), 1)}; }
static Tm tlin(int D, i128 c, i128 h, int ax) { Tm z = tzero(D); z.d[0] = c; if (D == 0) { z.e = ab(h); return z; } z.d[1 + ax] += h; return z; }
// floor by 2^64 of the kept coefficients of x * y; the sums are taken modulo 2^192, their size is looked at before (room)
static void keepmul(const Pairs &Q, int n, const i128 *x, const i128 *y, i128 *o) {
  for (int t = 0; t < n; t++) { u128 L0 = 0, L1 = 0; u64 L2 = 0; const Pr *p = Q.p.data() + Q.from[t], *e = Q.p.data() + Q.from[t + 1];
    for (; p != e; p++) { u128 X = (u128)x[p->i], Y = (u128)y[p->j]; u64 xl = (u64)X, xh = (u64)(X >> 64), yl = (u64)Y, yh = (u64)(Y >> 64); u128 ll = (u128)xl * yl, m1 = (u128)xh * yl, m2 = (u128)xl * yh; L0 += (u64)ll; L1 += (u128)(u64)(ll >> 64) + (u64)m1 + (u64)m2; L2 += (u64)(m1 >> 64) + (u64)(m2 >> 64) + xh * yh - ((u64)((i64)xh >> 63) & yl) - ((u64)((i64)yh >> 63) & xl); }
    L1 += L0 >> 64; L2 += (u64)(L1 >> 64); o[t] = (i128)(((u128)L2 << 64) | (u64)L1); } }
static int topdegree(int D, const V &a, const V &b) { while (D > 0) { bool z = true; for (int k = NX[D]; k < NX[D + 1] && z; k++) z = !a[k] && !b[k]; if (!z) break; D--; } return D; }
static double size1(const i128 *x, int n) { double s = 0; for (int k = 0; k < n; k++) s += fabs((double)x[k]); return s; }
static void room(double x, double y) { if (!(x * y < 0x1p188)) throw Bad{"coefficient too large"}; }
struct Sizes { u128 s[GX + 1], n; Sizes(const V &x, int D) { n = 0; for (int d = 0; d <= D; d++) { s[d] = l1(x, NX[d], NX[d + 1]); n += s[d]; } } };
static void cut(U256 &z, const Sizes &u, const Sizes &v, int D) { u128 tail = 0; for (int i = 0; i < D; i++) { tail += v.s[D - i]; z.mul(u.s[i + 1], tail); } }
// the coefficients of a product, without the error bounds
static Ct prod(int D, const Ct &x, const Ct &y) {
  int n = nmon(D); thread_local V s, p, q, k1, k2, k3; for (V *v : {&s, &p, &q, &k1, &k2, &k3}) v->resize(n); const V &a = x.r.d, &b = x.i.d, &c = y.r.d, &d = y.i.d; for (int k = 0; k < n; k++) { s[k] = a[k] + b[k]; p[k] = c[k] + d[k]; q[k] = d[k] - c[k]; }
  { double A = size1(a.data(), n), B = size1(b.data(), n), C1 = size1(c.data(), n), D1 = size1(d.data(), n); room(C1, A + B); room(B, C1 + D1); room(A, C1 + D1); }
  const Pairs &Q = pairs(topdegree(D, a, b), topdegree(D, c, d)); keepmul(Q, n, s.data(), c.data(), k1.data()); keepmul(Q, n, b.data(), p.data(), k2.data()); keepmul(Q, n, a.data(), q.data(), k3.data()); Ct o; o.r.d.resize(n); o.i.d.resize(n); for (int k = 0; k < n; k++) { o.r.d[k] = sm(k1[k] - k2[k]); o.i.d[k] = sm(k1[k] + k3[k]); } return o; }
// the error bounds of a product: sizes of the two factors, the part cut off, and the bounds they bring along
struct Err { u128 na, nb, nc, nd, plus; U256 re, im; };
static Err errs(int D, const Ct &x, const Ct &y) { Sizes a(x.r.d, D), b(x.i.d, D), c(y.r.d, D), d(y.i.d, D); Err E; E.na = a.n; E.nb = b.n; E.nc = c.n; E.nd = d.n; E.plus = 2 * (u128)nmon(D); cut(E.re, a, c, D); cut(E.re, b, d, D); cut(E.im, a, d, D); cut(E.im, b, c, D); return E; }
static void apply(const Err &E, u128 ae, u128 be, u128 ce, u128 de, u128 &r, u128 &i) { U256 z = E.re; z.mul(E.na, ce); z.mul(E.nc, ae); z.mul(E.nb, de); z.mul(E.nd, be); z.mul(ae, ce); z.mul(be, de); U256 w = E.im; w.mul(E.na, de); w.mul(E.nd, ae); w.mul(E.nb, ce); w.mul(E.nc, be); w.mul(ae, de); w.mul(be, ce); r = z.ceil64() + E.plus; i = w.ceil64() + E.plus; }
static Ct cmul(int D, const Ct &x, const Ct &y) { Ct o = prod(D, x, y); apply(errs(D, x, y), x.r.e, x.i.e, y.r.e, y.i.e, o.r.e, o.i.e); return o; }
static Tm tcast(int S, int D, const Tm &x) { Tm z = tzero(D); int n = min(nmon(S), nmon(D)); for (int k = 0; k < n; k++) z.d[k] = x.d[k]; z.e = x.e + l1(x.d, n, nmon(S)); return z; }
static Ct ccast(int S, int D, const Ct &x) { return {tcast(S, D, x.r), tcast(S, D, x.i)}; }
static Ct csan(Ct x) { for (V *v : {&x.r.d, &x.i.d}) for (i128 c : *v) if (ab(c) >> 125) throw Bad{"coefficient too large"}; x.r.e = x.i.e = 0; return x; }

// ---------------------------------------------------------------- straight-line programs
struct Ins { char o; int a = 0, b = 0; i64 n = 0, m = 0; }; struct Prog { vector<Ins> ins; vector<int> out; string name; };
template <class M> static vector<Ct> values(int D, const vector<Ct> &env, const Prog &Q, M mul) { vector<Ct> R; R.reserve(Q.ins.size());
  for (const Ins &t : Q.ins) switch (t.o) { case 'v': R.push_back(env[t.a]); break; case 'c': R.push_back(ccst(D, t.n, t.m)); break; case 'a': R.push_back(cadd(R[t.a], R[t.b])); break; case 's': R.push_back(cadd(R[t.a], R[t.b], -1)); break; case 'm': R.push_back(mul(D, R[t.a], R[t.b])); break;
      case 'n': R.push_back({tneg(R[t.a].r), tneg(R[t.a].i)}); break; case 'k': R.push_back(ckmul(R[t.a], t.n, t.m)); break; case 'p': { Ct q = R[t.a]; for (int z = 0; z < t.b - 2; z++) q = mul(D, q, R[t.a]); R.push_back(mul(D, q, R[t.a])); break; } default: throw Bad{"unknown step"}; }
  return R; }
static Ct ser(int D, const Ct &x, const Ct &y) { return prod(D, x, y); }
typedef vector<Ct> CV; static once_flag ONCE;
static i128 two(const u64 *p) { return (i128)(((u128)p[1] << 64) | p[0]); }
// ins: five numbers a step (letter, a, b, n, m); pc, h, x0, y0, X: two words a number; 0 = done, 1 = a number is too large or a step unknown
extern "C" int centre_series(int steps, const i64 *ins, int n, const i64 *out, int cd, const u64 *pc_, const u64 *h_, const u64 *x0, const u64 *y0, u64 *O) { try {
  call_once(ONCE, tables); if (cd > GX || cd < 0) return 1; Prog Q; for (int i = 0; i < steps; i++) { Ins t; t.o = (char)ins[5 * i]; t.a = (int)ins[5 * i + 1]; t.b = (int)ins[5 * i + 2]; t.n = ins[5 * i + 3]; t.m = ins[5 * i + 4]; Q.ins.push_back(t); } for (int i = 0; i < n; i++) Q.out.push_back((int)out[i]);
  i128 pc[3], h[3]; for (int i = 0; i < 3; i++) { pc[i] = two(pc_ + 2 * i); h[i] = two(h_ + 2 * i); } CV X; for (int a = 0; a < n; a++) X.push_back({tconst(0, two(x0 + 4 * a)), tconst(0, two(x0 + 4 * a + 2))});
  auto par = [&](int D) { CV e; for (int i = 0; i < 3; i++) e.push_back({tlin(D, pc[i], h[i], i), tzero(D)}); return e; };
  for (int i = 1; i <= cd; i++) { CV XT; for (auto &x : X) XT.push_back(ccast(i - 1, i, x)); CV env = par(i); env.insert(env.end(), XT.begin(), XT.end()); CV R = values(i, env, Q, ser), N; for (int a = 0; a < n; a++) { Ct s{tzero(i), tzero(i)}; for (int j = 0; j < n; j++) s = cadd(s, ser(i, Ct{tconst(i, two(y0 + 4 * (a * n + j))), tconst(i, two(y0 + 4 * (a * n + j) + 2))}, R[Q.out[j]])); N.push_back(cadd(XT[a], s, -1)); } X = move(N); }
  u64 *o = O; for (auto &x : X) for (const V *v : {&x.r.d, &x.i.d}) { if ((int)v->size() != nmon(cd)) return 1; for (i128 c : *v) { *o++ = (u64)(u128)c; *o++ = (u64)((u128)c >> 64); } }
  return 0; } catch (Bad &) { return 1; } }
