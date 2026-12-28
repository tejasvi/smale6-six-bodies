/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
// codec.cpp: Taylor models of solutions, packed: what a new whole-number computation gives again is left out.
//   enc HEADS LIST OUT        : a tar stream on stdin; every member whose module stands in LIST (name TAB sha256) with the right sum -> one record in OUT
//   encfile HEADS OUT FILE..  : the same for single texts
//   lines HEADS RECORDS [core]: records -> the long lines of every tube (series X, Y, magnitudes A, B); core = without the second stream          rows HEADS RECORDS : the long lines N, E of narrow rows
// The prediction of the centre series X: Newton steps with a constant inverse in fixed point (96 fractional bits, 128-bit integers); where numbers grow too large for that, double_order.c from the constant terms.
// The prediction of the inverse series Y: double_order.c, the operations of the search in their old order, on the X that stands in the text: most numbers come out exactly.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <vector>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <array>
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <atomic>
#include <memory>
using namespace std;
// double_order.c.  A program is given by np, op, a, b, kr, ki; its outputs are the nu equations; pc, h: centre and half widths of the box
#define PROGRAM int np, const int *op, const int *a, const int *b, const double *kr, const double *ki, int nu, const int *out, const double *pc, const double *h
extern "C" {
int centre_series(PROGRAM, const double *x0, int cd, int form, double *X);
int inverse_series(PROGRAM, const double *X, int cd, int yd, int form, double *Y, double *M);
int output_sizes(PROGRAM, const double *X, int cd, double *M);
}
typedef __int128 i128; typedef unsigned __int128 u128; typedef int64_t i64; typedef uint64_t u64; typedef uint8_t u8; typedef uint32_t u32;
static const u32 MAGIC = 0x32544346;      // "FCT2"
static const int F = 96, GM = 7, NM = 120; static thread_local bool OVF;
// ---- monomials in three letters, by degree, inside a degree falling; pairs of a product sorted by target
struct Mono { int a[3]; }; static vector<Mono> MO; static int NC[GM + 2]; struct Pr { short i, j; }; static vector<Pr> PT[NM]; static int UN[3];
static void tables() {
  map<array<int,3>, int> ix; for (int d = 0; d <= GM; d++) { NC[d] = MO.size(); for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { ix[{a, b, d - a - b}] = MO.size(); MO.push_back({{a, b, d - a - b}}); } } NC[GM + 1] = MO.size();
  for (int i = 0; i < NM; i++) for (int j = 0; j < NM; j++) { array<int,3> t = {MO[i].a[0] + MO[j].a[0], MO[i].a[1] + MO[j].a[1], MO[i].a[2] + MO[j].a[2]}; if (t[0] + t[1] + t[2] <= GM) PT[ix[t]].push_back({(short)i, (short)j}); }
  UN[0] = ix[{1, 0, 0}]; UN[1] = ix[{0, 1, 0}]; UN[2] = ix[{0, 0, 1}];
}
static inline int nco(int g) { return NC[g + 1]; }
// ---- wide sums of products of two 128-bit numbers: value = hi * 2^128 + lo * 2^64 (the lowest 64 bits of each product are cut)
struct Acc { u128 lo = 0; i128 hi = 0; inline void add(i128 x, i128 y) { u64 xl = (u64)x, yl = (u64)y; i64 xh = (i64)(x >> 64), yh = (i64)(y >> 64); i128 c1 = (i128)xh * (i128)(u128)yl, c2 = (i128)yh * (i128)(u128)xl; lo += (u64)(((u128)xl * yl) >> 64); lo += (u64)c1; lo += (u64)c2; hi += (c1 >> 64) + (c2 >> 64) + (i128)xh * yh; } };
static const i128 LIM = (i128)1 << 119;                     // |value| < 2^23
static inline i128 chk(i128 v) { if (v >= LIM || v <= -LIM) { OVF = true; return 0; } return v; }
static inline i128 fin(const Acc &p, const Acc &m) { i128 h = p.hi - m.hi; if (h > ((i128)1 << 90) || h < -((i128)1 << 90)) { OVF = true; return 0; } i128 l = (i128)(p.lo) - (i128)(m.lo); return chk((h << 32) + (l >> 32)); }
struct Ser { i128 r[NM], i[NM]; }; typedef vector<Ser> VS;
static inline void zero(Ser &s, int n) { for (int k = 0; k < n; k++) s.r[k] = s.i[k] = 0; }
static void mul(Ser &o, const Ser &a, const Ser &b, int g) {
  int n = nco(g); for (int t = 0; t < n; t++) { Acc p, m, q, z; for (const Pr &x : PT[t]) { i128 ar = a.r[x.i], ai = a.i[x.i], br = b.r[x.j], bi = b.i[x.j]; if (ar) { if (br) p.add(ar, br); if (bi) q.add(ar, bi); } if (ai) { if (bi) m.add(ai, bi); if (br) q.add(ai, br); } } o.r[t] = fin(p, m); o.i[t] = fin(q, z); } }
// ---- programs
struct Ins { char o; int a, b; i128 n, m; int e; }; struct Prog { vector<Ins> ins; vector<int> out; int nu; vector<int> op, a, b; vector<double> kr, ki; void flat() { for (const Ins &t : ins) { int o = t.o == 'v' ? 0 : t.o == 'c' || t.o == 'd' ? 1 : t.o == 'a' ? 2 : t.o == 's' ? 3 : t.o == 'm' ? 4 : t.o == 'n' ? 5 : t.o == 'k' ? 6 : 7; op.push_back(o); a.push_back(o == 1 ? 0 : t.a); b.push_back(o == 1 ? 0 : t.b); kr.push_back(ldexp((double)t.n, t.o == 'd' ? -t.e : 0)); ki.push_back(ldexp((double)t.m, t.o == 'd' ? -t.e : 0)); } } };
static i128 dy(i128 n, int e) { return e <= F ? n << (F - e) : n >> (e - F); }
static void values(const Prog &P, const Ser *par, const Ser *X, VS &V, int g) {
  int n = nco(g); V.resize(P.ins.size()); for (size_t r = 0; r < P.ins.size(); r++) { const Ins &t = P.ins[r]; Ser &o = V[r]; switch (t.o) {
    case 'v': { const Ser &s = t.a < 3 ? par[t.a] : X[t.a - 3]; memcpy(o.r, s.r, n * sizeof(i128)); memcpy(o.i, s.i, n * sizeof(i128)); break; }
    case 'c': zero(o, n); o.r[0] = t.n << F; o.i[0] = t.m << F; break;  case 'd': zero(o, n); o.r[0] = dy(t.n, t.e); o.i[0] = dy(t.m, t.e); break;
    case 'a': for (int k = 0; k < n; k++) { o.r[k] = chk(V[t.a].r[k] + V[t.b].r[k]); o.i[k] = chk(V[t.a].i[k] + V[t.b].i[k]); } break;
    case 's': for (int k = 0; k < n; k++) { o.r[k] = chk(V[t.a].r[k] - V[t.b].r[k]); o.i[k] = chk(V[t.a].i[k] - V[t.b].i[k]); } break;
    case 'n': for (int k = 0; k < n; k++) { o.r[k] = -V[t.a].r[k]; o.i[k] = -V[t.a].i[k]; } break;
    case 'k': for (int k = 0; k < n; k++) { i128 x = V[t.a].r[k], y = V[t.a].i[k]; o.r[k] = chk(x * t.n - y * t.m); o.i[k] = chk(x * t.m + y * t.n); } break;
    case 'm': mul(o, V[t.a], V[t.b], g); break;
    case 'p': { Ser s; mul(o, V[t.a], V[t.a], g); for (int q = 2; q < t.b; q++) { s = o; mul(o, s, V[t.a], g); } break; } } if (OVF) return; } }
typedef vector<vector<pair<int, Ser>>> DS;
static void addto(vector<pair<int, Ser>> &d, int j, const Ser &s, int n, int sg) { for (auto &x : d) if (x.first == j) { for (int k = 0; k < n; k++) { x.second.r[k] = chk(x.second.r[k] + sg * s.r[k]); x.second.i[k] = chk(x.second.i[k] + sg * s.i[k]); } return; } d.emplace_back(j, Ser()); Ser &o = d.back().second; for (int k = 0; k < n; k++) { o.r[k] = sg * s.r[k]; o.i[k] = sg * s.i[k]; } }
static void jacobian(const Prog &P, const VS &V, int g, VS &J) {
  int n = nco(g), nu = P.nu; DS S(P.ins.size()); static thread_local Ser w; for (size_t r = 0; r < P.ins.size(); r++) { const Ins &t = P.ins[r]; auto &d = S[r]; switch (t.o) {
    case 'v': if (t.a >= 3) { Ser s; zero(s, n); s.r[0] = (i128)1 << F; d.emplace_back(t.a - 3, s); } break;
    case 'a': case 's': d = S[t.a]; for (auto &x : S[t.b]) addto(d, x.first, x.second, n, t.o == 'a' ? 1 : -1); break;  case 'n': for (auto &x : S[t.a]) addto(d, x.first, x.second, n, -1); break;
    case 'k': for (auto &x : S[t.a]) { Ser s; for (int k = 0; k < n; k++) { s.r[k] = chk(x.second.r[k] * t.n - x.second.i[k] * t.m); s.i[k] = chk(x.second.r[k] * t.m + x.second.i[k] * t.n); } d.emplace_back(x.first, s); } break;
    case 'm': for (auto &x : S[t.a]) { mul(w, x.second, V[t.b], g); addto(d, x.first, w, n, 1); } for (auto &x : S[t.b]) { mul(w, V[t.a], x.second, g); addto(d, x.first, w, n, 1); } break;
    case 'p': if (!S[t.a].empty()) { Ser q = V[t.a], u; for (int z = 2; z < t.b; z++) { mul(u, q, V[t.a], g); q = u; } for (int k = 0; k < n; k++) { q.r[k] = chk(q.r[k] * t.b); q.i[k] = chk(q.i[k] * t.b); } for (auto &x : S[t.a]) { mul(w, q, x.second, g); d.emplace_back(x.first, w); } } break; } if (OVF) return; }
  J.assign(nu * nu, Ser()); for (auto &s : J) zero(s, n); for (int a = 0; a < nu; a++) for (auto &x : S[P.out[a]]) { memcpy(J[a * nu + x.first].r, x.second.r, n * sizeof(i128)); memcpy(J[a * nu + x.first].i, x.second.i, n * sizeof(i128)); } }
static double dbl(i128 v) { return ldexp((double)v, -F); }  static i128 fix(double v) { if (!(fabs(v) < 8e6)) { OVF = true; return 0; } return (i128)ldexp(v, F); }
struct C { double r, i; };                                   // plain double arithmetic, no fused operations (compile with -ffp-contract=off)
static bool invert(vector<C> A, int n, vector<C> &B) {
  B.assign(n * n, {0, 0}); for (int k = 0; k < n; k++) B[k * n + k].r = 1; for (int c = 0; c < n; c++) { int p = c; double best = -1; for (int r = c; r < n; r++) { double q = A[r * n + c].r * A[r * n + c].r + A[r * n + c].i * A[r * n + c].i; if (q > best) { best = q; p = r; } } if (!(best > 0) || !isfinite(best)) return false;
    if (p != c) for (int k = 0; k < n; k++) { swap(A[p * n + k], A[c * n + k]); swap(B[p * n + k], B[c * n + k]); } C d = A[c * n + c]; double q = d.r * d.r + d.i * d.i; C v = {d.r / q, -d.i / q};
    auto cm = [](C x, C y) { return C{x.r * y.r - x.i * y.i, x.r * y.i + x.i * y.r}; }; for (int k = 0; k < n; k++) { A[c * n + k] = cm(A[c * n + k], v); B[c * n + k] = cm(B[c * n + k], v); }
    for (int r = 0; r < n; r++) if (r != c) { C f = A[r * n + c]; if (f.r == 0 && f.i == 0) continue; for (int k = 0; k < n; k++) { C x = cm(f, A[c * n + k]), y = cm(f, B[c * n + k]); A[r * n + k].r -= x.r; A[r * n + k].i -= x.i; B[r * n + k].r -= y.r; B[r * n + k].i -= y.i; } } } return true; }
static bool constInverse(const VS &J, int nu, vector<Ser> &Y) { vector<C> A(nu * nu), B; for (int k = 0; k < nu * nu; k++) A[k] = {dbl(J[k].r[0]), dbl(J[k].i[0])}; if (!invert(A, nu, B)) return false; Y.assign(nu * nu, Ser()); for (int k = 0; k < nu * nu; k++) { zero(Y[k], NM); Y[k].r[0] = fix(B[k].r); Y[k].i[0] = fix(B[k].i); } return !OVF; }
static void parameters(const i128 pc[3], const i128 h[3], Ser *par) { for (int t = 0; t < 3; t++) { zero(par[t], NM); par[t].r[0] = fix(ldexp((double)pc[t], -64)); par[t].r[UN[t]] = fix(ldexp((double)h[t], -64)); } }
// centre series of degree cd from the constant terms x0 (integers in 2^-64)
static bool predictX(const Prog &P, const i128 pc[3], const i128 h[3], const vector<i128> &x0, int cd, VS &X) {
  OVF = false; int nu = P.nu; Ser par[3]; parameters(pc, h, par); X.assign(nu, Ser()); for (int j = 0; j < nu; j++) { zero(X[j], NM); X[j].r[0] = chk(x0[2 * j] << 32); X[j].i[0] = chk(x0[2 * j + 1] << 32); } if (OVF) return false; VS V, J, Y; values(P, par, X.data(), V, 0); if (OVF) return false; jacobian(P, V, 0, J); if (OVF || !constInverse(J, nu, Y)) return false;
  for (int it = 0; it < cd + 3; it++) { int g = min(it + 1, cd), n = nco(g); values(P, par, X.data(), V, g); if (OVF) return false; VS N = X; for (int a = 0; a < nu; a++) for (int k = 0; k < n; k++) { Acc p, m, q, z; for (int b = 0; b < nu; b++) { const Ser &f = V[P.out[b]]; const Ser &y = Y[a * nu + b]; p.add(y.r[0], f.r[k]); m.add(y.i[0], f.i[k]); q.add(y.r[0], f.i[k]); q.add(y.i[0], f.r[k]); } N[a].r[k] = chk(N[a].r[k] - fin(p, m)); N[a].i[k] = chk(N[a].i[k] - fin(q, z)); } X.swap(N); if (OVF) return false; } return true; }
// ---- what double_order.c gives, as whole multiples of 2^-64
#define PROG P.ins.size(), P.op.data(), P.a.data(), P.b.data(), P.kr.data(), P.ki.data(), P.nu, P.out.data()
static i128 whole(double v) { v = nearbyint(v * 18446744073709551616.); return fabs(v) < 1e36 ? (i128)v : 0; }      // half to even, as the search rounded
static void doubles(const i128 pc[3], const i128 h[3], double *p, double *q) { for (int t = 0; t < 3; t++) { p[t] = ldexp((double)pc[t], -64); q[t] = ldexp((double)h[t], -64); } }
static bool small(const vector<double> &o) { for (double v : o) if (!(fabs(v) < 1e15)) return false; return true; }
// centre series of degree cd out of its constant terms: in fixed point, and in double precision where a number is too large for that
static bool forecastX(const Prog &P, const i128 pc[3], const i128 h[3], const vector<i128> &x0, int cd, vector<i128> &O) {
  int nu = P.nu, n = nco(cd); O.assign(2 * nu * n, 0); VS X;
  if (predictX(P, pc, h, x0, cd, X)) { for (int j = 0; j < 2 * nu; j++) for (int k = 0; k < n; k++) O[j * n + k] = ((j & 1 ? X[j / 2].i[k] : X[j / 2].r[k]) + ((i128)1 << 31)) >> 32; return true; }
  double p[3], q[3]; doubles(pc, h, p, q); vector<double> s(2 * nu), o(2 * nu * n); for (int j = 0; j < 2 * nu; j++) s[j] = ldexp((double)x0[j], -64);
  if (centre_series(PROG, p, q, s.data(), cd, 0, o.data()) || !small(o)) return false;
  for (int j = 0; j < nu; j++) for (int k = 0; k < n; k++) for (int r = 0; r < 2; r++) O[(2 * j + r) * n + k] = whole(o[2 * (j * n + k) + r]);
  return true; }
// inverse series of degree yd out of X (degree cd) as it stands in the text; low: places of X below 2^-64, in units of 2^-80; M: sums of sizes, see double_order.c
static bool forecastY(const Prog &P, const i128 pc[3], const i128 h[3], const vector<i128> &X, int cd, int yd, int form, vector<i128> &O, const vector<int> *low = nullptr, vector<double> *M = nullptr) {
  int nu = P.nu, m = nco(cd), n = nco(yd), N = nu * nu; O.assign(2 * N * n, 0); double p[3], q[3]; doubles(pc, h, p, q); vector<double> x(2 * nu * m), o(2 * N * n); if (M) M->assign(N * n, 0);
  for (int j = 0; j < nu; j++) for (int k = 0; k < m; k++) for (int r = 0; r < 2; r++) { int i = (2 * j + r) * m + k; x[2 * (j * m + k) + r] = low ? ldexp((double)((X[i] << 16) + (*low)[i]), -80) : ldexp((double)X[i], -64); }
  if (inverse_series(PROG, p, q, x.data(), cd, yd, form, o.data(), M ? M->data() : nullptr) || !small(o)) return false;
  for (int c = 0; c < N; c++) for (int k = 0; k < n; k++) for (int r = 0; r < 2; r++) O[(2 * c + r) * n + k] = whole(o[2 * (c * n + k) + r]);
  return true; }
// ---- range coder with adaptive bits
struct RC { vector<u8> o; u64 low = 0; u32 rng = 0xFFFFFFFFu; u8 cache = 0; u64 csz = 1; const u8 *p = nullptr, *e = nullptr; u32 code = 0; bool en;
  RC() : en(true) {}
  RC(const u8 *a, const u8 *b) : p(a), e(b), en(false) { for (int i = 0; i < 5; i++) code = code << 8 | nx(); }
  u8 nx() { return p < e ? *p++ : 0; }
  void sh() { if ((u32)low < 0xFF000000u || (low >> 32)) { u8 t = cache; do { o.push_back(t + (u8)(low >> 32)); t = 0xFF; } while (--csz); cache = (u8)((u32)low >> 24); } csz++; low = (u32)low << 8; }
  void flush() { for (int i = 0; i < 5; i++) sh(); while (!o.empty() && o.back() == 0) o.pop_back(); }
  void next() { while (rng < (1u << 24)) { rng <<= 8; if (en) sh(); else code = code << 8 | nx(); } }
  u128 raw(u128 v, int n) { u128 r = 0; for (int i = n - 1; i >= 0; i--) { int b = (int)(v >> i & 1); rng >>= 1; if (en) { if (b) low += rng; } else { b = code >= rng; if (b) code -= rng; } next(); r = r << 1 | (unsigned)b; } return r; } };
struct Bit { uint16_t p = 32768, n = 0; };      // chance of a one in 1/65536, number of steps so far
struct Model { Bit z[2][16], u[49][66], m[66], es; };      // z: a lost place is zero; u: length of a difference, by the size to expect; m: its second digit; es: no multiple of the last place
static int abit(RC &c, Bit &m, int b) {      // the first steps are quick
  u32 p = m.p < 64 ? 64 : m.p > 65472 ? 65472 : m.p, w = (c.rng >> 16) * p; if (!c.en) b = c.code < w;
  if (b) c.rng = w; else { if (c.en) c.low += w; else c.code -= w; c.rng -= w; }
  c.next(); i64 r = 131072 / (2 * m.n + 3); m.p = (uint16_t)(m.p + (b ? ((65535 - m.p) * r >> 16) : -(m.p * r >> 16))); if (m.n < 60) m.n++; return b; }
static int blen(i128 v) { u128 a = v < 0 ? -(u128)v : (u128)v; int n = 0; if (a >> 64) { n = 64; a >>= 64; } return a ? n + 64 - __builtin_clzll((u64)a) : n; }
// a whole number: its length one step after the other, then sign and digits
static i128 diff(RC &c, Model &M, int k, i128 v) {
  int n = c.en ? blen(v) : 0, i = 0; while (i < 64 && !abit(c, M.u[k][i], i == n)) i++;
  if (i == 64) return (i128)c.raw((u128)v, 127) << 1 >> 1;
  if (!i) return 0;
  u128 a = v < 0 ? -(u128)v : (u128)v, r = 1; int g = (int)c.raw(v < 0, 1);
  if (i > 1) r = 2 | (unsigned)abit(c, M.m[i], (int)(a >> (i - 2) & 1));
  if (i > 2) r = r << (i - 2) | c.raw(a & (((u128)1 << (i - 2)) - 1), i - 2);
  return g ? -(i128)r : (i128)r; }
// the number t beside its forecast w: the difference in units of the last place of a double of that size; E = error to expect, in units of 2^-64: one context for every factor sqrt 2 of E
static void near(RC &c, Model &M, i128 w, double E, i128 &t) {
  int s = max(0, blen(w) - 53), x = -99; double q = ldexp(E, -s); q *= q; if (q > 0 && q < 1e200) frexp(q, &x);
  bool o = c.en && ((t - w) & (((i128)1 << s) - 1)) != 0; if (s) o = abit(c, M.es, o);
  if (o) t = w + diff(c, M, 47, t - w); else t = w + (diff(c, M, min(46, max(0, x + 16)), c.en ? (t - w) >> s : 0) << s); }
struct Tube { int nu = 0, cd = 0, yd = 0; i128 pc[3], h[3]; vector<i128> X, Y; };
// ---- the centre series X.  Its last places come from rounding errors of the search, which nobody can find again; they stand as differences.
// error to expect in the series S (units of 2^-64): the sums that are added up in the equations, times the inverse of the Jacobian at the centre
static void expectX(const Prog &P, const Tube &T, const vector<i128> &S, int cd, vector<double> &E) {
  int nu = P.nu, n = nco(cd); double p[3], q[3]; doubles(T.pc, T.h, p, q); vector<double> x(2 * nu * n), x0(2 * nu), M(nu * n, 0), Y(2 * nu * nu, 0); E.assign(nu * n, 0);
  for (int j = 0; j < nu; j++) for (int r = 0; r < 2; r++) { for (int k = 0; k < n; k++) x[2 * (j * n + k) + r] = ldexp((double)S[(2 * j + r) * n + k], -64); x0[2 * j + r] = x[2 * j * n + r]; }
  if (output_sizes(PROG, p, q, x.data(), cd, M.data()) || inverse_series(PROG, p, q, x0.data(), 0, 0, 0, Y.data(), nullptr)) return;
  for (int i = 0; i < nu; i++) for (int l = 0; l < nu; l++) { double f = fabs(Y[2 * (i * nu + l)]) + fabs(Y[2 * (i * nu + l) + 1]); if (f > 0) for (int k = 0; k < n; k++) E[i * n + k] += f * M[l * n + k]; }
  for (double &v : E) v = ldexp(v, 11); }
struct PreX { bool have = false, ok = false; vector<i128> S; };
// a start in units of 2^-20; the constant terms beside the root that Newton steps find from it; all further terms beside the series that follows from the constant terms
static void code_centre(RC &c, Model &M, const Prog &P, Tube &T, PreX *pre = nullptr) {
  int nu = T.nu, NX = nco(T.cd); T.X.resize(2 * nu * NX); vector<i128> x0(2 * nu); vector<double> x(2 * nu), y, E; double p[3], q[3]; doubles(T.pc, T.h, p, q);
  for (int j = 0; j < 2 * nu; j++) x[j] = ldexp((double)diff(c, M, 48, c.en ? (T.X[j * NX] + ((i128)1 << 43)) >> 44 : 0), -20);
  y = x; for (int r = 0; r < 4; r++) if (centre_series(PROG, p, q, y.data(), 0, 0, y.data())) y = x;
  for (int j = 0; j < 2 * nu; j++) x0[j] = whole(fabs(y[j] - x[j]) < 1e-3 ? y[j] : x[j]);
  expectX(P, T, x0, 0, E); for (int j = 0; j < 2 * nu; j++) { near(c, M, x0[j], E[j / 2], T.X[j * NX]); x0[j] = T.X[j * NX]; }
  PreX own; PreX &e = pre ? *pre : own; if (!e.have) { e.ok = forecastX(P, T.pc, T.h, x0, T.cd, e.S); e.have = true; }
  expectX(P, T, e.S, T.cd, E); for (int j = 0; j < 2 * nu; j++) for (int k = 1; k < NX; k++) near(c, M, e.S[j * NX + k], E[j / 2 * NX + k], T.X[j * NX + k]); }
// ---- the inverse series Y.  The search made it out of the double precision numbers of X by the operations of double_order.c.  So Y comes out exactly wherever the text still has these numbers in full;
// numbers of X below 2^-12 lost their last places there, because the text holds whole multiples of 2^-64.  As many of these places as Y can feel are kept in the table (low); with them most numbers of Y are exact.
static int lostplaces(i128 x) { return max(0, 53 - blen(x)); }
struct PreY { bool have = false, ok = false; int form = 0; vector<i128> S; vector<int> low, keep; vector<double> M, E; };      // keep[m]: places kept for the unknown m, at most 15
// error to expect in the forecast S of Y (units of 2^-64): the sums that are added up in J Y, times the constant terms of Y
static void expectY(const Tube &T, PreY &e) {
  int nu = T.nu, NY = nco(T.yd); e.E.assign(nu * nu * NY, 0); if (!e.ok) return;
  for (int i = 0; i < nu; i++) for (int l = 0; l < nu; l++) { double f = 0; for (int r = 0; r < 2; r++) f += fabs(ldexp((double)e.S[(2 * (i * nu + l) + r) * NY], -64)); if (f > 0) for (int j = 0; j < nu; j++) for (int k = 0; k < NY; k++) e.E[(i * nu + j) * NY + k] += f * e.M[(l * nu + j) * NY + k]; }
  for (double &x : e.E) x = ldexp(x, 11); }
// Only when a table is made: the lost places of X out of the numbers of Y.  For one monomial they are at most 2 nu unknowns, and the 2 nu^2 numbers of Y change with them linearly (dY = - Y0 dJ Y0):
// weighted least squares, then the unknowns are rounded one after the other.  Whatever comes out here, the differences that follow in the table make every number right.
static void lost(const Prog &P, const Tube &T, PreY &e) {
  int nu = T.nu, nn = nu * nu, L = 2 * nn, NX = nco(T.cd), NY = nco(T.yd); e.low.assign(2 * nu * NX, 0); e.keep.assign(nu, 0); if (!e.ok) return; double p[3], q[3]; doubles(T.pc, T.h, p, q); expectY(T, e);
  vector<double> x0(2 * nu), y1(L), y2(L), D((size_t)L * nu); for (int j = 0; j < 2 * nu; j++) x0[j] = ldexp((double)T.X[j * NX], -64);
  auto weight = [&](int c, int k) { double E = .25 * e.E[c / 2 * NY + k]; return 1 / sqrt(ldexp(1., 2 * max(0, blen(T.Y[c * NY + k]) - 53)) + E * E); };
  for (int m = 0; m < nu; m++) {      // D: change of Y with the unknown m; keep: what is felt above the error to expect
    double t = ldexp(1., -22), v = x0[2 * m], z = 0; auto run = [&](double w, vector<double> &y) { x0[2 * m] = w; return inverse_series(PROG, p, q, x0.data(), 0, 0, e.form, y.data(), nullptr); };
    if (run(v + t, y1) || run(v - t, y2)) return;
    x0[2 * m] = v; for (int c = 0; c < L; c++) { double d = D[(size_t)m * L + c] = (y1[c] - y2[c]) / (2 * t), w = weight(c, NY - 1) * d; z += w * w; }
    if (!(z < 1e30)) return;
    double r = sqrt(z / nu); int b = 0; while (b < 15 && ldexp(1., b) < r) b++;
    e.keep[m] = min(15, b + 1); }
  for (int g = 1; g <= T.yd && g <= T.cd; g++) { vector<i128> O; const int NG = nco(g); if (!forecastY(P, T.pc, T.h, T.X, T.cd, g, e.form, O, &e.low)) return;      // cut at degree g: the same digits up to there
    for (int k = nco(g - 1); k < NG; k++) {
      vector<int> U; for (int j = 0; j < 2 * nu; j++) if (min(lostplaces(T.X[j * NX + k]), e.keep[j / 2])) U.push_back(j);
      int n = U.size(); if (!n) continue;
      vector<double> A((size_t)n * L), G((size_t)n * n), z(n, 0), r(L);
      for (int c = 0; c < L; c++) { double w = weight(c, k); r[c] = (double)(T.Y[c * NY + k] - O[c * NG + k]) * w; for (int u = 0; u < n; u++) { const double *d = &D[(size_t)(U[u] / 2) * L + (c & ~1)]; A[(size_t)u * L + c] = w * (U[u] & 1 ? (c & 1 ? d[0] : -d[1]) : d[c & 1]); } }
      for (int u = 0; u < n; u++) { const double *a = &A[(size_t)u * L]; for (int c = 0; c < L; c++) z[u] += a[c] * r[c]; for (int v = 0; v <= u; v++) { const double *b = &A[(size_t)v * L]; double t = u == v; for (int c = 0; c < L; c++) t += a[c] * b[c]; G[u * n + v] = t; } }
      for (int u = 0; u < n; u++) for (int v = 0; v <= u; v++) { double t = G[u * n + v]; for (int w = 0; w < v; w++) t -= G[u * n + w] * G[v * n + w]; G[u * n + v] = u == v ? sqrt(t) : t / G[v * n + v]; }
      for (int u = 0; u < n; u++) { for (int v = 0; v < u; v++) z[u] -= G[u * n + v] * z[v]; z[u] /= G[u * n + u]; }
      for (int u = n - 1; u >= 0; u--) { int j = U[u], b = min(lostplaces(T.X[j * NX + k]), e.keep[j / 2]), top = 1 << (b - 1), d = (int)max(-(double)top, min((double)top, nearbyint(ldexp(z[u] / G[u * n + u], b)))); e.low[j * NX + k] = d * (1 << (16 - b)); for (int v = 0; v < u; v++) z[v] -= G[u * n + v] * ldexp((double)d, -b); } } }
  forecastY(P, T.pc, T.h, T.X, T.cd, T.yd, e.form, e.S, &e.low, &e.M); }
static void code_inverse(RC &c, Model &M, const Prog &P, Tube &T, bool core, PreY *pre = nullptr) {
  int nu = T.nu, NX = nco(T.cd), NY = nco(T.yd), nn = nu * nu; T.Y.resize(2 * nn * NY); PreY own; PreY &e = pre ? *pre : own;
  if (core) { forecastY(P, T.pc, T.h, T.X, T.cd, T.yd, 0, T.Y); return; }      // without the second table: new numbers for Y
  if (c.en && !e.have) {      // both forms of the matrix library are tried at the low degrees, the better one is named in one bit
    double best = 1e300; const int g = min(1, T.yd), n = nco(g);
    for (int f = 0; f < 2; f++) { vector<i128> O; if (!forecastY(P, T.pc, T.h, T.X, T.cd, g, f, O)) continue; double z = 0; for (int j = 0; j < 2 * nn; j++) for (int k = 0; k < n; k++) z += blen(T.Y[j * NY + k] - O[j * n + k]); if (z < best) { best = z; e.form = f; } }
    e.ok = forecastY(P, T.pc, T.h, T.X, T.cd, T.yd, e.form, e.S, nullptr, &e.M); lost(P, T, e); }
  int f = (int)c.raw(e.form, 1); if (!e.have) { e.form = f; e.low.resize(2 * nu * NX, 0); e.keep.resize(nu, 0); }
  for (int m = 0; m < nu; m++) e.keep[m] = (int)c.raw(e.keep[m], 4);
  for (int k = 1; k < min(NX, NY); k++) for (int j = 0; j < 2 * nu; j++) {
    i128 x = T.X[j * NX + k]; int b = min(lostplaces(x), e.keep[j / 2]); if (!b) continue;
    int &w = e.low[j * NX + k], d = w / (1 << (16 - b));
    if (abit(c, M.z[x == 0][b], d == 0)) d = 0; else { int g = (int)c.raw(d < 0, 1), a = 1 + (int)c.raw(abs(d) - 1, b - 1); d = g ? -a : a; }
    w = d * (1 << (16 - b)); }
  if (!e.have) { e.ok = forecastY(P, T.pc, T.h, T.X, T.cd, T.yd, f, e.S, &e.low, &e.M); e.have = true; }
  expectY(T, e); for (int k = 0; k < NY; k++) for (int j = 0; j < 2 * nn; j++) near(c, M, e.S[j * NY + k], e.E[j / 2 * NY + k], T.Y[j * NY + k]); }
// ---- sha256
struct Sha { u32 h[8]; }; static const u32 K2[64] = {0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
static string sha256(const string &s) { u32 h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19}; auto blk = [&](const u8 *p) { u32 w[64]; for (int i = 0; i < 16; i++) w[i] = p[4*i] << 24 | p[4*i+1] << 16 | p[4*i+2] << 8 | p[4*i+3]; auto R = [](u32 x, int n) { return x >> n | x << (32 - n); }; for (int i = 16; i < 64; i++) w[i] = (R(w[i-2],17) ^ R(w[i-2],19) ^ w[i-2] >> 10) + w[i-7] + (R(w[i-15],7) ^ R(w[i-15],18) ^ w[i-15] >> 3) + w[i-16]; u32 a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],q=h[7]; for (int i = 0; i < 64; i++) { u32 t = q + (R(e,6)^R(e,11)^R(e,25)) + ((e&f)^(~e&g)) + K2[i] + w[i], u = (R(a,2)^R(a,13)^R(a,22)) + ((a&b)^(a&c)^(b&c)); q=g; g=f; f=e; e=d+t; d=c; c=b; b=a; a=t+u; } h[0]+=a;h[1]+=b;h[2]+=c;h[3]+=d;h[4]+=e;h[5]+=f;h[6]+=g;h[7]+=q; };
  size_t n = s.size(), i = 0; for (; i + 64 <= n; i += 64) blk((const u8 *)s.data() + i); u8 b[128] = {0}; size_t r = n - i; memcpy(b, s.data() + i, r); b[r] = 0x80; size_t l = r < 56 ? 64 : 128; u64 bits = (u64)n * 8; for (int k = 0; k < 8; k++) b[l - 1 - k] = (u8)(bits >> (8 * k)); blk(b); if (l == 128) blk(b + 64); char x[65]; for (int k = 0; k < 8; k++) snprintf(x + 8 * k, 9, "%08x", h[k]); return string(x, 64); }
// ---- strict reading of numbers
struct Bad { string w; }; static void need(bool b, const char *w) { if (!b) throw Bad{w}; }
struct Rd { const char *p, *e; void lit(const char *s) { size_t n = strlen(s); need((size_t)(e - p) >= n && !memcmp(p, s, n), "form"); p += n; } bool at(char c) const { return p < e && *p == c; } };
static void dense(Rd &r, int N, i128 *o) {      // sum of (c_k + 2^95) 2^(96 k), k < N
  const char *a = r.p; while (r.p < r.e && *r.p >= '0' && *r.p <= '9') r.p++; size_t n = r.p - a; need(n > 0 && !(n > 1 && *a == '0'), "number"); vector<u64> L; L.reserve(N * 3 / 2 + 2); size_t f = n % 18; auto step = [&](u64 m, u64 c) { for (u64 &x : L) { u128 t = (u128)x * m + c; x = (u64)t; c = (u64)(t >> 64); } if (c) L.push_back(c); }; auto val = [&](const char *q, size_t k) { u64 v = 0; for (size_t i = 0; i < k; i++) v = v * 10 + (q[i] - '0'); return v; };
  if (f) step(1, val(a, f)); for (size_t i = f; i < n; i += 18) step(1000000000000000000ULL, val(a + i, 18)); need(L.size() * 2 <= (size_t)N * 3 + 1, "number too long"); L.resize(N * 3 / 2 + 3, 0); auto w32 = [&](int i) { return (u32)(L[i / 2] >> (32 * (i & 1))); }; for (int k = 0; k < N; k++) o[k] = (i128)((u128)w32(3 * k) | (u128)w32(3 * k + 1) << 32 | (u128)w32(3 * k + 2) << 64) - ((i128)1 << 95); need(w32(3 * N) == 0 && w32(3 * N + 1) == 0, "number too long"); }
static void bigint(Rd &r, vector<u64> &L) { const char *a = r.p; while (r.p < r.e && *r.p >= '0' && *r.p <= '9') r.p++; size_t n = r.p - a; need(n > 0 && !(n > 1 && *a == '0'), "number"); L.clear(); auto step = [&](u64 m, u64 c) { for (u64 &x : L) { u128 t = (u128)x * m + c; x = (u64)t; c = (u64)(t >> 64); } if (c) L.push_back(c); }; auto val = [&](const char *q, size_t k) { u64 v = 0; for (size_t i = 0; i < k; i++) v = v * 10 + (q[i] - '0'); return v; }; size_t f = n % 18; if (f) step(1, val(a, f)); for (size_t i = f; i < n; i += 18) step(1000000000000000000ULL, val(a + i, 18)); }
static const int WGT[8][2] = {{2, 3}, {3, 5}, {9, 13}, {19, 25}, {22, 36}, {41, 57}, {51, 71}, {78, 100}};
static int slot(int D, int k) { return MO[k].a[0] + WGT[D][0] * MO[k].a[1] + WGT[D][1] * MO[k].a[2]; }
static i128 sint(Rd &r) { bool br = r.at('('); if (br) r.p++; bool ng = r.at('-'); if (ng) r.p++; need(br == ng, "sign"); need(r.p < r.e && *r.p >= '0' && *r.p <= '9', "digit"); u128 v = 0; const char *a = r.p; while (r.p < r.e && *r.p >= '0' && *r.p <= '9') v = v * 10 + (*r.p++ - '0'); need(!(r.p - a > 1 && *a == '0') && r.p - a < 38, "integer"); if (br) r.lit(")"); return ng ? -(i128)v : (i128)v; }
static string str(i128 v) { if (v == 0) return "0"; bool n = v < 0; u128 a = n ? -(u128)v : (u128)v; string s; while (a) { s += (char)('0' + (int)(a % 10)); a /= 10; } if (n) s += '-'; reverse(s.begin(), s.end()); return s; }
#include "exact.hpp"
// one real series in the older form: <v, 0, sum of sizes>, v = sum of c_k 2^(W place(k))
static void packed(Rd &r, int D, int W, i128 *o) { r.lit("\u27e8"); bool br = r.at('('); if (br) r.p++; bool ng = r.at('-'); if (ng) r.p++; need(br == ng, "sign"); vector<u64> L; bigint(r, L); if (br) r.lit(")"); r.lit(", 0, "); i128 bd = sint(r); r.lit("\u27e9"); int q = W / 32, n = nco(D), top = WGT[D][1] * D + 1; vector<i64> w((size_t)(top + 1) * q + 4, 0); need(L.size() * 2 <= w.size(), "packed number too long"); for (size_t i = 0; i < L.size(); i++) { w[2 * i] = (i64)(u32)L[i]; w[2 * i + 1] = (i64)(L[i] >> 32); } if (ng) for (i64 &x : w) x = -x;
  i64 c = 0; for (i64 &x : w) { x += c; c = x >> 32; x &= 0xffffffffLL; } vector<char> used(top + 1, 0); for (int k = 0; k < n; k++) used[slot(D, k)] = 1; vector<i128> dg(top + 1, 0); i64 carry = 0; for (int p = 0; p <= top; p++) { u32 z[6]; i64 cc = carry; for (int i = 0; i < q; i++) { i64 x = w[(size_t)p * q + i] + cc; z[i] = (u32)x; cc = x >> 32; } bool neg = z[q - 1] >> 31; for (int i = 4; i < q; i++) need(z[i] == (neg ? 0xffffffffu : 0u), "digit of the packed number"); need((z[3] >> 31) == (u32)neg, "digit of the packed number"); dg[p] = (i128)((u128)z[0] | (u128)z[1] << 32 | (u128)z[2] << 64 | (u128)z[3] << 96); carry = cc + (neg ? 1 : 0); need(used[p] || dg[p] == 0, "digit at an unused place"); }
  i128 s = 0; for (int k = 0; k < n; k++) { o[k] = dg[slot(D, k)]; need(o[k] < ((i128)1 << 95) && o[k] > -((i128)1 << 95), "digit too large"); s += o[k] < 0 ? -o[k] : o[k]; } need(s == bd, "sum of sizes"); }
static void kits(const string &t, size_t from, size_t i, int &gR, int &gM, int &cd, int &yd, int &W) { string k = "theorem c" + to_string(i) + "_ok : checkE "; size_t a = t.find(k, from); need(a != string::npos, "check line"); a += k.size(); int g[4]; W = 160; for (int j = 0; j < 4; j++) { size_t b = t.find(' ', a); string w = t.substr(a, b - a); size_t p = w.rfind('K'); need(p != string::npos, "kit"); g[j] = atoi(w.c_str() + p + 1); if (w.find("W192") != string::npos) W = 192; a = b + 1; } gR = g[0]; gM = g[1]; cd = g[2]; yd = g[3]; }
// ---- heads: name -> program (texts of frames, meetings and curves one behind the other, each behind a line "\x02NAME")
static unordered_map<string, Prog> HEAD; struct Curve { vector<Dc> c[3]; }; static unordered_map<string, Curve> CURVE;
static vector<Dc> poly(const string &t, const char *name) { string k = string("def ") + name + " : List DC := ["; size_t a = t.find(k); need(a != string::npos, "polynomial"); Rd r{t.data() + a + k.size(), t.data() + t.size()}; vector<Dc> o; while (!r.at(']')) { if (r.at(',')) r.lit(", "); Dc d; r.lit("("); d.n = sint(r); r.lit(", "); d.m = sint(r); r.lit(", "); d.e = (int)sint(r); r.lit(")"); o.push_back(d); } return o; }
static void heads(const char *fn) { FILE *f = fopen(fn, "rb"); if (!f) { perror(fn); exit(2); } string s; vector<char> b(1 << 22); size_t n; while ((n = fread(b.data(), 1, b.size(), f)) > 0) s.append(b.data(), n); fclose(f); size_t p = 0; while (p < s.size()) { need(s[p] == 2, "heads"); size_t e = s.find('\n', p); string nm = s.substr(p + 1, e - p - 1); size_t q = s.find("\n\x02", e); string t = s.substr(e + 1, q == string::npos ? string::npos : q - e); p = q == string::npos ? s.size() : q + 1; size_t a = t.rfind(" : List Ins := ["); if (a == string::npos) continue; Prog P; Rd r{t.data() + a + 16, t.data() + t.size()};
    while (!r.at(']')) { if (r.at(',')) r.lit(", "); r.lit("."); const char *z = r.p; while (r.p < r.e && *r.p != ' ') r.p++; string o(z, r.p); r.lit(" "); Ins i{0, 0, 0, 0, 0, 0}; if (o == "var") { i.o = 'v'; i.a = (int)sint(r); } else if (o == "cst") { i.o = 'c'; i.n = sint(r); r.lit(" "); i.m = sint(r); } else if (o == "cstD") { i.o = 'd'; i.n = sint(r); r.lit(" "); i.m = sint(r); r.lit(" "); i.e = (int)sint(r); } else if (o == "kmul") { i.o = 'k'; i.a = (int)sint(r); r.lit(" "); i.n = sint(r); r.lit(" "); i.m = sint(r); } else if (o == "neg") { i.o = 'n'; i.a = (int)sint(r); } else { i.o = o == "add" ? 'a' : o == "sub" ? 's' : o == "mul" ? 'm' : o == "pow" ? 'p' : '?'; need(i.o != '?', "instruction"); i.a = (int)sint(r); r.lit(" "); i.b = (int)sint(r); } P.ins.push_back(i); }
    size_t c = t.find("def out", a); need(c != string::npos, "outputs"); c = t.find(":= [", c); Rd u{t.data() + c + 4, t.data() + t.size()}; while (!u.at(']')) { if (u.at(',')) u.lit(", "); P.out.push_back((int)sint(u)); } P.nu = P.out.size(); P.flat(); HEAD[nm] = P; if (nm.find(".Curve.") != string::npos) { Curve q; q.c[0] = poly(t, "rc"); q.c[1] = poly(t, "uc"); q.c[2] = poly(t, "vc"); CURVE[nm] = q; } } }
// ---- one text -> skeleton (long lines replaced by marks) and tubes
static bool starts(const string &s, const char *p) { return s.compare(0, strlen(p), p) == 0; }
static void packed(Rd &r, int D, int W, i128 *o); static void kits(const string &t, size_t from, size_t i, int &gR, int &gM, int &cd, int &yd, int &W);
static const Prog *split(const string &t, string &sk, vector<Tube> &T, bool tubes_wanted = true) { const Prog *P = nullptr; int lv = 0; size_t p = 0; map<string, string> rr; while (p < t.size()) { size_t e = t.find('\n', p); if (e == string::npos) e = t.size(); string l = t.substr(p, e - p); bool nl = e < t.size(); p = e + 1;
    if (starts(l, "import ")) { string m = l.substr(7); auto h = HEAD.find(m); int v = m.find(".Meet.") != string::npos || m.find(".Curve.") != string::npos ? 2 : 1; if (h != HEAD.end() && v > lv) { P = &h->second; lv = v; } else if (h == HEAD.end() && tubes_wanted && (m.find(".Frame.") != string::npos || m.find(".Meet.") != string::npos || m.find(".Curve.") != string::npos)) throw Bad{"no program for " + m}; }
    size_t c = l.find(" := "); static const char *ONE[] = {"def pc : ", "def h : ", "noncomputable def rR : ", "noncomputable def rI : ", "noncomputable def X : ", "noncomputable def Y : ", "def A : List Nat ", "def B0 : "}; int one = -1; if (c != string::npos) for (int q = 0; q < 8; q++) if (starts(l, ONE[q])) one = q;
    if (c != string::npos && l.find(" : List (Nat \u00d7 Nat) := [") != string::npos && (starts(l, "def N") || starts(l, "def E")) && l.size() > 10 && l[5] >= '0' && l[5] <= '9') l = l.substr(0, c + 4) + (l[4] == 'N' ? "\x09" : "\x0b");
    else if (c != string::npos && (one >= 0 || ((starts(l, "noncomputable def c") || starts(l, "def c")) && l.find("def c") + 5 < l.size() && isdigit((u8)l[l.find("def c") + 5])))) { size_t a = l.find("def c") + 5, b = one >= 0 ? string::npos : l.find('_', a); static const char *FN[] = {"pc", "h", "rR", "rI", "X", "Y", "A", "B"}; string f = one >= 0 ? FN[one] : b == string::npos ? "" : l.substr(b + 1, l.find(' ', b) - b - 1); size_t i = one >= 0 ? 0 : atoi(l.c_str() + a); string v = l.substr(c + 4), hd = l.substr(0, c + 4);
      if (f == "pc" || f == "h") { if (T.size() <= i) T.resize(i + 1); Rd r{v.data(), v.data() + v.size()}; r.lit("["); for (int k = 0; k < 3; k++) { if (k) r.lit(", "); (f == "pc" ? T[i].pc : T[i].h)[k] = sint(r); } r.lit("]"); need(r.p == r.e, "tail"); }
      else if (f == "rR") rr[to_string(i)] = v; else if (f == "rI" && rr[to_string(i)] == v) l = hd + "\x08";
      else if (f == "X" || f == "Y") { need(P && i < T.size(), "order"); int nu = P->nu, g = 0; T[i].nu = nu; if (starts(v, "[(\u27e8") || starts(v, "[[(\u27e8")) { int gR, gM, cd, yd, W; kits(t, p, i, gR, gM, cd, yd, W); g = f == "X" ? cd : yd; need(g >= 1 && g <= GM, "degree"); int N = nco(g), rows = f == "X" ? 1 : nu; vector<i128> &O = f == "X" ? T[i].X : T[i].Y; (f == "X" ? T[i].cd : T[i].yd) = g; O.resize(2 * nu * rows * N); i128 *o = O.data(); Rd r{v.data(), v.data() + v.size()}; r.lit("["); for (int a_ = 0; a_ < rows; a_++) { if (f == "Y") { if (a_) r.lit(", "); r.lit("["); } for (int j = 0; j < nu; j++) { if (j) r.lit(", "); r.lit("("); packed(r, g, W, o); o += N; r.lit(", "); packed(r, g, W, o); o += N; r.lit(")"); } if (f == "Y") r.lit("]"); } r.lit("]"); need(r.p == r.e, "tail"); sk += hd + (f == "X" ? "\x0c" : "\x0e"); if (nl) sk += '\n'; continue; }
        size_t k = v.find(' '); need(k != string::npos, "kit"); k = v.rfind('K', v.find(' ', k + 1)); need(k != string::npos, "kit"); g = atoi(v.c_str() + k + 1); need(g >= 1 && g <= GM, "degree"); size_t q = v.find(" ["); need(q != string::npos, "list"); int N = nco(g); Rd r{v.data() + q + 1, v.data() + v.size()}; vector<i128> &O = f == "X" ? T[i].X : T[i].Y; (f == "X" ? T[i].cd : T[i].yd) = g; int rows = f == "X" ? 1 : nu; O.resize(2 * nu * rows * N); i128 *o = O.data(); r.lit("["); for (int a_ = 0; a_ < rows; a_++) { if (f == "Y") { if (a_) r.lit(", "); r.lit("["); } for (int j = 0; j < nu; j++) { if (j) r.lit(", "); r.lit("("); dense(r, N, o); o += N; r.lit(", "); dense(r, N, o); o += N; r.lit(")"); } if (f == "Y") r.lit("]"); } r.lit("]"); need(r.p == r.e, "tail"); l = hd + v.substr(0, q + 1) + (f == "X" ? "\x01" : "\x02"); }
      else if (f == "A") l = hd + "\x03"; else if (f == "B") l = hd + "\x04"; else if (f == "T") l = hd + "\x05"; else if (f == "R") l = hd + "\x06"; else if (f == "w") l = hd + "\x07"; }
    sk += l; if (nl) sk += '\n'; } return P; }
static void put(string &o, const void *p, size_t n) { o.append((const char *)p, n); } static void p32(string &o, u32 v) { put(o, &v, 4); }
// all tubes of a file -> the two streams (and back again, compared); the number of series without a prediction comes back
static int streams(const Prog *P, vector<Tube> &T, bool check, vector<u8> &A, vector<u8> &B) { RC a, b; vector<PreX> px(T.size()); vector<PreY> py(T.size()); int raw = 0; { auto M1 = make_unique<Model>(), M2 = make_unique<Model>(); for (size_t i = 0; i < T.size(); i++) { Tube &x = T[i]; need(x.nu && x.cd && x.yd, "tube without series"); code_centre(a, *M1, *P, x, &px[i]); code_inverse(b, *M2, *P, x, false, &py[i]); raw += !px[i].ok + !py[i].ok; } } a.flush(); b.flush();
  if (check) { RC c(a.o.data(), a.o.data() + a.o.size()), d(b.o.data(), b.o.data() + b.o.size()); auto M1 = make_unique<Model>(), M2 = make_unique<Model>(); for (size_t i = 0; i < T.size(); i++) { Tube &x = T[i], y; y.nu = x.nu; y.cd = x.cd; y.yd = x.yd; memcpy(y.pc, x.pc, sizeof x.pc); memcpy(y.h, x.h, sizeof x.h); code_centre(c, *M1, *P, y, &px[i]); code_inverse(d, *M2, *P, y, false, &py[i]); need(y.X == x.X && y.Y == x.Y, "read back differs"); } }
  A = a.o; B = b.o; return raw; }
static string record(const string &name, const string &sum, const string &t, bool check, string &say) { string sk; vector<Tube> T; bool tw = name.find(".Box.") != string::npos || name.find(".Tub.") != string::npos; const Prog *P = split(t, sk, T, tw); if (!tw) { T.clear(); need(sk.find_first_of(string("\x01\x02\x03\x04\x05\x06\x07\x08")) == string::npos, "tube lines in a file that is no tube"); } vector<u8> a, b; int raw = streams(P, T, check, a, b);
  string o; p32(o, MAGIC); string bd; p32(bd, name.size()); bd += name; bd += sum; p32(bd, sk.size()); bd += sk; p32(bd, T.size()); for (Tube &x : T) { u8 q[3] = {(u8)x.nu, (u8)x.cd, (u8)x.yd}; put(bd, q, 3); } p32(bd, a.size()); put(bd, a.data(), a.size()); p32(bd, b.size()); put(bd, b.data(), b.size()); p32(o, bd.size()); o += bd; char z[200]; snprintf(z, sizeof z, "tubes %zu text %zu skeleton %zu core %zu second %zu without_prediction %d", T.size(), t.size(), sk.size(), a.size(), b.size(), raw); say = z; return o; }
// ---- a record read back: skeleton, tubes with all their numbers
struct Full { Tube t; vector<i128> rR, rI; int gR = 0, gM = 0, W = 160; bool old = false, mags = false; }; struct Rec { string name, sum, sk; vector<Full> T; const Prog *P = nullptr; string core, second; };
static bool nextrec(FILE *f, Rec &R) { u32 m[2]; if (fread(m, 4, 2, f) != 2) return false; need(m[0] == MAGIC, "record"); string b(m[1], 0); need(fread(&b[0], 1, m[1], f) == m[1], "short record"); const char *p = b.data(); auto g32 = [&]() { u32 v; memcpy(&v, p, 4); p += 4; return v; }; u32 n = g32(); R.name.assign(p, n); p += n; R.sum.assign(p, 64); p += 64; n = g32(); R.sk.assign(p, n); p += n; R.T.assign(g32(), Full()); for (Full &x : R.T) { x.t.nu = (u8)p[0]; x.t.cd = (u8)p[1]; x.t.yd = (u8)p[2]; p += 3; } n = g32(); R.core.assign(p, n); p += n; n = g32(); R.second.assign(p, n); return true; }
static int num_after(const string &l, const string &k) { size_t a = l.find(k); need(a != string::npos, "kit name"); a += k.size(); size_t d = l.rfind('K', l.find(' ', a)); need(d != string::npos && d >= a, "kit name"); return atoi(l.c_str() + d + 1); }
static void readnumbers(Rec &R) { int lv = 0; size_t q = 0; const string &sk = R.sk; auto list = [](const string &v) { Rd r{v.data(), v.data() + v.size()}; vector<i128> o; r.lit("["); while (!r.at(']')) { if (r.at(',')) r.lit(", "); o.push_back(sint(r)); } return o; }; while (q < sk.size()) { size_t e = sk.find('\n', q); if (e == string::npos) e = sk.size(); string l = sk.substr(q, e - q); q = e + 1;
    if (starts(l, "import ")) { auto h = HEAD.find(l.substr(7)); int v = l.find(".Meet.") != string::npos || l.find(".Curve.") != string::npos ? 2 : 1; if (h != HEAD.end() && v > lv) { R.P = &h->second; lv = v; } continue; }
    if (R.T.empty()) continue; bool one = R.T.size() == 1 && sk.find("\ndef pc : ") != string::npos; if (starts(l, "theorem ")) { size_t a = one ? 8 : 9; size_t i = one ? 0 : atoi(l.c_str() + a), u = one ? 8 : l.find('_') + 1; if (!one && l[8] != 'c') continue; if (i < R.T.size()) { if (!l.compare(u, 5, "hA : ")) R.T[i].gR = num_after(l, "(aN "); else if (!l.compare(u, 5, "hB : ")) R.T[i].gM = num_after(l, "(bN "); } continue; }
    size_t z = l.find(" := "); if (z == string::npos) continue; string v = l.substr(z + 4), fl; size_t i = 0; size_t d = l.find("def "); if (d == string::npos || (d != 0 && !starts(l, "noncomputable def "))) continue; d += 4; if (one) fl = l.substr(d, l.find(' ', d) - d); else { if (l[d] != 'c' || !isdigit((u8)l[d + 1])) continue; i = atoi(l.c_str() + d + 1); size_t u = l.find('_', d); if (u == string::npos) continue; fl = l.substr(u + 1, l.find(' ', u) - u - 1); } if (i >= R.T.size()) continue; Full &x = R.T[i];
    if (fl == "pc" || fl == "h") { auto o = list(v); need(o.size() == 3, "box"); for (int k = 0; k < 3; k++) (fl == "pc" ? x.t.pc : x.t.h)[k] = o[k]; } else if (fl == "rR") x.rR = list(v); else if (fl == "rI") x.rI = v == "\x08" ? x.rR : list(v); else if (fl == "A") x.mags = true; else if (fl == "X" && v == "\x0c") { int cd, yd; x.old = true; kits(sk, q, i, x.gR, x.gM, cd, yd, x.W); } else if (fl == "X") { size_t p = v.find("pos"); size_t u = v.find('_', p); x.W = atoi(v.c_str() + u + 1); } } }
static void series(Rec &R, int what) { const u8 *a = (const u8 *)R.core.data(), *c = (const u8 *)R.second.data(); RC ca(a, a + R.core.size()), cb(c, c + R.second.size()); auto m1 = make_unique<Model>(), m2 = make_unique<Model>(); for (Full &x : R.T) { need(R.P, "no program"); code_centre(ca, *m1, *R.P, x.t); if (what) code_inverse(cb, *m2, *R.P, x.t, what == 1); } }   // what: 0 = X, 1 = and Y by prediction, 2 = and Y as it was
static string ustr(u128 v) { if (!v) return "0"; string s; while (v) { s += (char)('0' + (int)(v % 10)); v /= 10; } reverse(s.begin(), s.end()); return s; }
static string decimal(vector<u64> L);
static string packedstr(const i128 *c, int D, int W) { int q = W / 32, n = nco(D), top = WGT[D][1] * D + 1; vector<i64> w((size_t)(top + 1) * q + 4, 0); u128 s = 0; for (int k = 0; k < n; k++) { u128 v = ab(c[k]); i64 g = c[k] < 0 ? -1 : 1; s += v; for (int i = 0; i < 4; i++) w[(size_t)slot(D, k) * q + i] += g * (i64)(u32)(v >> (32 * i)); } i64 cy = 0; for (i64 &x : w) { x += cy; cy = x >> 32; x &= 0xffffffffLL; } bool ng = cy < 0; if (ng) { cy = 1; for (i64 &x : w) { x = (~x & 0xffffffffLL) + cy; cy = x >> 32; x &= 0xffffffffLL; } } vector<u64> L((w.size() + 1) / 2, 0); for (size_t k = 0; k < w.size(); k++) L[k / 2] |= (u64)w[k] << (32 * (k & 1)); string v = decimal(L); return string("\u27e8") + (ng ? "(-" + v + ")" : v) + ", 0, " + ustr(s) + "\u27e9"; }
static string densestr(const i128 *c, int N) { vector<u32> w(3 * N + 1, 0); for (int k = 0; k < N; k++) { u128 v = (u128)(c[k] + ((i128)1 << 95)); w[3 * k] = (u32)v; w[3 * k + 1] = (u32)(v >> 32); w[3 * k + 2] = (u32)(v >> 64); } vector<u64> L((3 * N + 1) / 2 + 1, 0); for (size_t k = 0; k < w.size(); k++) L[k / 2] |= (u64)w[k] << (32 * (k & 1)); return decimal(L); }
static string decimal(vector<u64> L) { while (!L.empty() && !L.back()) L.pop_back(); string s; vector<string> part; while (!L.empty()) { u64 r = 0; for (int k = (int)L.size() - 1; k >= 0; k--) { u128 t = (u128)r << 64 | L[k]; L[k] = (u64)(t / 1000000000000000000ULL); r = (u64)(t % 1000000000000000000ULL); } while (!L.empty() && !L.back()) L.pop_back(); char b[24]; snprintf(b, sizeof b, L.empty() ? "%llu" : "%018llu", (unsigned long long)r); part.push_back(b); } if (part.empty()) return "0"; for (int k = (int)part.size() - 1; k >= 0; k--) s += part[k]; return s; }
static string li(const vector<u128> &v) { string o = "["; for (size_t k = 0; k < v.size(); k++) { if (k) o += ", "; o += ustr(v[k]); } return o + "]"; }
int main(int argc, char **argv) { tables(); bigtables(); if (argc < 3) { fprintf(stderr, "see the head of the source\n"); return 2; } string md = argv[1]; try { heads(argv[2]); } catch (Bad &b) { fprintf(stderr, "heads: %s\n", b.w.c_str()); return 2; }
  if (md == "encfile") { FILE *o = fopen(argv[3], "wb"); for (int i = 4; i < argc; i++) { FILE *f = fopen(argv[i], "rb"); if (!f) { perror(argv[i]); return 2; } string s; char b[65536]; size_t n; while ((n = fread(b, 1, sizeof b, f)) > 0) s.append(b, n); fclose(f); size_t a = s.find("\nnamespace "); string nm = a == string::npos ? argv[i] : s.substr(a + 11, s.find('\n', a + 1) - a - 11), say; try { string r = record(nm, sha256(s), s, true, say); fwrite(r.data(), 1, r.size(), o); printf("%s\t%s\n", nm.c_str(), say.c_str()); } catch (Bad &e) { printf("%s\tNOT DONE: %s\n", nm.c_str(), e.w.c_str()); } fflush(stdout); } fclose(o); return 0; }
  if (md == "enc") { unordered_map<string, string> W, BYSUM; { FILE *f = fopen(argv[3], "rb"); if (!f) { perror(argv[3]); return 2; } char *l = nullptr; size_t c = 0; ssize_t n; while ((n = getline(&l, &c, f)) > 0) { string s(l, n - (l[n - 1] == '\n')); size_t t = s.find('\t'); W[s.substr(0, t)] = s.substr(t + 1, 64); BYSUM[s.substr(t + 1, 64)] = s.substr(0, t); } fclose(f); } FILE *o = fopen(argv[4], "wb"); int NT = argc > 5 ? max(1, atoi(argv[5])) : 1; bool check = true; atomic<long> seen{0}, done{0}, other{0}, bad{0}; struct Job { string m, w, d; }; deque<Job> q; mutex mu, wr; condition_variable work, room; bool over = false;
    auto run = [&]() { while (true) { Job j; { unique_lock<mutex> k(mu); work.wait(k, [&] { return over || !q.empty(); }); if (q.empty()) return; j = move(q.front()); q.pop_front(); } room.notify_one(); string say; try { string r = record(j.m, j.w, j.d, check, say); lock_guard<mutex> k(wr); fwrite(r.data(), 1, r.size(), o); done++; printf("%s\tOK\t%s\n", j.m.c_str(), say.c_str()); fflush(stdout); } catch (Bad &e) { bad++; string bd, o_; p32(bd, j.m.size()); bd += j.m; bd += j.w; p32(bd, j.d.size()); bd += j.d; p32(bd, 0); p32(bd, 0); p32(bd, 0); p32(o_, MAGIC); p32(o_, bd.size()); o_ += bd; lock_guard<mutex> k(wr); fwrite(o_.data(), 1, o_.size(), o); printf("%s\tWHOLE\t%s\n", j.m.c_str(), e.w.c_str()); fflush(stdout); } } };
    vector<thread> th; for (int i = 0; i < NT; i++) th.emplace_back(run); string lng, px; char h[512]; auto rd = [&](void *p, size_t n) { size_t k = 0; while (k < n) { size_t r = fread((char *)p + k, 1, n - k, stdin); if (!r) return false; k += r; } return true; };
    while (rd(h, 512)) { if (!h[0]) continue; string nm; u64 sz = 0; if ((u8)h[124] & 0x80) for (int i = 125; i < 136; i++) sz = sz << 8 | (u8)h[i]; else sz = strtoull(string(h + 124, 12).c_str(), nullptr, 8); char ty = h[156]; string pre(h + 345, strnlen(h + 345, 155)); nm = string(h, strnlen(h, 100)); if (!memcmp(h + 257, "ustar\0", 6) && pre.size()) nm = pre + "/" + nm; if (!px.empty()) { nm = px; } if (!lng.empty()) nm = lng;
      string d; bool wt = false; string mod; if (ty == 'L' || ty == 'x' || ty == 'g') wt = true; else if (ty == '0' || ty == 0) { if (nm.size() > 5 && nm.compare(nm.size() - 5, 5, ".lean") == 0) { string q = nm.substr(0, nm.size() - 5); { string bs = q.substr(q.rfind('/') == string::npos ? 0 : q.rfind('/') + 1); if (bs.size() == 64) { auto z = BYSUM.find(bs); if (z != BYSUM.end() && W.count(z->second)) { mod = z->second; wt = true; } } } for (char &c : q) if (c == '/') c = '.'; size_t a = q.size(); while (!wt) { a = q.rfind(".FCP", a ? a - 1 : 0); string m = a == string::npos ? q : q.substr(a + 1); if (W.count(m)) { mod = m; wt = true; break; } if (a == string::npos || a == 0) break; } } }
      u64 pad = (512 - sz % 512) % 512; if (wt) { d.resize(sz); if (!rd(&d[0], sz)) break; } else { char b[65536]; u64 k = sz; while (k) { size_t n = min<u64>(k, sizeof b); if (!rd(b, n)) { k = 0; break; } k -= n; } } if (pad) { char b[512]; if (!rd(b, pad)) break; }
      if (ty == 'L') { lng = d.c_str(); continue; } if (ty == 'x') { size_t p = 0; while (p < d.size()) { size_t l = strtoul(d.c_str() + p, nullptr, 10); if (!l) break; size_t s = d.find(' ', p) + 1; string kv = d.substr(s, p + l - s - 1); if (kv.compare(0, 5, "path=") == 0) px = kv.substr(5); p += l; } continue; } if (ty == 'g') continue; lng.clear(); px.clear(); if (!wt) continue; seen++; const string w = W[mod]; if (sha256(d) != w) { other++; lock_guard<mutex> k(wr); printf("%s\tOTHER SUM\n", mod.c_str()); continue; }
      string w2 = w; W.erase(mod); { unique_lock<mutex> k(mu); room.wait(k, [&] { return q.size() < 4 * (size_t)NT; }); q.push_back({mod, w2, move(d)}); } work.notify_one(); }
    { lock_guard<mutex> k(mu); over = true; } work.notify_all(); for (auto &t : th) t.join();
    fclose(o); printf("#END\tseen %ld done %ld other sum %ld not done %ld, wanted and not met %zu\n", seen.load(), done.load(), other.load(), bad.load(), W.size()); return 0; }
  // lines HEADS RECORDS [core]: for every tube of the records one line of fields with TAB: module, number, X line, Y line, A line, B line, then constant terms and sizes of X (for the rectangles), then 1 when the inequality of the check holds for these numbers
  if (md == "lines") { FILE *f = fopen(argv[3], "rb"); if (!f) { perror(argv[3]); return 2; } Rec R; try { while (nextrec(f, R)) { readnumbers(R); series(R, argc > 4 ? 1 : 2); int i = 0; for (Full &x : R.T) { int nu = x.t.nu, NX_ = nco(x.t.cd), NY = nco(x.t.yd); vector<u128> A; vector<vector<u128>> B; bool core = argc > 4, holds = true; if (x.mags || core) { magnitudes(*R.P, x.t, x.gR, x.gM, x.W, x.rR, x.rI, A, B); for (int a = 0; a < 2 * nu; a++) { U256 l, r; r.mul((u128)(a < nu ? x.rR[a] : x.rI[a - nu]), (u128)1 << 64); l.mul(A[a], (u128)1 << 64); for (int b = 0; b < 2 * nu; b++) l.mul(B[a][b], (u128)(b < nu ? x.rR[b] : x.rI[b - nu])); if (!(l.hi < r.hi || (l.hi == r.hi && l.lo < r.lo))) holds = false; } } auto two = [&](const i128 *p, int D, int N) { return "(" + (x.old ? packedstr(p, D, x.W) + ", " + packedstr(p + N, D, x.W) : densestr(p, N) + ", " + densestr(p + N, N)) + ")"; }; string o = R.name + "\t" + to_string(i++) + "\t["; for (int j = 0; j < nu; j++) { if (j) o += ", "; o += two(&x.t.X[2 * j * NX_], x.t.cd, NX_); } o += "]\t["; for (int a = 0; a < nu; a++) { o += a ? ", [" : "["; for (int b = 0; b < nu; b++) { if (b) o += ", "; o += two(&x.t.Y[2 * (a * nu + b) * NY], x.t.yd, NY); } o += "]"; } o += "]\t" + li(A) + "\t["; for (size_t a = 0; a < B.size(); a++) { if (a) o += ", "; o += li(B[a]); } o += "]\t"; for (int j = 0; j < 2 * nu; j++) { u128 s = 0; for (int k = 0; k < NX_; k++) s += ab(x.t.X[j * NX_ + k]); o += (j ? " " : "") + str(x.t.X[j * NX_]) + " " + ustr(s); } o += holds ? "\t1\n" : "\t0\n"; fwrite(o.data(), 1, o.size(), stdout); } } } catch (Bad &b) { fprintf(stderr, "%s: %s\n", R.name.c_str(), b.w.c_str()); return 1; } return 0; }
  // rows HEADS RECORDS: records of the tubes first, then narrow rows; for every long line: label TAB N TAB E
  if (md == "rows") { FILE *f = fopen(argv[3], "rb"); if (!f) { perror(argv[3]); return 2; } unordered_map<string, Full> TU; Rec R; try { while (nextrec(f, R)) { if (!R.T.empty()) { readnumbers(R); series(R, 0); int i = 0; for (Full &x : R.T) TU[R.name + ".c" + to_string(i++)] = x; continue; } unordered_map<string, vector<i128>> W; size_t q = 0; const string &sk = R.sk; while (q < sk.size()) { size_t e = sk.find('\n', q); if (e == string::npos) e = sk.size(); string l = sk.substr(q, e - q); q = e + 1;
        if (starts(l, "def W")) { size_t a = l.find("\u27e8"), b = l.find("\u27e9"); if (a == string::npos || b == string::npos) continue; string v = l.substr(a + 3, b - a - 3); Rd r{v.data(), v.data() + v.size()}; vector<i128> o; while (r.p < r.e) { if (r.at(',')) r.lit(", "); o.push_back(sint(r)); } W[l.substr(5, l.find(' ', 5) - 5)] = o; continue; }
        if (!starts(l, "theorem L") || !isdigit((u8)l[9])) continue; string lab = l.substr(9, l.find(' ', 9) - 9); vector<string> w; { size_t a = l.find(": FCPU.L1 "); need(a != string::npos, "row line"); a += 10; while (w.size() < 7) { size_t b = l.find(' ', a); w.push_back(l.substr(a, b - a)); a = b + 1; } } string tu = w[3].substr(0, w[3].size() - 3), cu = w[6].substr(0, w[6].size() - 3) + "V1"; auto t = TU.find(tu); need(t != TU.end(), "tube of the row is lacking"); auto c = CURVE.find(cu); need(c != CURVE.end(), "curve of the row is lacking"); auto wi = W.find(w[5].substr(1)); need(wi != W.end() && wi->second.size() == 6, "window"); int K_[3]; for (int k = 0; k < 3; k++) { size_t z = w[k].rfind('K'); need(z != string::npos, "kit name"); K_[k] = atoi(w[k].c_str() + z + 1); } need(K_[0] == 10 && K_[1] == 7 && K_[2] >= 1 && K_[2] <= 7, "kits of the row"); int D2 = K_[2], wd = w[2].find("W192") != string::npos ? 192 : 160;
        vector<Ct> L = level1(t->second.t, t->second.rR, t->second.rI, wi->second, c->second.c, D2, wd); string o = R.name + "\t" + lab + "\t["; int n2 = NX[D2 + 1]; for (size_t k = 0; k < L.size(); k++) { if (k) o += ", "; o += "(" + densestr(L[k].r.d.data(), n2) + ", " + densestr(L[k].i.d.data(), n2) + ")"; } o += "]\t["; for (size_t k = 0; k < L.size(); k++) { if (k) o += ", "; o += "(" + ustr(L[k].r.e) + ", " + ustr(L[k].i.e) + ")"; } o += "]\n"; fwrite(o.data(), 1, o.size(), stdout); } } } catch (Bad &b) { fprintf(stderr, "%s: %s\n", R.name.c_str(), b.w.c_str()); return 1; } return 0; }
  return 2; }
