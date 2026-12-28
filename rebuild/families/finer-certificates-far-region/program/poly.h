// poly.h : polynomials in three variables with whole-number coefficients over 2^64 and an error term, as the library computes with them (MixTM5): every operation acts coefficient by
// coefficient, a product is the exact convolution over the monomials that are kept, then floor(c / 2^64); the errors follow the same whole-number formulas.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using std::array; using std::max; using std::min; using std::string; using std::vector;
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
#define FAIL(s) throw std::runtime_error(string(s))
static const int NP = 3, MD = 12, NMX = 455; static const double S64 = 18446744073709551616.;
static int NM_[MD + 2], mon[NMX][3], dgm[NMX]; static uint16_t tab_[NMX][NMX]; static bool bad_;      // bad_: a number grew too large for the kernel's tests
static char* AR; static size_t AP = 0; static const size_t AC = (size_t)3 << 30;                        // memory for coefficients, given back by setting AP
template <class T> static T* al(size_t n) { AP = (AP + 15) & ~(size_t)15; T* p = (T*)(AR + AP); AP += n * sizeof(T); if (AP > AC) FAIL("no memory left"); return p; }
static void init() {
  if (AR) return; AR = (char*)malloc(AC); if (!AR) FAIL("no memory"); int k = 0;
  for (int d = 0; d <= MD; d++) { for (int i = 0; i <= d; i++) for (int j = 0; j <= i; j++) { mon[k][0] = d - i; mon[k][1] = i - j; mon[k][2] = j; dgm[k] = d; k++; } NM_[d] = k; } NM_[MD + 1] = k;
  static int ix[MD + 1][MD + 1][MD + 1]; for (int i = 0; i < k; i++) ix[mon[i][0]][mon[i][1]][mon[i][2]] = i;
  for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) tab_[i][j] = dgm[i] + dgm[j] <= MD ? ix[mon[i][0] + mon[j][0]][mon[i][1] + mon[j][1]][mon[i][2] + mon[j][2]] : 0;
}
static inline int nm(int d) { return NM_[d]; }                                                           // number of monomials up to degree d
struct PM { i128* c; int d; u128 e; double bd; u128* dg; };                                             // coefficients up to degree d, error e, a bound of their sum
struct CT { PM r, i; };
static inline u128 ab(i128 x) { return x < 0 ? -(u128)x : (u128)x; }
static void gd(double b) { if (!(b < 7.3e47)) bad_ = true; }
static PM zero() { PM p; p.c = al<i128>(1); p.c[0] = 0; p.d = 0; p.e = 0; p.bd = 0; p.dg = nullptr; return p; }
static CT czero() { CT z; z.r = zero(); z.i = zero(); return z; }
static u128* norms(PM& x) { if (!x.dg) { x.dg = al<u128>(MD + 1); for (int d = 0; d <= MD; d++) x.dg[d] = 0; for (int i = 0, n = nm(x.d); i < n; i++) x.dg[dgm[i]] += ab(x.c[i]); } return x.dg; }
static u128 n1(PM& x) { u128 *g = norms(x), s = 0; for (int d = 0; d <= x.d; d++) s += g[d]; return s; }
static PM pconst(i128 v) { PM p = zero(); p.c[0] = v; p.bd = std::fabs((double)v); gd(p.bd); return p; }
static PM plin(i128 c, i128 h, int ax) { PM p; p.d = 1; p.c = al<i128>(4); p.c[0] = c; for (int i = 1; i < 4; i++) p.c[i] = mon[i][ax] == 1 ? h : 0; p.e = 0; p.bd = std::fabs((double)c) + std::fabs((double)h); p.dg = nullptr; gd(p.bd); return p; }
static PM padd(const PM& x, const PM& y, int sg) {
  PM p; p.d = max(x.d, y.d); int n = nm(p.d), a = nm(x.d), b = nm(y.d); p.c = al<i128>(n); p.dg = nullptr;
  for (int i = 0; i < n; i++) p.c[i] = (i < a ? x.c[i] : 0) + (i < b ? (sg > 0 ? y.c[i] : -y.c[i]) : 0);
  p.e = x.e + y.e; p.bd = x.bd + y.bd; gd(p.bd); return p; }
static PM pneg(const PM& x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = -x.c[i]; return p; }
static PM pscale(i64 k, const PM& x) { PM p = x; int n = nm(x.d); p.c = al<i128>(n); for (int i = 0; i < n; i++) p.c[i] = x.c[i] * k; p.e = x.e * (u128)llabs(k); p.bd = x.bd * std::fabs((double)k); p.dg = nullptr; gd(p.bd); return p; }
static CT cadd(const CT& x, const CT& y) { return {padd(x.r, y.r, 1), padd(x.i, y.i, 1)}; }
static CT csub(const CT& x, const CT& y) { return {padd(x.r, y.r, -1), padd(x.i, y.i, -1)}; }
static CT cneg(const CT& x) { return {pneg(x.r), pneg(x.i)}; }
static CT ckmul(const CT& x, i64 kr, i64 ki) {
  if (ki == 0) return {pscale(kr, x.r), pscale(kr, x.i)};
  if (kr == 0) return {pneg(pscale(ki, x.i)), pscale(ki, x.r)};
  return {padd(pscale(kr, x.r), pscale(ki, x.i), -1), padd(pscale(kr, x.i), pscale(ki, x.r), 1)}; }
static CT ccst(i64 kr, i64 ki) { return {pconst((i128)kr << 64), pconst((i128)ki << 64)}; }
// floor(sum a_u b_v / 2^64) at every kept monomial up to degree D
static u128 lo_[NMX]; static i128 mi_[NMX], hi_[NMX];
static void conv(int D, const i128* a, int da, const i128* b, int db, i128* o, int dr) {
  int n = nm(dr); for (int i = 0; i < n; i++) lo_[i] = 0, mi_[i] = hi_[i] = 0;
  static u64 b0[NMX]; static i64 b1[NMX]; int nb = nm(db); for (int i = 0; i < nb; i++) { b0[i] = (u64)b[i]; b1[i] = (i64)(b[i] >> 64); }
  for (int u = 0, na = nm(da); u < na; u++) { if (a[u] == 0) continue; int du = dgm[u]; if (du > D) break; u64 a0 = (u64)a[u]; i64 a1 = (i64)(a[u] >> 64); int vm = nm(min(db, D - du)); const uint16_t* tb = tab_[u];
    for (int v = 0; v < vm; v++) { int t = tb[v]; u128 p = (u128)a0 * b0[v]; u128 l = lo_[t] + p; hi_[t] += (i128)a1 * b1[v] + (l < p); lo_[t] = l; mi_[t] += (i128)a1 * (i128)b0[v] + (i128)a0 * (i128)b1[v]; } }
  for (int i = 0; i < n; i++) o[i] = (hi_[i] << 64) + mi_[i] + (i128)(lo_[i] >> 64); }
struct Acc { u128 lo = 0, mi = 0, hi = 0; void add(u128 a, u128 b) { if (!a || !b) return; u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64); u128 p = (u128)a0 * b0; lo += p; hi += (lo < p); u128 q = (u128)a1 * b0, r = (u128)a0 * b1; mi += q; mi += r; hi += (u128)a1 * b1; }
  u128 fl() { return (hi << 64) + mi + (lo >> 64); } u128 ceil() { return fl() + ((u64)lo ? 1 : 0); } };
static PM mk(i128* c, int d, u128 e) { PM p; p.c = c; while (d > 0) { bool z = true; for (int i = nm(d - 1); i < nm(d) && z; i++) z = c[i] == 0; if (!z) break; d--; } p.d = d; p.e = e; p.dg = nullptr; u128 s = n1(p); p.bd = (double)s; return p; }
static void hiB(Acc& A, int D, PM& x, PM& y) { u128 *gx = norms(x), *gy = norms(y); for (int i = max(0, D - y.d); i < D; i++) { u128 tail = 0; for (int d = D - i; d <= y.d; d++) tail += gy[d]; if (i + 1 <= x.d) A.add(gx[i + 1], tail); } }
static CT cmul(int D, CT& x, CT& y, bool ser) {                                                          // ser: without the error term
  PM &a = x.r, &b = x.i, &c = y.r, &d = y.i; gd(2 * ((a.bd + b.bd) * (c.bd + d.bd)));
  static i128 s1[NMX], s2[NMX], s3[NMX], k1[NMX], k2[NMX], k3[NMX]; int dx = max(a.d, b.d), dy = max(c.d, d.d), dr = min(D, dx + dy), n = nm(dr);
  for (int i = 0, m = nm(dx), p = nm(a.d), q = nm(b.d); i < m; i++) s1[i] = (i < p ? a.c[i] : 0) + (i < q ? b.c[i] : 0);
  for (int i = 0, m = nm(dy), p = nm(c.d), q = nm(d.d); i < m; i++) { i128 u = i < p ? c.c[i] : 0, v = i < q ? d.c[i] : 0; s2[i] = u + v; s3[i] = v - u; }
  conv(D, c.c, c.d, s1, dx, k1, dr); conv(D, b.c, b.d, s2, dy, k2, dr); conv(D, a.c, a.d, s3, dy, k3, dr);
  i128 *re = al<i128>(n), *im = al<i128>(n); for (int i = 0; i < n; i++) { re[i] = k1[i] - k2[i]; im[i] = k1[i] + k3[i]; }
  u128 er = 0, ei = 0;
  if (!ser) { u128 na = n1(a), nb = n1(b), nc = n1(c), nd = n1(d); Acc R, I; R.add(na, c.e); R.add(nc, a.e); R.add(nb, d.e); R.add(nd, b.e); R.add(a.e, c.e); R.add(b.e, d.e); hiB(R, D, a, c); hiB(R, D, b, d);
    I.add(na, d.e); I.add(nd, a.e); I.add(nb, c.e); I.add(nc, b.e); I.add(a.e, d.e); I.add(b.e, c.e); hiB(I, D, a, d); hiB(I, D, b, c); er = R.ceil() + 2 * nm(D); ei = I.ceil() + 2 * nm(D);
    if ((double)er > 1e36 || (double)ei > 1e36) bad_ = true; }
  return {mk(re, dr, er), mk(im, dr, ei)}; }
static PM pcast(int Dd, PM& x) { PM p = x; if (x.d <= Dd) return p; u128 *g = norms(x), s = 0; for (int d = Dd + 1; d <= x.d; d++) s += g[d]; p.d = Dd; p.e = x.e + s; p.dg = nullptr; return p; }
static CT ccast(int Dd, CT& x) { return {pcast(Dd, x.r), pcast(Dd, x.i)}; }                              // the part above degree Dd goes into the error
static CT cwide(CT x, u128 er, u128 ei) { x.r.e += er; x.i.e += ei; return x; }
static u128 mag1(PM& x) { return n1(x) + x.e; }
static vector<CT> parEnv(const i128* pc, const i128* h) { vector<CT> e; for (int t = 0; t < 3; t++) { CT c; c.r = plin(pc[t], h[t], t); c.i = zero(); e.push_back(c); } return e; }
static CT rnd(CT& x, int D, int s) { CT o; const PM* q[2] = {&x.r, &x.i}; PM* w[2] = {&o.r, &o.i}; for (int k = 0; k < 2; k++) { int d = min(D, q[k]->d), n = nm(d); i128* c = al<i128>(n); for (int i = 0; i < n; i++) c[i] = s ? ((q[k]->c[i] + ((i128)1 << (s - 1))) >> s) << s : q[k]->c[i]; *w[k] = mk(c, d, 0); } return o; }
// ---- a system of equations as a list of instructions: v variable, c constant, a sum, s difference, m product, n minus, k multiple; then the numbers of the lines that are the rows ----
struct Ins { char t; int a, b, c; };
struct Prog { vector<Ins> p; vector<int> o; };
static std::map<string, Prog> equations(const string& f) {
  std::ifstream h(f); if (!h) FAIL("no file " + f); std::map<string, Prog> M; string l; while (getline(h, l)) { if (l.empty() || l[0] == '#') continue; size_t a = l.find('\t'), b = l.find('\t', a + 1); if (a == string::npos || b == string::npos) FAIL("form of " + f); Prog& e = M[l.substr(0, a)]; std::istringstream s(l.substr(a + 1, b - a - 1)); string w;
    while (s >> w) { Ins x; x.t = w[0]; x.a = x.b = x.c = 0; if (sscanf(w.c_str() + 1, "%d,%d,%d", &x.a, &x.b, &x.c) < 1) FAIL("form of " + f); e.p.push_back(x); } std::istringstream t(l.substr(b + 1)); int o; while (t >> o) e.o.push_back(o); } return M; }
static void values(const Prog& P, int D, vector<CT>& env, bool ser, vector<CT>& V) { V.clear(); V.reserve(P.p.size()); for (auto& x : P.p) switch (x.t) { case 'v': V.push_back(env[x.a]); break; case 'c': V.push_back(ccst(x.a, x.b)); break; case 'a': V.push_back(cadd(V[x.a], V[x.b])); break; case 's': V.push_back(csub(V[x.a], V[x.b])); break;
      case 'm': V.push_back(cmul(D, V[x.a], V[x.b], ser)); break; case 'n': V.push_back(cneg(V[x.a])); break; case 'k': V.push_back(ckmul(V[x.a], x.b, x.c)); break; default: FAIL("instruction"); } }
// ---- complex numbers in double, written out so that every processor and every compiler gives the same digits (no fused steps) ----
struct cd { double r, i; };
static inline cd operator+(cd a, cd b) { return {a.r + b.r, a.i + b.i}; }
static inline cd operator-(cd a, cd b) { return {a.r - b.r, a.i - b.i}; }
static inline cd operator-(cd a) { return {-a.r, -a.i}; }
static inline cd operator*(cd a, cd b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline double mag(cd a) { return std::sqrt(a.r * a.r + a.i * a.i); }
static inline cd inverse(cd b) { if (std::fabs(b.r) < std::fabs(b.i)) { double q = b.r / b.i, d = b.r * q + b.i; return {q / d, -1. / d}; } double q = b.i / b.r, d = b.i * q + b.r; return {1. / d, -q / d}; }
