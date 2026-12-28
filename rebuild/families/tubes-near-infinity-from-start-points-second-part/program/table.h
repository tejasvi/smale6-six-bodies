// table.h: how a piece stands in the tables. A block of pieces is one stream of an adaptive binary range coder; every number is written as its length in bits (a tree of binary decisions
// whose chances are learned on the way, one set for each kind of number) and then its lower bits.
#pragma once
#include <string>
#include <vector>
#include "floats.h"
struct Out { std::string s; u64 low = 0; uint32_t range = 0xffffffffu; unsigned char cache = 0; u64 pending = 0; bool first = true;
  void shift() { if (low < 0xff000000ull || low > 0xffffffffull) { if (!first) s += (char)(cache + (unsigned char)(low >> 32)); first = false; for (; pending; pending--) s += (char)(0xff + (unsigned char)(low >> 32)); cache = (unsigned char)(low >> 24); } else pending++; low = (low & 0x00ffffffu) << 8; }
  void bit(uint16_t &p, int b) { uint32_t m = (range >> 11) * p; if (!b) { range = m; p += (2048 - p) >> 5; } else { low += m; range -= m; p -= p >> 5; } while (range < 1u << 24) { range <<= 8; shift(); } }
  void raw(int b) { range >>= 1; if (b) low += range; while (range < 1u << 24) { range <<= 8; shift(); } }
  void end() { for (int i = 0; i < 5; i++) shift(); } };
struct In { const unsigned char *p, *e; uint32_t range = 0xffffffffu, code = 0; In(const std::string &s) : p((const unsigned char *)s.data()), e(p + s.size()) { for (int i = 0; i < 4; i++) code = code << 8 | next(); }
  unsigned next() { return p < e ? *p++ : 0; }
  int bit(uint16_t &q) { uint32_t m = (range >> 11) * q; int b; if (code < m) { range = m; q += (2048 - q) >> 5; b = 0; } else { code -= m; range -= m; q -= q >> 5; b = 1; } while (range < 1u << 24) { range <<= 8; code = code << 8 | next(); } return b; }
  int raw() { range >>= 1; int b = code >= range; if (b) code -= range; while (range < 1u << 24) { range <<= 8; code = code << 8 | next(); } return b; } };
struct Len { uint16_t t[128]; Len() { for (auto &x : t) x = 1024; } };                                // the length of a number, 0 .. 127 bits
template <class S> struct Num { S &s; Num(S &x) : s(x) {} };
static inline int bitlen(u128 v) { return v >> 64 ? 128 - __builtin_clzll((u64)(v >> 64)) : (u64)v ? 64 - __builtin_clzll((u64)v) : 0; }
static void put(Out &o, Len &l, i128 v) { u128 a = v < 0 ? -(u128)v : (u128)v; int n = bitlen(a); for (int i = 6, k = 1; i >= 0; i--) { int b = n >> i & 1; o.bit(l.t[k], b); k = 2 * k + b; } for (int i = n - 2; i >= 0; i--) o.raw((int)(a >> i & 1)); if (n) o.raw(v < 0); }
static i128 get(In &o, Len &l) { int n = 0, k = 1; for (int i = 6; i >= 0; i--) { int b = o.bit(l.t[k]); k = 2 * k + b; n = 2 * n + b; } if (!n) return 0; u128 a = 1; for (int i = n - 2; i >= 0; i--) a = a << 1 | (u128)o.raw(); return o.raw() ? -(i128)a : (i128)a; }
static void put(Out &, Len &, i128 &v, int) = delete;
static inline int low0(i128 v) { if (!v) return 0; u128 a = v < 0 ? -(u128)v : (u128)v; return (u64)a ? __builtin_ctzll((u64)a) : 64 + __builtin_ctzll((u64)(a >> 64)); }
static inline int unit(i128 v) { int n = bitlen(v < 0 ? -(u128)v : (u128)v); return n > 53 ? n - 53 : 0; }     // the last place of the double number that v comes from
struct Piece { int eq = 0, form = 0, kind = 0, NC = 0, NP = 0, NV = 0, NJ = 0, R = 0, mode = 0, at = 0, code = 0, exact = 0; i128 s0 = 0, hs = 0, tr = 0, ti = 0, rt = 0, r = 0, rs = 0, q = 0, y[12] = {0}; };   // r, rs in units 2^-64, q in 2^-20, start y in 2^-R
struct Model { Len small[12], pos[8], start[2], K, C[21][6], Y[21][6], odd; uint16_t same = 1024, reg[2] = {1024, 1024}; };
static inline int near(int n) { return n == 0 ? 0 : n < 3 ? 1 : n < 5 ? 2 : n < 8 ? 3 : n < 11 ? 4 : 5; }
// the difference between a stated number t and the computed one v, in units of the last place of v
static void diff(Out &o, Model &M, Len (&L)[6], int &ctx, i128 t, i128 v) { i128 d = t - v; int e = unit(v), z = low0(d); bool reg = d == 0 || z >= e; o.bit(M.reg[0], !reg); if (!reg) { put(o, M.odd, z); e = z; } d >>= e; put(o, L[ctx], d); ctx = near(bitlen(d < 0 ? -(u128)d : (u128)d)); }
struct Diff { i128 d; int e; };                                                                    // e = -1: units of the last place of the computed number
static Diff undiff(In &o, Model &M, Len (&L)[6], int &ctx) { Diff f; f.e = o.bit(M.reg[0]) ? (int)get(o, M.odd) : -1; f.d = get(o, L[ctx]); ctx = near(bitlen(f.d < 0 ? -(u128)f.d : (u128)f.d)); return f; }
static inline i128 add(const Diff &f, i128 v) { return v + f.d * ((i128)1 << (f.e < 0 ? unit(v) : f.e)); }
template <class S, class F> static void head(S &o, Model &M, Piece &p, const Piece &q, F f) {                  // the numbers of a piece that are no differences, against the piece before it
  int *a[12] = {&p.eq, &p.form, &p.kind, &p.NC, &p.NP, &p.NV, &p.NJ, &p.R, &p.mode, &p.at, &p.code, &p.exact}; const int b[12] = {q.eq, q.form, q.kind, q.NC, q.NP, q.NV, q.NJ, q.R, q.mode, q.at, 0, q.exact}; for (int i = 0; i < 12; i++) { i128 v = *a[i] - b[i]; f(o, M.small[i], v); *a[i] = b[i] + (int)v; }
  i128 *c[8] = {&p.s0, &p.hs, &p.rt, &p.tr, &p.ti, &p.r, &p.rs, &p.q}; const i128 d[8] = {q.s0, q.hs, q.rt, q.tr, q.ti, q.r, 0, 0}; for (int i = 0; i < 8; i++) { i128 v = *c[i] - d[i], z = low0(v); if (i < 6) { f(o, M.odd, z); v >>= (int)z; f(o, M.pos[i], v); v *= (i128)1 << (int)z; } else f(o, M.pos[i], v); *c[i] = d[i] + v; }
  if (p.mode) { for (int i = 0; i < 12; i++) p.y[i] = 0; return; }
  bool s = p.eq == q.eq && p.R == q.R && !q.mode; for (int i = 0; i < 12; i++) { i128 v = p.y[i] - (s ? q.y[i] : 0); f(o, M.start[s], v); p.y[i] = v + (s ? q.y[i] : 0); } }
struct Rd { std::vector<u64> w; size_t p = 0; Rd(const std::string &h) { w.assign(h.size() / 16 + 2, 0); for (size_t i = 0; i < h.size(); i++) { char c = h[h.size() - 1 - i]; u64 d = c <= '9' ? c - '0' : (c | 32) - 'a' + 10; w[i / 16] |= d << (4 * (i % 16)); } }
  u128 bits(int n) { u128 v = 0; for (int k = 0; k < n;) { size_t i = p >> 6; int o = p & 63, t = 64 - o < n - k ? 64 - o : n - k; u64 x = i < w.size() ? w[i] >> o : 0; if (t < 64) x &= ((u64)1 << t) - 1; v |= (u128)x << k; k += t; p += t; } return v; }
  i128 field() { int L = (int)bits(7); u128 z = bits(L); return z & 1 ? -(i128)(z >> 1) - 1 : (i128)(z >> 1); }
  bool tm(TM &t) { clear(t); int n = (int)field(); if (n < 0 || n > D) return false; t.n = n; for (int a = 0; a < n; a++) { int m = (int)field(); if (m < 0 || m > D) return false; t.len[a] = m; for (int b = 0; b < m; b++) { t.c[a][b].r = field(); t.c[a][b].i = field(); } } return true; } };
struct Bits { std::vector<u64> w; size_t pos = 0; void put(u128 v, int n) { while (n > 0) { size_t i = pos >> 6; int o = pos & 63, k = 64 - o < n ? 64 - o : n; if (w.size() <= i) w.resize(i + 1, 0); w[i] |= ((u64)v & (k == 64 ? ~0ull : (1ull << k) - 1)) << o; v = k == 64 ? v >> 32 >> 32 : v >> k; n -= k; pos += k; } }
  void field(i128 v) { u128 z = v >= 0 ? (u128)v << 1 : ((u128)(-v) << 1) - 1; int L = bitlen(z); put(L, 7); put(z, L); }
  void field(const TM &t) { field((i128)t.n); for (int a = 0; a < t.n; a++) { field((i128)t.len[a]); for (int b = 0; b < t.len[a]; b++) { field(t.c[a][b].r); field(t.c[a][b].i); } } }
  std::string hex() const { static const char *H = "0123456789abcdef"; std::string s; for (size_t i = w.size() * 16; i-- > 0;) { int d = w[i / 16] >> (4 * (i % 16)) & 15; if (d || !s.empty()) s += H[d]; } return s; } };
static inline double real(i128 v) { return std::ldexp((double)v, -60); }
struct System { std::string name; const Eq *E; Rows R; };
// a start (data/starts.txt, decimal numbers): the solution at x = 0 for one s; from it a grid of solutions over the disc |x| <= 3/4 is computed
struct Start { std::string eq, name; double s; C x, u[6]; };
static std::vector<Start> starts(const char *file) { std::vector<Start> L; FILE *f = fopen(file, "r"); if (!f) { fprintf(stderr, "%s is not there\n", file); exit(2); } char a[64], b[64]; while (fscanf(f, "%63s %63s", a, b) == 2) { Start s; s.eq = a; s.name = b; double v[15]; for (auto &x : v) if (fscanf(f, "%lf", &x) != 1) exit(2); s.s = v[0]; s.x = {v[1], v[2]}; for (int i = 0; i < 6; i++) s.u[i] = {v[3 + 2 * i], v[4 + 2 * i]}; L.push_back(s); } fclose(f); return L; }
struct Six { C u[6]; bool ok; };
// the absolute value of a complex number as two editions of the C library give it; the last digit differs in one case of ten. new: a fused step under the root; old: the plain root corrected once
// (C. F. Borges, "An improved algorithm for hypot(a, b)", 2019)
static double length(C a, bool fused) { double x = std::fabs(a.r), y = std::fabs(a.i); if (x < y) std::swap(x, y); if (y <= std::ldexp(x, -54)) return x + y; if (fused) { double p = y + y, q = x - y; return p >= x ? std::sqrt(__builtin_fma(p, x, q * q)) : std::sqrt(__builtin_fma(x, x, y * y)); }
  double h = std::sqrt(x * x + y * y), d, p, q; if (h <= 2 * y) { d = h - y; p = x * (2 * d - x); q = (d - 2 * (x - y)) * d; } else { d = h - x; p = 2 * d * (x - 2 * y); q = (4 * d - y) * y + d * d; } return h - (p + q) / (2 * h); }
#include <map>
struct Grids { std::map<std::pair<int, int>, std::map<std::pair<int, int>, Six>> G; };                   // by start and form: the solutions at the points (i + j I) / 32 with |x| <= 3/4, i >= -1
static const i128 UNIT = (i128)1 << 55;                                                                    // 1/32
static std::map<std::pair<int, int>, Six> grid(const Way &P, const Start &S) { std::map<std::pair<int, int>, Six> M; std::map<std::pair<int, int>, bool> bad; std::vector<std::pair<int, int>> q{{0, 0}}; Six z; for (int i = 0; i < 6; i++) z.u[i] = S.u[i]; z.ok = true; M[{0, 0}] = z;
  static const int D4[4][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}}; for (size_t n = 0; n < q.size(); n++) { auto [i, j] = q[n]; Six y = M[q[n]]; for (auto &d : D4) { int a = i + d[0], b = j + d[1]; if (M.count({a, b}) || bad.count({a, b}) || a < -1 || a * a + b * b > 576) continue; C t0 = {i / 32.0, j / 32.0}, t1 = {a / 32.0, b / 32.0}; Six yy = y; bool ok = true;
      for (int k = 1; k <= 4 && ok; k++) { Six y2 = yy; ok = P.newton(y2.u, {S.s, 0}, true, {t0.r + (t1.r - t0.r) * k / 4, t0.i + (t1.i - t0.i) * k / 4}, 30, 1e-13); if (ok) { double e = 0, f = 0; for (int l = 0; l < 6; l++) { e = std::fmax(e, size(y2.u[l] - yy.u[l])); f = std::fmax(f, size(yy.u[l])); } if (e > 0.25 * (1 + f)) ok = false; yy = y2; } }
      if (ok) { M[{a, b}] = yy; q.push_back({a, b}); } else bad[{a, b}] = true; } } return M; }
// the solution at a cell: a point of the grid, or by Newton's method from the cell of twice the radius that it is a quarter of
static bool cell(const Way &P, const std::map<std::pair<int, int>, Six> &G, double s, i128 tr, i128 ti, i128 rt, C *u) { if (rt > UNIT || rt < 4) return false; auto mod = [](i128 a, i128 b) { i128 r = a % b; return r < 0 ? r + b : r; };
  if (rt == UNIT) { if (mod(tr, UNIT) || mod(ti, UNIT)) return false; auto k = G.find({(int)(tr / UNIT), (int)(ti / UNIT)}); if (k == G.end()) return false; for (int i = 0; i < 6; i++) u[i] = k->second.u[i]; return true; }
  i128 off = 2 * rt == UNIT ? 0 : rt; for (int a = -1; a <= 1; a += 2) for (int b = -1; b <= 1; b += 2) { i128 p = tr - a * (rt / 2), q = ti - b * (rt / 2); if (mod(p - off, 2 * rt) || mod(q - off, 2 * rt)) continue; return cell(P, G, s, p, q, 2 * rt, u) && P.newton(u, {s, 0}, true, {real(tr), real(ti)}); } return false; }
// the numbers of a piece from its start: centre C1, inverse Y1 not yet corrected; false = the path is lost.  mode 0: a rough start stands in the table; mode 2: the start is a cell of the grid
struct Work { Fit f; C u[6]; TM C1[6], Y1[36]; };
static bool centre(const System &q, const std::vector<Start> &S, Grids &G, const Piece &p, C *u) { SKY = p.form & 1; Way P(q.E, q.R); double s = real(p.s0); C t0 = {real(p.tr), real(p.ti)};
  if (p.mode == 0) { for (int i = 0; i < 6; i++) u[i] = {std::ldexp((double)p.y[2 * i], -p.R), std::ldexp((double)p.y[2 * i + 1], -p.R)}; return P.newton(u, {s, 0}, true, t0); }
  if (p.mode != 2 || p.at < 0 || p.at >= (int)S.size()) return false; const Start &a = S[p.at];
  auto k = std::make_pair(p.at, p.form & 1); if (!G.G.count(k)) G.G[k] = grid(P, a); if (!p.code) return cell(P, G.G[k], s, p.tr, p.ti, p.rt, u) && P.newton(u, {s, 0}, true, t0);
  int c = p.code - 1; return cell(P, G.G[k], s, p.tr + (c / 7 - 3) * p.rt, p.ti + (c % 7 - 3) * p.rt, p.rt, u) && P.newton(u, {s, 0}, true, t0) && P.newton(u, {s, 0}, true, t0); }      // code: the neighbouring cell from which this one was reached
static bool compute(const System &q, const std::vector<Start> &S, Grids &G, const Piece &p, Work &w) { if (!centre(q, S, G, p, w.u)) return false; if (!fit(Way(q.E, q.R), w.u, real(p.s0), {real(p.tr), real(p.ti)}, 2 * real(p.hs), 2 * real(p.rt), w.f)) return false;
  for (int i = 0; i < 6; i++) poly(w.C1[i], p.NC, &w.f.Y[0][0][i], 96, 6, 1); return true; }
static void inverse(const Piece &p, Work &w, const i128 *Kc) { for (int i = 0; i < 6; i++) { double k = 1.0 / std::ldexp((double)Kc[i], -60); for (int j = 0; j < 6; j++) poly(w.Y1[6 * i + j], p.NP, &w.f.J[0][0][6 * i + j], 16 * 36, 36, k); } }
static std::vector<System> systems(const char *file) { std::vector<System> S; FILE *f = fopen(file, "r"); if (!f) { fprintf(stderr, "%s is not there\n", file); exit(2); } char nm[64]; int n; while (fscanf(f, "%63s", nm) == 1) { System s; s.name = nm; s.E = nullptr; for (auto &e : EQ) if (s.name == e.name) s.E = &e; for (int l = 0; l < 6; l++) { if (fscanf(f, "%d", &n) != 1) exit(2); for (int k = 0; k < n; k++) { Term t; for (int i = 0; i < 8; i++) if (fscanf(f, "%d", t.e + i) != 1) exit(2); if (fscanf(f, "%ld", &t.k) != 1) exit(2); s.R.p[l].push_back(t); } } finish(s.R); S.push_back(s); } fclose(f); return S; }
