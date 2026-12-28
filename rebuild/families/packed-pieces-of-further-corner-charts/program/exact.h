// exact.h: Taylor models in two variables with whole numbers, unit 2^-60: a polynomial by rows (row a = coefficients of x^a y^b) and a bound for the rest.  Products keep total degree N, every
// coefficient is rounded down and the bound grows by what is dropped, exactly as the checking program in Lean does it (one layer beyond N is computed, the rest is bounded by its absolute values).
#pragma once
#include <cstdint>
#include <cstring>
#include <vector>
typedef __int128 i128; typedef unsigned __int128 u128; typedef uint64_t u64;
struct W { u64 w[4]; };                                                                     // 256 bits, two's complement
static inline void addw(W &a, const W &b) { unsigned __int128 c = 0; for (int i = 0; i < 4; i++) { c += (u128)a.w[i] + b.w[i]; a.w[i] = (u64)c; c >>= 64; } }
static inline W wide(i128 x) { W r; r.w[0] = (u64)x; r.w[1] = (u64)(x >> 64); r.w[2] = r.w[3] = x < 0 ? ~0ull : 0; return r; }
static inline W neg(W a) { u128 c = 1; for (int i = 0; i < 4; i++) { c += (u64)~a.w[i]; a.w[i] = (u64)c; c >>= 64; } return a; }
static inline W mulw(i128 a, i128 b) {
  if (a == (int64_t)a && b == (int64_t)b) return wide((i128)(int64_t)a * (int64_t)b);
  bool s = (a < 0) != (b < 0); u128 x = a < 0 ? -(u128)a : (u128)a, y = b < 0 ? -(u128)b : (u128)b; u64 x0 = (u64)x, x1 = (u64)(x >> 64), y0 = (u64)y, y1 = (u64)(y >> 64);
  u128 p00 = (u128)x0 * y0, p01 = (u128)x0 * y1, p10 = (u128)x1 * y0, p11 = (u128)x1 * y1, m = (p00 >> 64) + (u64)p01 + (u64)p10; W r;
  r.w[0] = (u64)p00; r.w[1] = (u64)m; u128 h = p11 + (p01 >> 64) + (p10 >> 64) + (m >> 64); r.w[2] = (u64)h; r.w[3] = (u64)(h >> 64); return s ? neg(r) : r; }
static inline i128 down60(const W &a) { u64 l = a.w[0] >> 60 | a.w[1] << 4, h = a.w[1] >> 60 | a.w[2] << 4; return (i128)((u128)h << 64 | l); }       // floor(a / 2^60)
static inline i128 up60(W a) { addw(a, wide(((i128)1 << 60) - 1)); return down60(a); }
static inline W absw(const W &a) { return a.w[3] >> 63 ? neg(a) : a; }
static inline i128 ab(i128 x) { return x < 0 ? -x : x; }
static const i128 ONE = (i128)1 << 60;
enum { D = 20 };
struct Z2 { i128 r, i; };
struct TM { int n; int len[D]; Z2 c[D][D]; i128 e; };
static inline void clear(TM &t) { t.n = 0; memset(t.len, 0, sizeof t.len); t.e = 0; }
static inline void constant(TM &t, i128 v) { clear(t); t.n = 1; t.len[0] = 1; t.c[0][0] = {v, 0}; }
static inline i128 major(const TM &t) { i128 s = 0; for (int a = 0; a < t.n; a++) for (int b = 0; b < t.len[a]; b++) s += ab(t.c[a][b].r) + ab(t.c[a][b].i); return s; }
static inline i128 bound(const TM &t) { return major(t) + t.e; }
static void add(TM &a, const TM &b, i128 k) {                                              // a += k b
  for (int r = 0; r < b.n; r++) { if (r >= a.n) { a.n = r + 1; a.len[r] = 0; } for (int s = 0; s < b.len[r]; s++) { if (s >= a.len[r]) { a.len[r] = s + 1; a.c[r][s] = {0, 0}; } a.c[r][s].r += k * b.c[r][s].r; a.c[r][s].i += k * b.c[r][s].i; } }
  a.e += ab(k) * b.e; }
static void mul(TM &o, int N, const TM &x, const TM &y) {
  const int K = N + 2; static thread_local W pr[D + 2][D + 2], pi[D + 2][D + 2]; int len[D + 2] = {0}, n = 0; i128 X[2 * D] = {0}, Y[2 * D] = {0}, sx = 0, sy = 0; int dx = 0, dy = 0;
  for (int a = 0; a < x.n; a++) for (int b = 0; b < x.len[a]; b++) { i128 v = ab(x.c[a][b].r) + ab(x.c[a][b].i); X[a + b] += v; sx += v; if (a + b >= dx) dx = a + b + 1; }
  for (int a = 0; a < y.n; a++) for (int b = 0; b < y.len[a]; b++) { i128 v = ab(y.c[a][b].r) + ab(y.c[a][b].i); Y[a + b] += v; sy += v; if (a + b >= dy) dy = a + b + 1; }
  for (int i = 0; i < x.n && i < K; i++) { if (i + 1 > n) n = i + 1; for (int j = 0; j < y.n && i + j < K; j++) { int q = K - i - j, lp = x.len[i], lq = y.len[j], u = 0; if (lp) { int m = lp < q ? lp : q, v = m - 1 + lq; if (v > q) v = q; u = m > v ? m : v; }
      if (i + j + 1 > n) n = i + j + 1;
      if (u > len[i + j]) len[i + j] = u; } }
  for (int r = 0; r < n; r++) for (int s = 0; s < len[r]; s++) pr[r][s] = pi[r][s] = W{{0, 0, 0, 0}};
  for (int i = 0; i < x.n && i < K; i++) for (int s = 0; s < x.len[i] && i + s < K; s++) { const Z2 a = x.c[i][s]; if (a.r == 0 && a.i == 0) continue;
    for (int j = 0; j < y.n && i + j + s < K; j++) for (int t = 0; t < y.len[j] && i + j + s + t < K; t++) { const Z2 b = y.c[j][t]; W &R = pr[i + j][s + t], &I = pi[i + j][s + t];
      if (a.r) { if (b.r) addw(R, mulw(a.r, b.r)); if (b.i) addw(I, mulw(a.r, b.i)); } if (a.i) { if (b.i) addw(R, neg(mulw(a.i, b.i))); if (b.r) addw(I, mulw(a.i, b.r)); } } }
  W rest = {{0, 0, 0, 0}}; for (int i = 0; i < dx; i++) { if (!X[i]) continue; i128 s = 0; for (int j = K - i > 0 ? K - i : 0; j < dy; j++) s += Y[j]; if (s) addw(rest, mulw(X[i], s)); }
  int cnt = 0; o.n = n < D ? n : D; for (int r = 0; r < n; r++) { int k = N + 1 - r; if (k < 0) k = 0; int m = len[r] < k ? len[r] : k; cnt += m; if (r < D) o.len[r] = m; for (int s = 0; s < m; s++) o.c[r][s] = {down60(pr[r][s]), down60(pi[r][s])}; for (int s = k; s < len[r]; s++) { addw(rest, absw(pr[r][s])); addw(rest, absw(pi[r][s])); } }
  addw(rest, mulw(sx, y.e)); addw(rest, mulw(sy, x.e)); addw(rest, mulw(x.e, y.e)); o.e = up60(rest) + 2 * cnt; }
static void cut(TM &t, int N) { for (int a = 0; a < t.n; a++) { int k = N + 1 - a; if (k < 0) k = 0; for (int b = k; b < t.len[a]; b++) t.e += ab(t.c[a][b].r) + ab(t.c[a][b].i); if (t.len[a] > k) t.len[a] = k; } }
static void scale(TM &t, i128 k) { int cnt = 0; for (int a = 0; a < t.n; a++) for (int b = 0; b < t.len[a]; b++, cnt++) t.c[a][b] = {down60(mulw(k, t.c[a][b].r)), down60(mulw(k, t.c[a][b].i))}; t.e = up60(mulw(ab(k), t.e)) + 2 * cnt; }
struct Term { int e[8]; long k; }; typedef std::vector<Term> Row;
struct Rows { Row p[6], d[6][6]; int top[8]; };
static void finish(Rows &R) { for (int i = 0; i < 8; i++) R.top[i] = 0; for (int l = 0; l < 6; l++) { for (auto &t : R.p[l]) for (int i = 0; i < 8; i++) if (t.e[i] > R.top[i]) R.top[i] = t.e[i];
    for (int j = 0; j < 6; j++) { R.d[l][j].clear(); for (auto t : R.p[l]) if (t.e[j]) { t.k *= t.e[j]; t.e[j]--; R.d[l][j].push_back(t); } } } }
static void value(TM &o, int N, const Row &p, const std::vector<std::vector<TM>> &tab) { clear(o); static thread_local TM m, q; for (auto &t : p) { constant(m, ONE); for (int i = 0; i < 8; i++) if (t.e[i]) { mul(q, N, m, tab[i][t.e[i]]); m = q; } add(o, m, t.k); } }
static void powers(std::vector<std::vector<TM>> &tab, int N, const std::vector<TM> &x, const int *top) { tab.resize(8); for (int i = 0; i < 8; i++) { tab[i].resize(top[i] + 1); constant(tab[i][0], ONE); for (int k = 1; k <= top[i]; k++) mul(tab[i][k], N, tab[i][k - 1], x[i]); } }
// the bounds of a piece: F[l] = bound of row l along the centre, B[i][j] = bound of the entries of 1 - Y F' K; C, Y polynomials
static void bounds(const Rows &R, int NV, int NJ, i128 s0, i128 hs, i128 tr, i128 ti, i128 rt, const TM *C, const TM *Y, const i128 *Kc, i128 *F, i128 (*B)[6]) {
  std::vector<TM> x(8); for (int i = 0; i < 6; i++) x[i] = C[i]; clear(x[6]); x[6].n = 2; x[6].len[0] = 2; x[6].len[1] = 1; x[6].c[0][0] = {s0, 0}; x[6].c[0][1] = {0, 0}; x[6].c[1][0] = {hs, 0};
  clear(x[7]); x[7].n = 2; x[7].len[0] = 2; x[7].len[1] = 1; x[7].c[0][0] = {tr, ti}; x[7].c[0][1] = {rt, 0}; x[7].c[1][0] = {0, 0};
  std::vector<std::vector<TM>> tab; powers(tab, NV, x, R.top); static thread_local TM v, q; for (int l = 0; l < 6; l++) { value(v, NV, R.p[l], tab); F[l] = bound(v); }
  for (int i = 0; i < 8; i++) cut(x[i], NJ);
  powers(tab, NJ, x, R.top); std::vector<TM> G(36); for (int l = 0; l < 6; l++) for (int j = 0; j < 6; j++) value(G[6 * l + j], NJ, R.d[l][j], tab);
  for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { clear(v); for (int l = 0; l < 6; l++) { mul(q, NJ, Y[6 * i + l], G[6 * l + j]); add(v, q, 1); } scale(v, Kc[j]); if (i == j) { constant(q, ONE); add(q, v, -1); B[i][j] = bound(q); } else B[i][j] = bound(v); } }
