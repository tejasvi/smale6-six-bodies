// newton.cpp: zeros and first derivatives of six equations given as a graph, with 113-bit numbers or with every step rounded to 53 bits.
// Reads from stdin, answers on stdout:
//   G name nn         then nn lines  C re im (whole numbers at 2^-80) | V i | A a b | S a b | M a b | N a | J a   and a line with the six root nodes
//   Z name digits  p p p  x x x x x x x x x x x x      zero near the start x (re im of the six unknowns, hexadecimal floats) at the parameters p
//        parameters: whole numbers at 2^-80 (digits 40), floats (digits 15)
//        answer: size of the last correction, 12 pairs "mantissa exponent", 72 doubles (derivatives by the unknowns, row by row, re im), 36 doubles (by the parameters); or "?"
//   D name digits m  then m groups  p p p  12 floats    derivatives by the unknowns at m points given in floats; answer: m times 72 doubles
// digits 40: rounded once, at the end;  digits 15: each sum and each product is rounded to 53 bits, as mpmath does with 15 digits.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <quadmath.h>
#include <string>
#include <vector>
typedef long double LD; typedef __float128 Q;
struct C { Q r, i; };
struct L { LD r, i; };
static inline LD ab2(L a) { return a.r * a.r + a.i * a.i; }
struct Graph { int n; std::vector<char> op, dep; std::vector<int> a, b; std::vector<C> c; int F[6]; };
struct Dual { C v; C g[9]; };
static std::vector<Dual> W;
template <bool R> static inline Q rd(Q x) { return R ? (Q)(double)x : x; }
template <bool R> static inline C mul(C a, C b) { return {rd<R>(a.r * b.r - a.i * b.i), rd<R>(a.r * b.i + a.i * b.r)}; }
template <bool R> static inline C add(C a, C b) { return {rd<R>(a.r + b.r), rd<R>(a.i + b.i)}; }
template <bool R> static inline C sub(C a, C b) { return {rd<R>(a.r - b.r), rd<R>(a.i - b.i)}; }
template <bool R> static void run(const Graph &g, const C env[9], bool grad) {
  if ((int)W.size() < g.n) W.resize(g.n);
  for (int i = 0; i < g.n; i++) { Dual &w = W[i]; int a = g.a[i], b = g.b[i]; bool d = grad && g.dep[i];
    switch (g.op[i]) {
      case 'C': w.v = {rd<R>(g.c[i].r), rd<R>(g.c[i].i)}; break;
      case 'V': w.v = env[a]; if (grad) { for (int k = 0; k < 9; k++) w.g[k] = {(Q)(k == a), 0}; } break;
      case 'A': w.v = add<R>(W[a].v, W[b].v); if (d) for (int k = 0; k < 9; k++) w.g[k] = add<R>(g.dep[a] ? W[a].g[k] : C{0, 0}, g.dep[b] ? W[b].g[k] : C{0, 0}); break;
      case 'S': w.v = sub<R>(W[a].v, W[b].v); if (d) for (int k = 0; k < 9; k++) w.g[k] = sub<R>(g.dep[a] ? W[a].g[k] : C{0, 0}, g.dep[b] ? W[b].g[k] : C{0, 0}); break;
      case 'M': w.v = mul<R>(W[a].v, W[b].v); if (d) for (int k = 0; k < 9; k++) { if (!g.dep[a]) w.g[k] = mul<R>(W[b].g[k], W[a].v); else if (!g.dep[b]) w.g[k] = mul<R>(W[a].g[k], W[b].v); else w.g[k] = add<R>(mul<R>(W[a].g[k], W[b].v), mul<R>(W[b].g[k], W[a].v)); } break;
      case 'N': w.v = {-W[a].v.r, -W[a].v.i}; if (d) for (int k = 0; k < 9; k++) w.g[k] = {-W[a].g[k].r, -W[a].g[k].i}; break;
      case 'J': w.v = {W[a].v.r, -W[a].v.i}; break;
    } }
}
static bool solve(L A[6][6], L B[6]) {
  auto m = [](L a, L b) { return L{a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }; auto inv = [](L a) { LD d = ab2(a); return L{a.r / d, -a.i / d}; };
  for (int k = 0; k < 6; k++) { int p = k; LD b = 0; for (int i = k; i < 6; i++) { LD q = ab2(A[i][k]); if (q > b) { b = q; p = i; } } if (!(b > 0) || !std::isfinite((double)b)) return false; if (p != k) { for (int j = 0; j < 6; j++) std::swap(A[p][j], A[k][j]); std::swap(B[p], B[k]); }
    L d = inv(A[k][k]); for (int i = k + 1; i < 6; i++) { L f = m(A[i][k], d); for (int j = k + 1; j < 6; j++) { L z = m(f, A[k][j]); A[i][j].r -= z.r; A[i][j].i -= z.i; } L z = m(f, B[k]); B[i].r -= z.r; B[i].i -= z.i; } }
  for (int k = 5; k >= 0; k--) { L s = B[k]; for (int i = k + 1; i < 6; i++) { L z = m(A[k][i], B[i]); s.r -= z.r; s.i -= z.i; } B[k] = m(s, inv(A[k][k])); } return true;
}
static void put(std::string &s, C z) { char b[64]; snprintf(b, 64, "%a %a ", (double)z.r, (double)z.i); s += b; }
// derivatives of the rows; entries that are zero up to the roundings are written as zero (113-bit numbers alone)
static void rows(const Graph &g, std::string &s, int from, int m, bool clean) {
  for (int i = 0; i < 6; i++) { C z[6]; Q x = 0; for (int j = 0; j < m; j++) { z[j] = g.dep[g.F[i]] ? W[g.F[i]].g[from + j] : C{0, 0}; x = fmaxq(x, fmaxq(fabsq(z[j].r), fabsq(z[j].i))); } x *= (Q)1e-31L;
    for (int j = 0; j < m; j++) { if (clean && fabsq(z[j].r) < x) z[j].r = 0; if (clean && fabsq(z[j].i) < x) z[j].i = 0; put(s, z[j]); } }
}
static char *next() { static char *line = nullptr; static size_t cap = 0; static char *sv = nullptr; while (true) { if (sv) { char *w = strsep(&sv, " \n"); while (w && !*w) w = strsep(&sv, " \n"); if (w) return w; } if (getline(&line, &cap, stdin) < 0) return nullptr; sv = line; } }
static Q num() { char *w = next(); if (!w) exit(3); return strtoflt128(w, nullptr); }
int main() {
  std::map<std::string, Graph> M;
  for (char *w = next(); w; w = next()) {
    char cmd = *w; std::string nm = next();
    if (cmd == 'G') { Graph g; g.n = atoi(next()); g.op.resize(g.n); g.dep.assign(g.n, 0); g.a.assign(g.n, 0); g.b.assign(g.n, 0); g.c.assign(g.n, C{0, 0});
      for (int i = 0; i < g.n; i++) { char o = g.op[i] = *next(); if (o == 'C') { g.c[i].r = scalbnq(num(), -80); g.c[i].i = scalbnq(num(), -80); } else { g.a[i] = atoi(next()); if (o == 'A' || o == 'S' || o == 'M') g.b[i] = atoi(next()); g.dep[i] = o == 'V' ? 1 : o == 'J' ? 0 : o == 'N' ? g.dep[g.a[i]] : g.dep[g.a[i]] || g.dep[g.b[i]]; } }
      for (int i = 0; i < 6; i++) g.F[i] = atoi(next()); M[nm] = g; continue; }
    int dig = atoi(next()); const Graph &g = M.at(nm); C e[9]; std::string s;
    if (cmd == 'D') { int m = atoi(next()); for (int q = 0; q < m; q++) { for (int k = 0; k < 3; k++) e[k] = {num(), 0}; for (int k = 0; k < 6; k++) { e[3 + k].r = num(); e[3 + k].i = num(); } if (dig == 15) run<true>(g, e, true); else run<false>(g, e, true); rows(g, s, 3, 6, dig != 15); } puts(s.c_str()); fflush(stdout); continue; }
    for (int k = 0; k < 3; k++) e[k] = {dig == 15 ? num() : scalbnq(num(), -80), 0}; for (int k = 0; k < 6; k++) { e[3 + k].r = num(); e[3 + k].i = num(); }
    bool ok = false; LD last = 1e300L;
    for (int it = 0; it < 80; it++) { run<false>(g, e, true); L A[6][6], B[6]; for (int i = 0; i < 6; i++) { const Dual &f = W[g.F[i]]; B[i] = {(LD)f.v.r, (LD)f.v.i}; for (int j = 0; j < 6; j++) A[i][j] = g.dep[g.F[i]] ? L{(LD)f.g[3 + j].r, (LD)f.g[3 + j].i} : L{0, 0}; } if (!solve(A, B)) break; LD m = 0, x = 1;
      for (int i = 0; i < 6; i++) { m = std::max(m, sqrtl(ab2(B[i]))); e[3 + i].r -= (Q)B[i].r; e[3 + i].i -= (Q)B[i].i; x = std::max(x, (LD)sqrtq(e[3 + i].r * e[3 + i].r + e[3 + i].i * e[3 + i].i)); } if (!std::isfinite((double)m)) break; if (m < 1e-29L * x || (m < 1e-18L * x && m > last / 8)) { ok = true; last = m; break; } last = m; }
    if (!ok) { puts("?"); fflush(stdout); continue; }
    char b[64]; snprintf(b, 64, "%.3Le ", last); s = b;
    for (int i = 0; i < 12; i++) { int x; Q m = frexpq(i & 1 ? e[3 + i / 2].i : e[3 + i / 2].r, &x); __int128 k = (__int128)scalbnq(m, 113); bool n = k < 0; unsigned __int128 u = n ? -(unsigned __int128)k : (unsigned __int128)k; snprintf(b, 64, "%s%llx%016llx %d ", n ? "-" : "", (unsigned long long)(u >> 64), (unsigned long long)u, x - 113); s += b; }
    if (dig == 15) run<true>(g, e, true); else run<false>(g, e, true); rows(g, s, 3, 6, dig != 15); rows(g, s, 0, 3, dig != 15); puts(s.c_str()); fflush(stdout);
  }
}
