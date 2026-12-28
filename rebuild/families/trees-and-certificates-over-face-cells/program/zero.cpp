// zero.cpp: the zero of the six equations of a face chart near a start, with 113-bit numbers, and the two matrices of first derivatives there, rounded to double.
// zero GRAPHDIR < questions      question:  chart  pc pc pc (whole numbers at 2^-80)  start (12 decimal or hexadecimal floats: re im of the six unknowns)
// answer:  size of the last correction (1 = the 113 bits do not settle every double below),  12 pairs "mantissa exponent" (re im ..),  72 doubles (Jacobian matrix by the unknowns, row by row, re im), 36 doubles (by the three parameters);  "?" when Newton's method does not settle
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <quadmath.h>
#include <string>
#include <vector>
typedef long double LD; typedef __float128 Q;
template <class T> struct C { T r, i; };
template <class T> static inline C<T> operator+(C<T> a, C<T> b) { return {a.r + b.r, a.i + b.i}; }
template <class T> static inline C<T> operator-(C<T> a, C<T> b) { return {a.r - b.r, a.i - b.i}; }
template <class T> static inline C<T> operator*(C<T> a, C<T> b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline LD ab2(C<LD> a) { return a.r * a.r + a.i * a.i; }
struct Graph { int n; std::vector<char> op; std::vector<int> a, b, oF, oFS, oA; std::vector<C<Q>> c; int F[6], S[36], P[18]; };
static bool load(const std::string &p, Graph &g) {
  FILE *f = fopen(p.c_str(), "r"); if (!f) return false; char buf[512], w[256]; int N, gg, cj; if (!fgets(buf, 512, f) || sscanf(buf, "chart %255s %d %d %d %d", w, &N, &gg, &cj, &g.n) != 5) return false;
  g.op.resize(g.n); g.a.assign(g.n, -1); g.b.assign(g.n, -1); g.c.assign(g.n, {0, 0});
  for (int i = 0; i < g.n; i++) { if (!fgets(buf, 512, f)) return false; g.op[i] = buf[0]; char *q = buf + 1; if (buf[0] == 'c') { g.c[i].r = scalbnq(strtoflt128(q, &q), -80); g.c[i].i = scalbnq(strtoflt128(q, &q), -80); } else { g.a[i] = strtol(q, &q, 10); if (strchr("+-*", buf[0])) g.b[i] = strtol(q, &q, 10); } }
  auto rd = [&](int *x, int k) { char q[4]; if (fscanf(f, "%3s", q) != 1) return false; for (int i = 0; i < k; i++) if (fscanf(f, "%d", x + i) != 1) return false; return true; }; if (!rd(g.F, 6) || !rd(g.S, 36) || !rd(g.P, 18)) return false; fclose(f);
  auto reach = [&](std::vector<int> st) { std::vector<char> s(g.n, 0); std::vector<int> o; while (!st.empty()) { int x = st.back(); st.pop_back(); if (s[x]) continue; s[x] = 1; if (g.op[x] != 'c' && g.op[x] != 'v') { st.push_back(g.a[x]); if (g.b[x] >= 0) st.push_back(g.b[x]); } } for (int i = 0; i < g.n; i++) if (s[i]) o.push_back(i); return o; };
  std::vector<int> r(g.F, g.F + 6); g.oF = reach(r); r.insert(r.end(), g.S, g.S + 36); g.oFS = reach(r); r.insert(r.end(), g.P, g.P + 18); g.oA = reach(r); return true;
}
template <class T> static void eval(const Graph &g, const std::vector<int> &o, const T p[3], const C<T> X[6], std::vector<C<T>> &v) {
  if ((int)v.size() < g.n) v.resize(g.n);
  for (int i : o) switch (g.op[i]) {
    case 'c': v[i] = {(T)g.c[i].r, (T)g.c[i].i}; break;
    case 'v': v[i] = g.a[i] < 3 ? C<T>{p[g.a[i]], 0} : X[g.a[i] - 3]; break;
    case '+': v[i] = v[g.a[i]] + v[g.b[i]]; break;
    case '-': v[i] = v[g.a[i]] - v[g.b[i]]; break;
    case '*': v[i] = v[g.a[i]] * v[g.b[i]]; break;
    case 'n': v[i] = {-v[g.a[i]].r, -v[g.a[i]].i}; break;
    case 'j': v[i] = {v[g.a[i]].r, -v[g.a[i]].i}; break;
  }
}
// bounds for the errors of all nodes: every rounding on the way, and the doubt in the zero itself (dx)
static void doubt(const Graph &g, const std::vector<C<Q>> &w, const C<LD> dx[6], std::vector<C<LD>> &e) {
  const LD u = 0x1p-112L; if ((int)e.size() < g.n) e.resize(g.n);
  auto ab = [](Q x) { LD y = (LD)x; return y < 0 ? -y : y; };
  for (int i : g.oA) switch (g.op[i]) {
    case 'c': e[i] = {0, 0}; break;
    case 'v': e[i] = g.a[i] < 3 ? C<LD>{0, 0} : dx[g.a[i] - 3]; break;
    case '+': case '-': { C<LD> x = e[g.a[i]], y = e[g.b[i]]; e[i] = {x.r + y.r + u * ab(w[i].r), x.i + y.i + u * ab(w[i].i)}; break; }
    case '*': { C<LD> x = e[g.a[i]], y = e[g.b[i]]; LD ar = ab(w[g.a[i]].r), ai = ab(w[g.a[i]].i), br = ab(w[g.b[i]].r), bi = ab(w[g.b[i]].i);
      e[i] = {ar * y.r + br * x.r + ai * y.i + bi * x.i + x.r * y.r + x.i * y.i + 2 * u * (ar * br + ai * bi), ar * y.i + bi * x.r + ai * y.r + br * x.i + x.r * y.i + x.i * y.r + 2 * u * (ar * bi + ai * br)}; break; }
    default: e[i] = e[g.a[i]];
  }
}
static bool solve(C<LD> A[6][6], C<LD> B[6]) {
  auto inv = [](C<LD> a) { LD d = ab2(a); return C<LD>{a.r / d, -a.i / d}; };
  for (int k = 0; k < 6; k++) { int p = k; LD b = 0; for (int i = k; i < 6; i++) { LD q = ab2(A[i][k]); if (q > b) { b = q; p = i; } } if (!(b > 0) || !std::isfinite((double)b)) return false; if (p != k) { for (int j = 0; j < 6; j++) std::swap(A[p][j], A[k][j]); std::swap(B[p], B[k]); }
    C<LD> d = inv(A[k][k]); for (int i = k + 1; i < 6; i++) { C<LD> f = A[i][k] * d; for (int j = k + 1; j < 6; j++) A[i][j] = A[i][j] - f * A[k][j]; B[i] = B[i] - f * B[k]; } }
  for (int k = 5; k >= 0; k--) { C<LD> s = B[k]; for (int i = k + 1; i < 6; i++) s = s - A[k][i] * B[i]; B[k] = s * inv(A[k][k]); } return true;
}
int main(int argc, char **argv) {
  std::map<std::string, Graph> M; std::string dir = argc > 1 ? argv[1] : "."; static char line[1 << 14]; std::vector<C<LD>> v, er; std::vector<C<Q>> w;
  while (fgets(line, sizeof(line), stdin)) {
    char *sv = line, *t = strsep(&sv, " \n"); std::string nm = t; if (!M.count(nm)) { Graph g; if (!load(dir + "/" + nm + ".dag", g)) { puts("? no graph"); fflush(stdout); continue; } M[nm] = g; } const Graph &g = M[nm];
    Q p[3]; LD pl[3]; C<LD> X[6]; for (int k = 0; k < 3; k++) { p[k] = scalbnq(strtoflt128(strsep(&sv, " \n"), nullptr), -80); pl[k] = (LD)p[k]; } for (int i = 0; i < 6; i++) { X[i].r = strtold(strsep(&sv, " \n"), nullptr); X[i].i = strtold(strsep(&sv, " \n"), nullptr); }
    bool ok = false; C<LD> A[6][6], B[6]; LD prev = 1e300L;
    for (int it = 0; it < 60; it++) { eval<LD>(g, g.oFS, pl, X, v); for (int i = 0; i < 6; i++) { B[i] = v[g.F[i]]; for (int j = 0; j < 6; j++) A[i][j] = v[g.S[i * 6 + j]]; } if (!solve(A, B)) break; LD m = 0, x = 1; for (int i = 0; i < 6; i++) { m = std::max(m, sqrtl(ab2(B[i]))); X[i] = X[i] - B[i]; x = std::max(x, sqrtl(ab2(X[i]))); }
      if (!std::isfinite((double)m)) break; if (m < 1e-13L * x || (it > 3 && m < 1e-10L * x && m > prev / 2) || (it > 6 && m < 1e-6L * x && m > prev / 2)) { ok = true; break; } prev = m; }
    if (!ok) { puts("?"); fflush(stdout); continue; }
    C<Q> Y[6]; for (int i = 0; i < 6; i++) Y[i] = {(Q)X[i].r, (Q)X[i].i}; ok = false; LD last = 1e300L;
    for (int it = 0; it < 12; it++) { eval<Q>(g, g.oF, p, Y, w); for (int i = 0; i < 6; i++) X[i] = {(LD)Y[i].r, (LD)Y[i].i}; eval<LD>(g, g.oFS, pl, X, v); for (int i = 0; i < 6; i++) { B[i] = {(LD)w[g.F[i]].r, (LD)w[g.F[i]].i}; for (int j = 0; j < 6; j++) A[i][j] = v[g.S[i * 6 + j]]; } if (!solve(A, B)) break; LD m = 0; for (int i = 0; i < 6; i++) { m = std::max(m, sqrtl(ab2(B[i]))); Y[i].r -= (Q)B[i].r; Y[i].i -= (Q)B[i].i; } if (it > 0 && (m < 1e-29L || (m < 1e-18L && m > last / 8))) { ok = true; last = m; break; } last = m; }
    if (!ok) { puts("?"); fflush(stdout); continue; }
    eval<Q>(g, g.oA, p, Y, w); std::string s; char b[64]; snprintf(b, 64, "%.3Le ", last); s = b;
    // a number whose double hangs on the last bits of this arithmetic (small because large terms cancel, or close to the middle between two doubles) gives the whole question back: 1 in place of the size
    // of the last correction, and certificate.py takes 40 digits
    C<LD> dx[6]; for (int i = 0; i < 6; i++) { auto ab = [](LD x) { return x < 0 ? -x : x; }; dx[i] = {16 * ab(B[i].r) + 0x1p-110L * ab((LD)Y[i].r), 16 * ab(B[i].i) + 0x1p-110L * ab((LD)Y[i].i)}; }
    doubt(g, w, dx, er); bool sure = true; auto firm = [&](Q x, LD d) { Q q = 2 * (Q)d; return (double)(x - q) == (double)(x + q); };
    for (int i = 0; i < 54 && sure; i++) { int k = i < 36 ? g.S[i] : g.P[i - 36]; sure = firm(w[k].r, er[k].r) && firm(w[k].i, er[k].i); }
    if (!sure && last < 1) { snprintf(b, 64, "%.3Le ", (LD)1); s = b; }
    for (int i = 0; i < 12; i++) { int e; Q m = frexpq(i & 1 ? Y[i / 2].i : Y[i / 2].r, &e); __int128 k = (__int128)scalbnq(m, 113); bool n = k < 0; unsigned __int128 u = n ? -(unsigned __int128)k : (unsigned __int128)k; snprintf(b, 64, "%s%llx%016llx %d ", n ? "-" : "", (unsigned long long)(u >> 64), (unsigned long long)u, e - 113); s += b; }
    auto put = [&](C<Q> z) { snprintf(b, 64, "%a %a ", (double)z.r, (double)z.i); s += b; }; for (int i = 0; i < 36; i++) put(w[g.S[i]]); for (int i = 0; i < 18; i++) put(w[g.P[i]]);
    puts(s.c_str()); fflush(stdout);
  }
}
