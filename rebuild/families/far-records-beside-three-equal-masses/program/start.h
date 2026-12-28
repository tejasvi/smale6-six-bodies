// start.h: the value from which a solution is followed.  The last digits of a record depend on the last digits of its start value, so the table keeps, for each of the numbers,
// by how many places of the last digit the start value differs from the exact solution at the centre of the box; the exact solution is computed here with 106 binary digits.
#pragma once
#include "model.h"
#include <cstring>
struct D2 { double h, l; };
static inline D2 fast(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline D2 two(double a, double b) { double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline D2 operator+(D2 a, D2 b) { D2 s = two(a.h, b.h), t = two(a.l, b.l); s = fast(s.h, s.l + t.h); return fast(s.h, s.l + t.l); }
static inline D2 operator-(D2 a) { return {-a.h, -a.l}; }
static inline D2 operator-(D2 a, D2 b) { return a + -b; }
static inline D2 operator*(D2 a, D2 b) { double p = a.h * b.h, e = mad(a.h, b.h, -p); return fast(p, e + (a.h * b.l + a.l * b.h)); }
struct C2 { D2 r, i; };
template <int N> static void exact(const Box& B, const C* rough, C2* z) {
  const Program &F = FP<N>(), &J = JP<N>(); C o = {0, 0}; Block x[N], p[5]; std::vector<Block> R; std::vector<C2> v(F.ops.size());
  parameters(B, 1, &o, &o, p); for (int k = 0; k < N; k++) z[k] = {{rough[k].r, 0}, {rough[k].i, 0}};
  for (int turn = 0; turn < 12; turn++) {
    for (size_t k = 0; k < F.ops.size(); k++) {
      const auto& q = F.ops[k]; C2& w = v[k];
      switch (q.op) {
        case 'f': w = z[q.a]; break;
        case 'p': w = {{p[q.a].r[0], 0}, {p[q.a].i[0], 0}}; break;
        case 'c': w = {{q.x, 0}, {q.y, 0}}; break;
        case '+': w = {v[q.a].r + v[q.b].r, v[q.a].i + v[q.b].i}; break;
        case '-': w = {v[q.a].r - v[q.b].r, v[q.a].i - v[q.b].i}; break;
        case '*': w = {v[q.a].r * v[q.b].r - v[q.a].i * v[q.b].i, v[q.a].r * v[q.b].i + v[q.a].i * v[q.b].r}; break;
        case 'n': w = {-v[q.a].r, -v[q.a].i}; break;
        case 's': w = {D2{q.x, 0} * v[q.a].r, D2{q.x, 0} * v[q.a].i}; break;
      }
    }
    for (int k = 0; k < N; k++) x[k].r[0] = z[k].r.h, x[k].i[0] = z[k].i.h;
    run(J, 1, x, p, R); C A[N * N], b[N];
    for (int i = 0; i < N; i++) { b[i] = {v[F.out[i]].r.h, v[F.out[i]].i.h}; for (int j = 0; j < N; j++) { const Block& w = R[J.out[i * N + j]]; A[i * N + j] = {w.r[0], w.i[0]}; } }
    solve<N>(A, b);
    for (int k = 0; k < N; k++) z[k] = {z[k].r - D2{b[k].r, 0}, z[k].i - D2{b[k].i, 0}};
  }
}
static inline int64_t place(double x) { int64_t b; memcpy(&b, &x, 8); return b < 0 ? INT64_MIN - b : b; }      // the doubles in their order, numbered
static inline double at_place(int64_t b) { if (b < 0) b = INT64_MIN - b; double x; memcpy(&x, &b, 8); return x; }
// a word of the table: a whole number = so many places away from the exact value; x and a number in hexadecimal = this value
static double start_value(const std::string& w, D2 e) { return w[0] == 'x' ? strtod(w.c_str() + 1, 0) : at_place(place(e.h) + atoll(w.c_str())); }
static std::string start_word(double x, D2 e) { int64_t d = place(x) - place(e.h); if (d > -4096 && d < 4096 && !(x == 0 && std::signbit(x))) return std::to_string(d); char b[40]; snprintf(b, sizeof b, "x%a", x); return b; }
static C value(const Poly& P, double u, double v) {
  double pu[DEG + 1], pv[DEG + 1]; pu[0] = pv[0] = 1; for (int k = 1; k <= DEG; k++) pu[k] = pu[k - 1] * u, pv[k] = pv[k - 1] * v;
  C s = {0, 0}; for (int k = DEG; k >= 0; k--) for (int b = 0; b <= k; b++) { double w = pu[k - b] * pv[b]; s.r += P.c[at(k - b, b)].r * w; s.i += P.c[at(k - b, b)].i * w; } return s;
}
