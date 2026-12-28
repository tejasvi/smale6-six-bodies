// pieces.cpp: the packed pieces.  A piece is a tube around one solution of six polynomial equations in six unknowns over a box: a real interval (the slab, x6) and a disc (x7).  It is one whole
// number: 70 header numbers (box, scales, radii, bounds), six centre polynomials and 36 polynomials for the inverse of the derivative, unit 2^-60, every number as 7 bits of length and its bits.
//   pieces ROWS < REQUESTS > ANSWERS        one line each: the number in hexadecimal digits, or "-"
// A request: CHART WAY FORM  s0 hs tr ti rt  NC NP NV NJ  kind  rn rd sn sd qn qd  floor  start (twelve numbers)
//   box: interval s0 -+ hs, disc of centre (tr, ti) and radius rt (unit 2^-60); degrees of the centre, of the inverse, of the two checks; radii r, rs and factor q as fractions; least scale
//   WAY: Y or R; the twelve numbers at the end (real and imaginary parts of the six unknowns) are the start for the solution over the centre of the box: one step of Newton's method leads to it (R:
//   with x6 as a real number, Y: as a complex one), in the order in which the numbers were first computed; the last digits depend on it.
//   FORM: 0 = linear systems in the steps of processors with AVX-512, 1 = without
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include "floats.h"
static i128 whole_number(const std::string &s) { i128 v = 0; size_t i = s[0] == '-'; for (; i < s.size(); i++) v = v * 10 + (s[i] - '0'); return s[0] == '-' ? -v : v; }
struct Bits { std::vector<u64> w; size_t pos = 0;
  void put(u128 v, int n) { while (n > 0) { size_t i = pos >> 6; int o = pos & 63, k = 64 - o < n ? 64 - o : n; if (w.size() <= i) w.resize(i + 1, 0); w[i] |= ((u64)v & (k == 64 ? ~0ull : (1ull << k) - 1)) << o; v >>= k; n -= k; pos += k; } }
  void field(i128 v) { u128 z = v >= 0 ? (u128)v << 1 : ((u128)(-v) << 1) - 1; int L = z >> 64 ? 128 - __builtin_clzll((u64)(z >> 64)) : (u64)z ? 64 - __builtin_clzll((u64)z) : 0; put(L, 7); put(z, L); }
  void field(const TM &t) { field((i128)t.n); for (int a = 0; a < t.n; a++) { field((i128)t.len[a]); for (int b = 0; b < t.len[a]; b++) { field(t.c[a][b].r); field(t.c[a][b].i); } } }
  std::string hex() const { static const char *H = "0123456789abcdef"; std::string s; for (size_t i = w.size() * 16; i-- > 0;) { int d = w[i / 16] >> (4 * (i % 16)) & 15; if (d || !s.empty()) s += H[d]; } return s; } };
int main(int argc, char **argv) {
  std::map<std::string, Rows> R; { FILE *f = argc > 1 ? fopen(argv[1], "r") : nullptr; if (!f) { fprintf(stderr, "pieces ROWS < REQUESTS\n"); return 2; } char nm[64]; int n;
    while (fscanf(f, "%63s", nm) == 1) { Rows &r = R[nm]; for (int l = 0; l < 6; l++) { if (fscanf(f, "%d", &n) != 1) return 2; for (int k = 0; k < n; k++) { Term t; for (int i = 0; i < 8; i++) if (fscanf(f, "%d", t.e + i) != 1) return 2; if (fscanf(f, "%ld", &t.k) != 1) return 2; r.p[l].push_back(t); } } finish(r); } fclose(f); }
  std::string line; static Fit ft; static TM Cp[6], Yp[36];
  while (std::getline(std::cin, line)) { std::istringstream in(line); std::string nm, way, x; std::vector<std::string> a; in >> nm >> way >> SKY; SKY = !SKY; while (in >> x) a.push_back(x); auto V = [&](int i) { return whole_number(a.at(i)); }; auto real = [&](i128 v) { return std::ldexp((double)v, -60); }; auto dbl = [&](int i) { return strtod(a.at(i).c_str(), nullptr); };
    const Rows &r = R.at(nm); Path P(r); i128 s0 = V(0), hs = V(1), tr = V(2), ti = V(3), rt = V(4); int NC = (int)V(5), NP = (int)V(6), NV = (int)V(7), NJ = (int)V(8); double S = real(s0), kf = dbl(16); C t0 = {real(tr), real(ti)}, u[6];
    for (int i = 0; i < 6; i++) u[i] = {dbl(17 + 2 * i), dbl(18 + 2 * i)};
    if (!P.newton(u, {S, 0}, way == "R", t0) || !fit(P, u, S, t0, 2 * real(hs), 2 * real(rt), ft)) { puts("-"); fflush(stdout); continue; }
    i128 Kc[6], F[6], B[6][6]; for (int i = 0; i < 6; i++) { double k = std::fmax(size(u[i]), kf); Kc[i] = whole(k); if (Kc[i] < 1) Kc[i] = 1; double w = 1.0 / std::ldexp((double)Kc[i], -60); poly(Cp[i], NC, &ft.Y[0][0][i], 96, 6, 1); for (int j = 0; j < 6; j++) poly(Yp[6 * i + j], NP, &ft.J[0][0][6 * i + j], 16 * 36, 36, w); }
    bounds(r, NV, NJ, s0, hs, tr, ti, rt, Cp, Yp, Kc, F, B);
    Bits b; b.field(1 + V(9)); b.field((i128)NV); b.field((i128)NJ); b.field(s0); b.field(hs); b.field(tr); b.field(ti); b.field(rt); for (int i = 0; i < 6; i++) b.field(Kc[i]); for (int i = 10; i < 16; i++) b.field(V(i));
    for (int i = 0; i < 8; i++) b.field((i128)r.top[i]); for (int i = 0; i < 6; i++) b.field(F[i]); for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) b.field(B[i][j]);
    for (int i = 0; i < 6; i++) b.field(Cp[i]); for (int i = 0; i < 36; i++) b.field(Yp[i]);
    puts(b.hex().c_str()); fflush(stdout); }
}
