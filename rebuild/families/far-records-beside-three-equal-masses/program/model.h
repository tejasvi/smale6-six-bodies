/* NOTICE.  This file was written for these texts, but products, quotients, powers or absolute values of complex numbers, or sums, stand in it in the order in which NumPy takes them for arrays
   (https://github.com/numpy/numpy; numpy/_core/src/umath, loops and pairwise sum; numpy/_core/src/npymath, npy_math_complex), so that the last digits are the same.
   Changed: one number at a time, without the cases of infinite numbers.  The notice of NumPy:

   Copyright (c) 2005-2025, NumPy Developers.
   All rights reserved.

   Redistribution and use in source and binary forms, with or without
   modification, are permitted provided that the following conditions are
   met:

       * Redistributions of source code must retain the above copyright
          notice, this list of conditions and the following disclaimer.

       * Redistributions in binary form must reproduce the above
          copyright notice, this list of conditions and the following
          disclaimer in the documentation and/or other materials provided
          with the distribution.

       * Neither the name of the NumPy Developers nor the names of any
          contributors may be used to endorse or promote products derived
          from this software without specific prior written permission.

   THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
   "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
   LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
   A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
   OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
   SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
   LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
   DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
   THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
   (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
   OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE. */
// model.h: from one start value to the polynomials of a record.
// Over a box of two parameters r, e2 (centre and half widths) a solution of the equations is followed from the centre to the 24 x 24 points of the torus |z0| = |z1| = 1,
// r = rc + rh z0, e2 = ec + eh z1, in 40 steps with four (group: five) Newton steps each; a Fourier transform gives its polynomial of degree 10 in z0, z1.
#pragma once
#include "fft24.h"
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
typedef __int128 I;
static const int NT = 24, NP = NT * NT, DEG = 10, NC = 66, BL = 48;   // points of a circle, of the torus; degree; coefficients; points that are computed together
[[noreturn]] static void fail(const std::string& s) { fprintf(stderr, "%s\n", s.c_str()); exit(1); }

// ---------------------------------------------------------------- the equations as straight-line programs (data/equations.txt)
struct Program {
  struct Op { char op; int a, b; double x, y; };
  std::vector<Op> ops; std::vector<int> out;
};
static std::map<std::string, Program> PROG;
static C POW[11][NT];                                  // powers of the 24 points, as numpy's power gives them
static double STEP[41];
static void read_equations(const std::string& file) {
  std::ifstream f(file); if (!f) fail("not there: " + file);
  std::string l; Program* p = nullptr; int npow[11] = {0};
  while (std::getline(f, l)) {
    std::istringstream s(l); std::string w, u, v; s >> w;
    if (w == "program") { s >> u; p = &PROG[u]; }
    else if (w == "out") { int k; while (s >> k) p->out.push_back(k); }
    else if (w == "cst") { s >> u >> v; p->ops.push_back({'c', 0, 0, strtod(u.c_str(), 0), strtod(v.c_str(), 0)}); }
    else if (w == "fv" || w == "pv") { int k; s >> k; p->ops.push_back({w[0], k, 0, 0, 0}); }
    else if (w == "add" || w == "sub" || w == "mul") { int a, b; s >> a >> b; p->ops.push_back({w == "add" ? '+' : w == "sub" ? '-' : '*', a, b, 0, 0}); }
    else if (w == "neg") { int a; s >> a; p->ops.push_back({'n', a, 0, 0, 0}); }
    else if (w == "smul") { int k, a; s >> k >> a; p->ops.push_back({'s', a, 0, (double)k, 0}); }
    else if (w == "pow") { int k; s >> k >> u >> v; POW[k][npow[k]++] = {strtod(u.c_str(), 0), strtod(v.c_str(), 0)}; }
    else if (w == "step") { for (int i = 0; i < 41; i++) { s >> u; STEP[i] = strtod(u.c_str(), 0); } }
  }
  for (int k = 0; k < 11; k++) if (npow[k] != NT) fail("equations.txt is not whole");
}
// the product of complex numbers as numpy computes it for arrays: the first product of a sum is not rounded before the addition
static inline C times(C a, C b) { return {pm(a.r, b.r, a.i, b.i), pp(a.r, b.i, a.i, b.r)}; }
struct Block { double r[BL], i[BL]; };
// the values of a program at m <= BL points; x: unknowns, p: the five parameters r, e1, e2, 1/3, +-sqrt 3
static void run(const Program& P, int m, const Block* x, const Block* p, std::vector<Block>& R) {
  if (R.size() < P.ops.size()) R.resize(P.ops.size());
  for (size_t k = 0; k < P.ops.size(); k++) {
    const auto& o = P.ops[k]; Block& z = R[k];
    switch (o.op) {
      case 'f': z = x[o.a]; break;
      case 'p': z = p[o.a]; break;
      case 'c': for (int q = 0; q < m; q++) z.r[q] = o.x, z.i[q] = o.y; break;
      case '+': { const Block &a = R[o.a], &b = R[o.b]; for (int q = 0; q < m; q++) z.r[q] = a.r[q] + b.r[q], z.i[q] = a.i[q] + b.i[q]; } break;
      case '-': { const Block &a = R[o.a], &b = R[o.b]; for (int q = 0; q < m; q++) z.r[q] = a.r[q] - b.r[q], z.i[q] = a.i[q] - b.i[q]; } break;
      case '*': { const Block &a = R[o.a], &b = R[o.b]; for (int q = 0; q < m; q++) { double s = pm(a.r[q], b.r[q], a.i[q], b.i[q]), t = pp(a.r[q], b.i[q], a.i[q], b.r[q]); z.r[q] = s, z.i[q] = t; } } break;
      case 'n': { const Block& a = R[o.a]; for (int q = 0; q < m; q++) z.r[q] = -a.r[q], z.i[q] = -a.i[q]; } break;
      case 's': { const Block& a = R[o.a]; for (int q = 0; q < m; q++) z.r[q] = o.x * a.r[q], z.i[q] = o.x * a.i[q]; } break;
    }
  }
}
struct Box { double rc, rh, ec, eh; int chart; };
static void parameters(const Box& B, int m, const C* z0, const C* z1, Block* p) {     // e1 = -1 on this side
  for (int q = 0; q < m; q++) {
    p[0].r[q] = B.rc + B.rh * z0[q].r; p[0].i[q] = 0. + B.rh * z0[q].i; p[1].r[q] = -1; p[1].i[q] = 0;
    p[2].r[q] = B.ec + B.eh * z1[q].r; p[2].i[q] = 0. + B.eh * z1[q].i; p[3].r[q] = 1. / 3; p[3].i[q] = 0; p[4].r[q] = B.chart * 0x1.bb67ae8584caap+0; p[4].i[q] = 0;
  }
}
// one Newton step at m points
template <int N> static void step(const Program& F, const Program& J, int m, Block* x, const Block* p) {
  thread_local std::vector<Block> RF, RJ;
  run(F, m, x, p, RF); run(J, m, x, p, RJ);
  for (int q = 0; q < m; q++) {
    C A[N * N], b[N];
    for (int i = 0; i < N; i++) { b[i] = {RF[F.out[i]].r[q], RF[F.out[i]].i[q]}; for (int j = 0; j < N; j++) { const Block& z = RJ[J.out[i * N + j]]; A[i * N + j] = {z.r[q], z.i[q]}; } }
    solve<N>(A, b);
    for (int k = 0; k < N; k++) x[k].r[q] -= b[k].r, x[k].i[q] -= b[k].i;
  }
}
template <int N> static const Program& FP() { static const Program& P = PROG[N == 2 ? "UF" : "FF"]; return P; }
template <int N> static const Program& JP() { static const Program& P = PROG[N == 2 ? "UJ" : "FJ"]; return P; }
template <int N> static void centre(const Box& B, C* z, int its) {
  Block x[N], p[5]; C o = {0, 0}; parameters(B, 1, &o, &o, p);
  for (int k = 0; k < N; k++) x[k].r[0] = z[k].r, x[k].i[0] = z[k].i;
  for (int i = 0; i < its; i++) step<N>(FP<N>(), JP<N>(), 1, x, p);
  for (int k = 0; k < N; k++) z[k] = {x[k].r[0], x[k].i[0]};
}
typedef std::vector<C> Values;                                                  // at the 576 points
template <int N> static void track(const Box& B, const C* start, Values* z) {
  for (int k = 0; k < N; k++) z[k].assign(NP, start[k]);
  for (int q0 = 0; q0 < NP; q0 += BL) {
    Block x[N], p[5]; C a[BL], b[BL];
    for (int k = 0; k < N; k++) for (int q = 0; q < BL; q++) x[k].r[q] = start[k].r, x[k].i[q] = start[k].i;
    for (int s = 0; s < 41; s++) {
      for (int q = 0; q < BL; q++) { C w = POW[1][(q0 + q) / NT], v = POW[1][(q0 + q) % NT]; a[q] = {STEP[s] * w.r, STEP[s] * w.i}; b[q] = {STEP[s] * v.r, STEP[s] * v.i}; }
      parameters(B, BL, a, b, p);
      for (int i = 0; i < (N == 2 ? 5 : 4); i++) step<N>(FP<N>(), JP<N>(), BL, x, p);
    }
    for (int k = 0; k < N; k++) for (int q = 0; q < BL; q++) z[k][q0 + q] = {x[k].r[q], x[k].i[q]};
  }
}
// ---------------------------------------------------------------- polynomials; the coefficient of z0^a z1^b stands at place at(a, b): by degree, then by b
static inline int at(int a, int b) { int k = a + b; return k * (k + 1) / 2 + b; }
struct Poly { C c[NC]; };
struct Whole { I re[NC], im[NC]; };                                            // in units of 2^-60
static Poly fourier(const Values& v) {
  C x[NT][NT], c[NT];
  for (int i = 0; i < NT; i++) { for (int j = 0; j < NT; j++) x[i][j] = v[i * NT + j]; fft24(x[i]); }
  const double f = 1. / 576; Poly P;
  for (int b = 0; b <= DEG; b++) { for (int i = 0; i < NT; i++) c[i] = x[i][b]; fft24(c); for (int a = 0; a + b <= DEG; a++) P.c[at(a, b)] = {c[a].r * f, c[a].i * f}; }
  return P;
}
static inline I units(double x) { return (I)std::nearbyint(x * 0x1p60); }
static Whole whole(const Poly& P) { Whole W; for (int k = 0; k < NC; k++) W.re[k] = units(P.c[k].r), W.im[k] = units(P.c[k].i); return W; }
// the values of a polynomial at the 576 points, summed up in the given order of the terms
static Values evaluate(const Poly& P, bool by_degree) {
  Values v(NP, C{0, 0});
  auto term = [&](int a, int b) { C c = P.c[at(a, b)]; for (int i = 0; i < NT; i++) { C t = times(c, POW[a][i]); for (int j = 0; j < NT; j++) { C u = times(t, POW[b][j]); C& z = v[i * NT + j]; z.r += u.r; z.i += u.i; } } };
  if (by_degree) for (int k = 0; k <= DEG; k++) for (int a = k; a >= 0; a--) term(a, k - a);
  else for (int a = 0; a <= DEG; a++) for (int b = 0; a + b <= DEG; b++) term(a, b);
  return v;
}
template <int N> static void blocks(const Box& B, const Values* v, int q0, Block* x, Block* p) {
  C a[BL], b[BL]; for (int q = 0; q < BL; q++) a[q] = POW[1][(q0 + q) / NT], b[q] = POW[1][(q0 + q) % NT];
  parameters(B, BL, a, b, p); for (int k = 0; k < N; k++) for (int q = 0; q < BL; q++) x[k].r[q] = v[k][q0 + q].r, x[k].i[q] = v[k][q0 + q].i;
}
// an approximate inverse of the matrix of derivatives, as N x N polynomials
template <int N> static void inverse_polynomials(const Box& B, const Poly* P, Whole* Y) {
  Values v[N], y[N * N]; for (int k = 0; k < N; k++) v[k] = evaluate(P[k], false); for (auto& e : y) e.resize(NP);
  std::vector<Block> R; const Program& J = JP<N>();
  for (int q0 = 0; q0 < NP; q0 += BL) {
    Block x[N], p[5]; blocks<N>(B, v, q0, x, p); run(J, BL, x, p, R);
    for (int q = 0; q < BL; q++) { C A[N * N], X[N * N]; for (int e = 0; e < N * N; e++) A[e] = {R[J.out[e]].r[q], R[J.out[e]].i[q]}; inverse<N>(A, X); for (int e = 0; e < N * N; e++) y[e][q0 + q] = X[e]; }
  }
  for (int e = 0; e < N * N; e++) Y[e] = whole(fourier(y[e]));
}
static inline C one_over(C z) {
  if (std::fabs(z.r) >= std::fabs(z.i)) { double q = z.i / z.r, s = 1. / (z.r + z.i * q); return {(1. + 0. * q) * s, (0. - 1. * q) * s}; }
  double q = z.r / z.i, s = 1. / (z.i + z.r * q); return {(1. * q + 0.) * s, (0. * q - 1.) * s};
}
// polynomials of 1 / U2, 1 / U3, 1 / x^2, 1 / y^2, 1 / A1 on the box, out of the whole-number polynomials of a record
static void seeds(const Box& B, const Whole* W, Whole* S) {
  Values v[7], s[5]; for (auto& e : s) e.resize(NP);
  for (int k = 0; k < 7; k++) { Poly P; for (int c = 0; c < NC; c++) P.c[c] = {(double)W[k].re[c] * 0x1p-60, (double)W[k].im[c] * 0x1p-60}; v[k] = evaluate(P, true); }
  std::vector<Block> R; const Program& Q = PROG["SEEDS"];
  for (int q0 = 0; q0 < NP; q0 += BL) { Block x[7], p[5]; blocks<7>(B, v, q0, x, p); run(Q, BL, x, p, R); for (int k = 0; k < 5; k++) for (int q = 0; q < BL; q++) s[k][q0 + q] = one_over({R[Q.out[k]].r[q], R[Q.out[k]].i[q]}); }
  for (int k = 0; k < 5; k++) S[k] = whole(fourier(s[k]));
}
// rounding: only the coefficients up to degree d, each to p binary digits of the largest one
static void coarse(Whole& W, int d, int p) {
  for (I* c : {W.re, W.im}) {
    int n = (d + 1) * (d + 2) / 2, top = 0;
    for (int k = 0; k < NC; k++) { if (k >= n) c[k] = 0; unsigned __int128 m = c[k] < 0 ? -(unsigned __int128)c[k] : (unsigned __int128)c[k]; int b = 0; while (m) b++, m >>= 1; if (b > top) top = b; }
    int e = top > p ? top - p : 0; I half = ((I)1 << e) >> 1; for (int k = 0; k < n; k++) c[k] = ((c[k] + half) >> e) << e;
  }
}
