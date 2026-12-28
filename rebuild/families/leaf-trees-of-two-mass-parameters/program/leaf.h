// leaf.h: a leaf certificate from its box, its chart and a point near its zero: the second-order Taylor polynomial of the zero in the two masses and the
// Taylor polynomial of the inverse of the Jacobian, as whole numbers in units of 2^-60 (the exact values, rounded to the nearest).
#pragma once
#include "charts.h"
#include "series.h"
typedef __int128 i128;
static i128 unit(dd v) { double a = v.h * 1152921504606846976.0, b = v.l * 1152921504606846976.0, r = std::nearbyint(a), e = std::nearbyint((a - r) + b); return (i128)r + (i128)e; }
static dd exact(i128 a) { double p = (double)a; double q = (double)(a - (i128)p); return quick(p / 1152921504606846976.0, q / 1152921504606846976.0); }
static Prog equations(const Eq* e, int n, const int* out) {
    Prog P; P.nv = 6; std::vector<int> at(n); for (int i = 0; i < n; i++) { Node t; t.o = e[i].o; t.a = e[i].a; t.b = e[i].b; t.c = cmk(0); if (t.o == 'c') t.c = cmk(e[i].a); else if (t.o == 'a' || t.o == 's' || t.o == 'm') { t.a = at[t.a]; t.b = at[t.b]; } else if (t.o == 'n' || t.o == 'k') { Node c; c.o = 'c'; c.a = c.b = 0; c.c = cmk(t.o == 'n' ? -1 : e[i].b); P.p.push_back(c); t.o = 'm'; t.a = at[e[i].a]; t.b = (int)P.p.size() - 1; } P.p.push_back(t); at[i] = (int)P.p.size() - 1; }
    for (int i = 0; i < 6; i++) P.out.push_back(at[out[i]]); return P;
}
static const Prog E7 = equations(C7, sizeof(C7) / sizeof(Eq), O7), E71 = equations(C71, sizeof(C71) / sizeof(Eq), O71);
static const Basis B2(2); static const int TERM[6] = {0, 1, 2, 4, 5, 6};           // 1, s, t, s^2, s t, t^2 among the monomials of three variables
struct Leaf { int chart, kill, kind; i128 c[6][6][2], Y[6][6][6][2]; int64_t rad[6]; };   // c[term][unknown][re, im], Y[term][row][column][re, im]
struct Box { int64_t m2, h2, m3, h3; };
static bool centre(const Box& b, int chart, const std::vector<cd>& near, int steps, std::vector<S>& pin, std::vector<cd>& z, std::vector<cd>& A) {       // Newton's method at the centre of the box
    pin.assign(2, S(B2.n, cmk(0))); pin[0][0] = {exact(b.m2), mk(0)}; pin[0][1] = {exact(b.h2), mk(0)}; pin[1][0] = {exact(b.m3), mk(0)}; pin[1][2] = {exact(b.h3), mk(0)};
    std::vector<S> x; if (!solve(chart == 7 ? E7 : E71, B2, 0, near, pin, x, A, steps)) return false; z.resize(6); for (int i = 0; i < 6; i++) { z[i] = x[i][0]; if (!(std::fabs(z[i].r.h) < 1e6 && std::fabs(z[i].i.h) < 1e6)) return false; } return true;
}
static void leaf_centre(Leaf& L, const std::vector<S>& pin, const std::vector<cd>& z, const std::vector<cd>& A) {
    const Prog& P = L.chart == 7 ? E7 : E71; std::vector<S> x(6, S(B2.n, cmk(0))), V; for (int i = 0; i < 6; i++) x[i][0] = z[i];
    for (int g = 1; g <= 2; g++) { run(P, B2, g, x, pin, V, nullptr); for (int t = B2.cnt[g - 1]; t < B2.cnt[g]; t++) for (int i = 0; i < 6; i++) { cd e = cmk(0); for (int j = 0; j < 6; j++) e = e + A[i * 6 + j] * V[P.out[j]][t]; x[i][t] = cmk(0) - e; } }
    for (int i = 0; i < 6; i++) for (int t = 0; t < 6; t++) { L.c[t][i][0] = unit(x[i][TERM[t]].r); L.c[t][i][1] = unit(x[i][TERM[t]].i); }
}
static int terms(const Leaf& L) { return L.kind == 0 ? 1 : L.kind == 1 ? 3 : 6; }
static void leaf_inverse(Leaf& L, const std::vector<S>& pin, const std::vector<cd>& A) {          // along the centre as it is written, rounded
    const Prog& P = L.chart == 7 ? E7 : E71; std::vector<S> x(6, S(B2.n, cmk(0))), Y; for (int i = 0; i < 6; i++) for (int t = 0; t < 6; t++) x[i][TERM[t]] = {exact(L.c[t][i][0]), exact(L.c[t][i][1])};
    if (L.kind) inverse_series(P, B2, L.kind, x, pin, A, Y); for (int t = 0; t < terms(L); t++) for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { cd y = L.kind ? Y[i * 6 + j][TERM[t]] : A[i * 6 + j]; L.Y[t][i][j][0] = unit(y.r); L.Y[t][i][j][1] = unit(y.i); }
}
