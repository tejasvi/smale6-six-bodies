// tubes.cpp: the centre series and the approximate inverse of certified tubes, computed from the box and the constant terms with plain double operations in a fixed order (+ - * / only), so that every machine gives the same numbers.
//   g++ -O2 -std=c++17 -ffp-contract=off -o tubes tubes.cpp        (never with -ffast-math)
// One request a line, whole numbers in the unit 2^-60:
//   R  d  box(6: centre and half width of s, A, Tau)  root(4: u2 re im, u3 re im)                      -> 2 x 2 x 84 numbers (series of u2, u3), 2 x 2 x 2 x n numbers (inverse of the root system up to degree d, n terms)
//   C  d  row exponents(5)  column exponents(5)  start(10: re im of five unknowns)                     -> 5 x 2 x 84 numbers, 5 x 5 x 2 x n numbers; it uses box and root series of the last lines R and U
//   U  2 x 2 x 84 numbers: the root series as it is stored                                              -> nothing
//   I                                                                                                  -> 2 x 2 x 84 numbers: the series of 1 / u2^2 and 1 / u3^2 for the last line U
// Series: total degree 6 (84 terms), of the inverse degree d (1, 4, 10, 20, 35, 56, 84 terms), ordered by degree, inside a degree by the exponents (a0, a1, a2) with a2 first, then a1, then a0 rising.
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
struct Ins { char o; int a, b; };
#include "equations.inc"
typedef std::vector<int> VI;
struct Basis { int n = 0; VI I, J, T; int unit[3]; };
static Basis make(int g) {
    Basis B; std::vector<std::array<int, 3>> m; std::map<std::array<int, 3>, int> ix;
    for (int d = 0; d <= g; d++) for (int c = 0; c <= d; c++) for (int b = 0; b + c <= d; b++) { std::array<int, 3> q = {d - b - c, b, c}; ix[q] = (int)m.size(); m.push_back(q); }
    B.n = (int)m.size(); B.unit[0] = ix[{1, 0, 0}]; B.unit[1] = ix[{0, 1, 0}]; B.unit[2] = ix[{0, 0, 1}];
    for (int i = 0; i < B.n; i++) for (int j = 0; j < B.n; j++) { std::array<int, 3> q = {m[i][0] + m[j][0], m[i][1] + m[j][1], m[i][2] + m[j][2]}; if (q[0] + q[1] + q[2] <= g) { B.I.push_back(i); B.J.push_back(j); B.T.push_back(ix[q]); } }
    return B;
}
struct S { std::vector<double> a, b; S(int n = 0) : a(n, 0.0), b(n, 0.0) {} };
static S add(const S& x, const S& y) { S z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] + y.a[i], z.b[i] = x.b[i] + y.b[i]; return z; }
static S sub(const S& x, const S& y) { S z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] - y.a[i], z.b[i] = x.b[i] - y.b[i]; return z; }
static S times(const S& x, double k) { S z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] * k, z.b[i] = x.b[i] * k; return z; }
static S mul(const Basis& B, const S& x, const S& y) {
    S z(B.n);
    for (size_t k = 0; k < B.I.size(); k++) { int i = B.I[k], j = B.J[k], t = B.T[k]; z.a[t] = z.a[t] + (x.a[i] * y.a[j] - x.b[i] * y.b[j]); z.b[t] = z.b[t] + (x.a[i] * y.b[j] + x.b[i] * y.a[j]); }
    return z;
}
static bool zero(const S& s) { return s.a.empty(); }
// values of the rows and, if asked for, their slopes in the unknowns
static void run(const Ins* P, int N, const int* out, int n, const Basis& B, const std::vector<S>& par, const std::vector<S>& x, bool slopes, std::vector<S>& F, std::vector<S>& J) {
    std::vector<S> V(N); std::vector<std::vector<S>> D(slopes ? N : 0, std::vector<S>(n));
    for (int r = 0; r < N; r++) {
        const Ins& t = P[r];
        if (t.o == 'p') V[r] = par[t.a];
        else if (t.o == 'f') V[r] = x[t.a];
        else if (t.o == 'c') { V[r] = S(B.n); V[r].a[0] = t.a / 4.0; V[r].b[0] = t.b / 4.0; }
        else if (t.o == 'k') V[r] = times(V[t.a], t.b);
        else if (t.o == 'a') V[r] = add(V[t.a], V[t.b]);
        else if (t.o == 's') V[r] = sub(V[t.a], V[t.b]);
        else V[r] = mul(B, V[t.a], V[t.b]);
        if (!slopes) continue;
        for (int j = 0; j < n; j++) {
            S& d = D[r][j];
            if (t.o == 'f') { if (t.a == j) { d = S(B.n); d.a[0] = 1.0; } }
            else if (t.o == 'k') { if (!zero(D[t.a][j])) d = times(D[t.a][j], t.b); }
            else if (t.o == 'a' || t.o == 's') {
                const S &p = D[t.a][j], &q = D[t.b][j];
                if (!zero(p) && !zero(q)) d = t.o == 'a' ? add(p, q) : sub(p, q);
                else if (!zero(p)) d = p;
                else if (!zero(q)) d = t.o == 'a' ? q : sub(S(B.n), q);
            } else if (t.o == 'm') {
                bool p = !zero(D[t.a][j]), q = !zero(D[t.b][j]);
                if (q) d = mul(B, V[t.a], D[t.b][j]);
                if (p) { S u = mul(B, D[t.a][j], V[t.b]); d = q ? add(d, u) : u; }
            }
        }
    }
    F.clear(); for (int i = 0; i < n; i++) F.push_back(V[out[i]]);
    if (slopes) { J.clear(); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) J.push_back(zero(D[out[i]][j]) ? S(B.n) : D[out[i]][j]); }
}
struct C { double a = 0, b = 0; };
static C operator*(C p, C q) { return {p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a}; }
static C operator-(C p, C q) { return {p.a - q.a, p.b - q.b}; }
static void inverse(int n, const std::vector<S>& J, std::vector<C>& Y) {      // of the constant terms, with row exchanges
    const int w = 2 * n; std::vector<C> M(n * w);
    for (int i = 0; i < n; i++) for (int j = 0; j < w; j++) { if (j < n) M[i * w + j] = {J[n * i + j].a[0], J[n * i + j].b[0]}; else M[i * w + j] = {j - n == i ? 1.0 : 0.0, 0.0}; }
    for (int c = 0; c < n; c++) {
        int p = c; double best = -1;
        for (int i = c; i < n; i++) { double q = std::fabs(M[i * w + c].a) + std::fabs(M[i * w + c].b); if (q > best) best = q, p = i; }
        if (p != c) for (int j = 0; j < w; j++) std::swap(M[c * w + j], M[p * w + j]);
        C q = M[c * w + c]; double u = q.a * q.a + q.b * q.b; q = {q.a / u, (0.0 - q.b) / u}; for (int j = 0; j < w; j++) M[c * w + j] = M[c * w + j] * q;
        for (int i = 0; i < n; i++) if (i != c) { C f = M[i * w + c]; for (int j = 0; j < w; j++) M[i * w + j] = M[i * w + j] - f * M[c * w + j]; }
    }
    Y.assign(n * n, C()); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Y[n * i + j] = M[i * w + n + j];
}
static const Basis BS[7] = {make(0), make(1), make(2), make(3), make(4), make(5), make(6)}, &B0 = BS[0], &B6 = BS[6];
static S cut(const S& x, int n) { S z(n); for (int i = 0; i < n; i++) z.a[i] = x.a[i], z.b[i] = x.b[i]; return z; }
// x: constant terms in, series out; Y: inverse of the slopes along the series up to the degree of B2
static void tube(const Ins* P, int N, const int* out, int n, const std::vector<S>& par, std::vector<S>& x, std::vector<S>& Y, const Basis& B2) {
    std::vector<S> F, J, p0, x0; std::vector<C> Q; for (auto& s : par) p0.push_back(cut(s, 1)); for (auto& s : x) x0.push_back(cut(s, 1));
    run(P, N, out, n, B0, p0, x0, true, F, J); inverse(n, J, Q);
    for (int it = 0; it < 9; it++) {
        run(P, N, out, n, B6, par, x, false, F, J);
        for (int i = 0; i < n; i++) for (int k = 1; k < B6.n; k++) {
            C d; for (int j = 0; j < n; j++) { C q = Q[n * i + j] * C{F[j].a[k], F[j].b[k]}; d.a = d.a + q.a; d.b = d.b + q.b; }
            x[i].a[k] = x[i].a[k] - d.a; x[i].b[k] = x[i].b[k] - d.b;
        }
    }
    std::vector<S> p2, x2; for (auto& s : par) p2.push_back(cut(s, B2.n)); for (auto& s : x) x2.push_back(cut(s, B2.n));
    run(P, N, out, n, B2, p2, x2, true, F, J); inverse(n, J, Q); Y.assign(n * n, S(B2.n)); for (int i = 0; i < n * n; i++) Y[i].a[0] = Q[i].a, Y[i].b[0] = Q[i].b;
    for (int it = 0; it < 4; it++) {
        std::vector<S> Z(n * n), M(n * n);
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { S a(B2.n); for (int l = 0; l < n; l++) a = add(a, mul(B2, J[n * i + l], Y[n * l + j])); a = sub(S(B2.n), a); if (i == j) a.a[0] = a.a[0] + 2.0; Z[n * i + j] = a; }
        for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { S a(B2.n); for (int l = 0; l < n; l++) a = add(a, mul(B2, Y[n * i + l], Z[n * l + j])); M[n * i + j] = a; }
        Y = M;
    }
}
static const double U60 = 1152921504606846976.0;
static void put(std::string& o, const S& s, int e) { char b[40]; for (const std::vector<double>* v : {&s.a, &s.b}) for (double q : *v) { snprintf(b, sizeof b, "%.0f ", std::nearbyint(std::ldexp(q, e) * U60)); o += b; } }
int main() {
    std::ios::sync_with_stdio(false); std::string l; std::vector<S> par(5, S(B6.n)), Y;
    while (std::getline(std::cin, l)) {
        std::istringstream in(l); char k = 0; in >> k; std::string o; auto num = [&]() { std::string w; in >> w; return std::strtod(w.c_str(), nullptr); };
        int yd = k == 'R' || k == 'C' ? (int)num() : 0; if (yd < 0 || yd > 6) return 3;
        if (k == 'R') {
            for (int t = 0; t < 3; t++) { double c = num() / U60, h = num() / U60; par[t] = S(B6.n); par[t].a[0] = c; par[t].a[B6.unit[t]] = h; }
            std::vector<S> x(2, S(B6.n)), p(par.begin(), par.begin() + 3); for (S& s : x) s.a[0] = num() / U60, s.b[0] = num() / U60;
            tube(ROOT, sizeof ROOT / sizeof *ROOT, ROOT_OUT, 2, p, x, Y, BS[yd]); for (S& s : x) put(o, s, 0); for (S& s : Y) put(o, s, 0);
        } else if (k == 'U') { for (int j = 3; j < 5; j++) { par[j] = S(B6.n); for (double& q : par[j].a) q = num() / U60; for (double& q : par[j].b) q = num() / U60; } continue; }
        else if (k == 'I') {
            for (int j = 3; j < 5; j++) {
                S q = mul(B6, par[j], par[j]), x(B6.n); double u = q.a[0] * q.a[0] + q.b[0] * q.b[0]; x.a[0] = q.a[0] / u; x.b[0] = (0.0 - q.b[0]) / u;
                for (int it = 0; it < 4; it++) { S w = sub(S(B6.n), mul(B6, q, x)); w.a[0] = w.a[0] + 2.0; x = mul(B6, x, w); }
                put(o, x, 0);
            }
        } else if (k == 'C') {
            int r[5], c[5]; for (int& q : r) q = (int)num(); for (int& q : c) q = (int)num(); std::vector<S> x(5, S(B6.n)); for (int j = 0; j < 5; j++) x[j].a[0] = std::ldexp(num() / U60, c[j]), x[j].b[0] = std::ldexp(num() / U60, c[j]);
            tube(CLASS, sizeof CLASS / sizeof *CLASS, CLASS_OUT, 5, par, x, Y, BS[yd]); for (int j = 0; j < 5; j++) put(o, x[j], -c[j]); for (int j = 0; j < 5; j++) for (int i = 0; i < 5; i++) put(o, Y[5 * j + i], -c[j] - r[i]);
        } else return 2;
        o.back() = '\n'; std::cout << o << std::flush;
    }
    return 0;
}
