// tubes.cpp: over a small box in three parameters: the root of a first system (2 unknowns) and, with it as two more parameters, the roots of a second system (5 unknowns, scaled) as polynomials of degree 6,
// and the inverses of the Jacobians along these polynomials (degree 2 or 6). The coefficients are Fourier sums over 16^3 points of the torus |z_1| = |z_2| = |z_3| = 1 (parameter i = c_i + h_i z_i), unit 2^-60.
// Only + - * / on doubles, each rounded by itself, in a fixed order (no fused steps, no library): every machine gives the same numbers.
//   tubes PROGRAMS < REQUESTS > the numbers, in units of 2^-60, as doubles
// PROGRAMS: for each system   P name m nF nJ,  then nF lines of the equations and nJ lines of the Jacobian (f i unknown, p i parameter, c re im constant in units of 2^-60,
//           a x y sum, s x y difference, m x y product, n x negative, k r x multiple; x, y = numbers of earlier lines), then the m rows and the m*m entries (numbers of lines, -1 = zero)
// REQUESTS: first and second system, c0 c1 c2 h0 h1 h2 (units of 2^-60), 4 numbers (a rough root of the first system at the centre), degree of its inverse, number of roots of the second system,
//           and for each: 5 row scales, 5 column scales (powers of 2), 10 numbers (a rough root), degree of the inverse
// ANSWER: for each root m polynomials (84 real parts, 84 imaginary parts, by degree) and the m*m entries of the inverse
// c++ -O3 -std=c++17 -ffp-contract=off -o tubes tubes.cpp        (-mavx2 makes it faster, the numbers stay the same)
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <vector>
typedef double V __attribute__((vector_size(32)));                   // four points at a time
struct C { V r, i; };
static inline V all(double x) { return V{x, x, x, x}; }
static inline C mul(const C& a, const C& b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline double top(const V& a) { double m = 0; for (int l = 0; l < 4; l++) { double x = std::fabs(a[l]); if (!(x <= m)) m = x; } return m; }
static const int N = 16, pts = N * N * N, D = 6, T = 84, STEPS = 8;
static int E[T][3];
static const double C1 = 0x1.d906bcf328d46p-1, C2 = 0x1.6a09e667f3bcdp-1, C3 = 0x1.87de2a6aea963p-2, TC[16] = {1, C1, C2, C3, 0, -C3, -C2, -C1, -1, -C1, -C2, -C3, 0, C3, C2, C1}, TS[16] = {0, C3, C2, C1, 1, C1, C2, C3, 0, -C3, -C2, -C1, -1, -C1, -C2, -C3};
struct Ins { char o; int x, y; double r, i; };
struct Prog { int m; std::vector<Ins> F, J; std::vector<int> fo, jo; };
static void run(const std::vector<Ins>& P, const C* u, const C* par, C* v) {
    for (size_t k = 0; k < P.size(); k++) {
        const Ins& q = P[k]; C& z = v[k];
        switch (q.o) {
            case 'f': z = u[q.x]; break;
            case 'p': z = par[q.x]; break;
            case 'c': z.r = all(q.r); z.i = all(q.i); break;
            case 'a': z.r = v[q.x].r + v[q.y].r; z.i = v[q.x].i + v[q.y].i; break;
            case 's': z.r = v[q.x].r - v[q.y].r; z.i = v[q.x].i - v[q.y].i; break;
            case 'm': z = mul(v[q.x], v[q.y]); break;
            case 'n': z.r = -v[q.x].r; z.i = -v[q.x].i; break;
            case 'k': z.r = all(q.r) * v[q.x].r; z.i = all(q.r) * v[q.x].i; break;
        }
    }
}
static void inverse(int m, const int* piv, C* A, C* B) {
    for (int c = 0; c < m; c++) {
        C* R = A + piv[c] * m; C p = R[c]; V d = p.r * p.r + p.i * p.i; C q = {p.r / d, -p.i / d}; R[c] = {all(1), all(0)};
        for (int j = 0; j < m; j++) R[j] = mul(R[j], q);
        for (int i = 0; i < m; i++) if (i != piv[c]) { C* t = A + i * m; C f = t[c]; t[c] = {all(0), all(0)}; for (int j = 0; j < m; j++) { t[j].r -= f.r * R[j].r - f.i * R[j].i; t[j].i -= f.r * R[j].i + f.i * R[j].r; } }
    }
    for (int c = 0; c < m; c++) for (int j = 0; j < m; j++) B[c * m + piv[j]] = A[piv[c] * m + j];
}
static std::vector<C> mono;                                          // the monomials at the points, four together
struct Poly { double a[T], b[T]; };
static C value(const Poly& p, const C* mon) { C s = {all(0), all(0)}; for (int t = 0; t < T; t++) { s.r += all(p.a[t]) * mon[t].r - all(p.b[t]) * mon[t].i; s.i += all(p.a[t]) * mon[t].i + all(p.b[t]) * mon[t].r; } return s; }
static int below(int d) { return (d + 1) * (d + 2) * (d + 3) / 6; }
static void fourier(int d, const double* x, const double* y, Poly& P) {      // coefficients up to degree d of a function given at the points
    static int n2[7][7], q = 0; if (!q) for (int e = 0; e <= D; e++) for (int f = 0; e + f <= D; f++) n2[e][f] = q++;
    double A1[7], B1[7], A2[28], B2[28]; std::memset(&P, 0, sizeof P); const int terms = below(d);
    for (int i = 0; i < N; i++) {
        std::memset(A2, 0, sizeof A2); std::memset(B2, 0, sizeof B2);
        for (int j = 0; j < N; j++) {
            std::memset(A1, 0, sizeof A1); std::memset(B1, 0, sizeof B1);
            for (int k = 0; k < N; k++) { double a = x[(i * N + j) * N + k], b = y[(i * N + j) * N + k]; for (int e = 0; e <= d; e++) { double u = TC[e * k % N], v = TS[e * k % N]; A1[e] += a * u + b * v; B1[e] += b * u - a * v; } }
            for (int e = 0; e <= d; e++) for (int f = 0; e + f <= d; f++) { double u = TC[f * j % N], v = TS[f * j % N], a = A1[e], b = B1[e]; A2[n2[e][f]] += a * u + b * v; B2[n2[e][f]] += b * u - a * v; }
        }
        for (int t = 0; t < terms; t++) { double u = TC[E[t][0] * i % N], v = TS[E[t][0] * i % N], a = A2[n2[E[t][2]][E[t][1]]], b = B2[n2[E[t][2]][E[t][1]]]; P.a[t] += a * u + b * v; P.b[t] += b * u - a * v; }
    }
    for (int t = 0; t < terms; t++) P.a[t] /= pts, P.b[t] /= pts;
}
struct Follow {                                                      // Newton steps of one system at four points
    const Prog& P; int m; std::vector<C> v, A, B, r; std::vector<int> piv; std::vector<double> scale;
    explicit Follow(const Prog& p) : P(p), m(p.m), v(std::max(p.F.size(), p.J.size())), A(p.m * p.m), B(p.m * p.m), r(p.m), piv(p.m), scale(p.m, 1.0) {}
    void jac(const C* z, const C* par) { run(P.J, z, par, v.data()); for (int k = 0; k < m * m; k++) A[k] = P.jo[k] < 0 ? C{all(0), all(0)} : v[P.jo[k]]; }
    void pivots() {                                                  // the order of the pivots: the largest entry left in each column, first point
        std::vector<double> x(m * m), y(m * m); std::vector<char> used(m, 0); for (int k = 0; k < m * m; k++) x[k] = A[k].r[0], y[k] = A[k].i[0];
        for (int c = 0; c < m; c++) {
            int p = -1; double best = -1; for (int i = 0; i < m; i++) if (!used[i]) { double q = std::fabs(x[i * m + c]) + std::fabs(y[i * m + c]); if (q > best) best = q, p = i; }
            piv[c] = p; used[p] = 1; double a = x[p * m + c], b = y[p * m + c], d = a * a + b * b, s = a / d, t = -b / d;
            for (int i = 0; i < m; i++) if (!used[i]) { double e = x[i * m + c] * s - y[i * m + c] * t, g = x[i * m + c] * t + y[i * m + c] * s; for (int j = c; j < m; j++) { x[i * m + j] -= e * x[p * m + j] - g * y[p * m + j]; y[i * m + j] -= e * y[p * m + j] + g * x[p * m + j]; } }
        }
    }
    double step(C* z, const C* par) {
        run(P.F, z, par, v.data()); double big = 0; for (int i = 0; i < m; i++) { C d = {all(0), all(0)}; for (int j = 0; j < m; j++) { const C &x = B[i * m + j], &y = v[P.fo[j]]; d.r += x.r * y.r - x.i * y.i; d.i += x.r * y.i + x.i * y.r; } r[i] = d; }
        for (int i = 0; i < m; i++) { z[i].r -= r[i].r; z[i].i -= r[i].i; double q = std::max(top(r[i].r), top(r[i].i)) / scale[i]; if (!(q <= big)) big = q; } return big;
    }
    void root(C* z, const C* par) { for (int t = 0; t < 12; t++) { jac(z, par); inverse(m, piv.data(), A.data(), B.data()); double last = 1e300; for (int k = 0; k < 60; k++) { double q = step(z, par); if (q < 0x1p-54 || (last < 1e-11 && !(q < .5 * last))) return; if (last < 1e299 && !(q < .2 * last)) break; last = q; } } }
    void centre(C* z, const C* par) {
        jac(z, par); pivots(); root(z, par); double g = 0; for (int i = 0; i < m; i++) scale[i] = std::max(std::fabs(z[i].r[0]), std::fabs(z[i].i[0])), g = std::max(g, scale[i]); for (double& q : scale) q = std::max(q, 1e-3 * g);
        jac(z, par); pivots();
    }
};
static void put(const Poly& p, int terms, std::vector<double>& out) { for (int t = 0; t < terms; t++) out.push_back(std::nearbyint(p.a[t] * 0x1p60)); for (int t = 0; t < terms; t++) out.push_back(std::nearbyint(p.b[t] * 0x1p60)); }
// the polynomials of the root given at the points (X, Y: m x pts) and the inverse along them; par = parameters at the points
template <class Par> static void fit(const Prog& P, Follow& W, const std::vector<double>& X, const std::vector<double>& Y, int dY, Par par, std::vector<double>& out) {
    const int m = P.m; std::vector<Poly> cen(m); for (int i = 0; i < m; i++) { fourier(D, &X[size_t(i) * pts], &Y[size_t(i) * pts], cen[i]); put(cen[i], T, out); }
    std::vector<double> R(size_t(m * m) * pts), I(size_t(m * m) * pts); std::vector<C> z(m); C p[16];
    for (int g = 0; g < pts; g += 4) { const C* mon = &mono[size_t(g / 4) * T]; for (int i = 0; i < m; i++) z[i] = value(cen[i], mon); par(g, STEPS, p); W.jac(z.data(), p); inverse(m, W.piv.data(), W.A.data(), W.B.data()); for (int k = 0; k < m * m; k++) for (int l = 0; l < 4; l++) R[size_t(k) * pts + g + l] = W.B[k].r[l], I[size_t(k) * pts + g + l] = W.B[k].i[l]; }
    Poly q; for (int k = 0; k < m * m; k++) { fourier(dY, &R[size_t(k) * pts], &I[size_t(k) * pts], q); put(q, below(dY), out); }
}
int main(int argc, char** argv) {
    int n = 0; for (int d = 0; d <= D; d++) for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { E[n][0] = a; E[n][1] = b; E[n][2] = d - a - b; n++; }
    mono.resize(size_t(pts / 4) * T); for (int g = 0; g < pts; g += 4) for (int t = 0; t < T; t++) for (int l = 0; l < 4; l++) { int p = g + l, a = E[t][0] * (p / (N * N)) % N, b = E[t][1] * (p / N % N) % N, e = E[t][2] * (p % N) % N; double x = TC[a] * TC[b] - TS[a] * TS[b], y = TC[a] * TS[b] + TS[a] * TC[b]; C& q = mono[size_t(g / 4) * T + t]; q.r[l] = x * TC[e] - y * TS[e]; q.i[l] = x * TS[e] + y * TC[e]; }
    std::map<std::string, Prog> G; std::ifstream f(argv[1]); std::string w, name; int nF, nJ;
    while (f >> w >> name) {
        Prog& P = G[name]; f >> P.m >> nF >> nJ; std::vector<int> to[2]; std::vector<Ins>* list[2] = {&P.F, &P.J}; const int count[2] = {nF, nJ};
        auto readers = [](const Ins& q) { return q.o == 'f' || q.o == 'p' || q.o == 'c' ? 0 : q.o == 'n' || q.o == 'k' ? 1 : 2; };       // how many earlier lines a line uses
        for (int l = 0; l < 2; l++) {                                                                    // equal lines are kept once
            std::map<std::tuple<char, int, int, std::string, std::string>, int> seen;
            for (int k = 0; k < count[l]; k++) {
                Ins q{}; std::string a, b; f >> q.o;
                if (q.o == 'c') { f >> a >> b; q.r = strtod(a.c_str(), 0) * 0x1p-60; q.i = strtod(b.c_str(), 0) * 0x1p-60; } else if (q.o == 'k') { f >> a >> q.x; q.r = strtod(a.c_str(), 0); } else { f >> q.x; if (readers(q) == 2) f >> q.y; }
                if (readers(q) > 0) q.x = to[l][q.x];
                if (readers(q) > 1) q.y = to[l][q.y];
                auto it = seen.emplace(std::make_tuple(q.o, q.x, q.y, a, b), (int)list[l]->size()); to[l].push_back(it.first->second); if (it.second) list[l]->push_back(q);
            }
        }
        std::vector<int>* outs[2] = {&P.fo, &P.jo}; const int size[2] = {P.m, P.m * P.m};
        for (int l = 0; l < 2; l++) {                                                                    // the results, and only the lines that they need
            std::vector<Ins>& L = *list[l]; std::vector<int>& o = *outs[l]; std::vector<char> use(L.size(), 0); std::vector<int> now(L.size(), -1); std::vector<Ins> M; o.resize(size[l]);
            for (int& v : o) { f >> v; if (v >= 0) v = to[l][v], use[v] = 1; }
            for (size_t i = L.size(); i-- > 0;) if (use[i]) { if (readers(L[i]) > 0) use[L[i].x] = 1; if (readers(L[i]) > 1) use[L[i].y] = 1; }
            for (size_t i = 0; i < L.size(); i++) if (use[i]) { Ins q = L[i]; if (readers(q) > 0) q.x = now[q.x]; if (readers(q) > 1) q.y = now[q.y]; now[i] = (int)M.size(); M.push_back(q); }
            for (int& v : o) if (v >= 0) v = now[v];
            L.swap(M);
        }
    }
    auto word = [&]() { std::string t; std::cin >> t; return strtod(t.c_str(), 0); };
    std::string first, second;
    while (std::cin >> first >> second) {
        if (!G.count(first) || !G.count(second)) { fprintf(stderr, "no system %s %s\n", first.c_str(), second.c_str()); return 2; }
        const Prog &P = G[first], &S = G[second]; double c[3], h[3]; for (double& x : c) x = word() * 0x1p-60; for (double& x : h) x = word() * 0x1p-60;
        std::vector<double> out; Follow W(P); C u[2], par[16]; for (C& x : u) { x.r = all(word()); x.i = all(word()); } int dU = (int)word(), K = (int)word();
        auto box = [&](int g, int s, C* p) { double q = double(s) / STEPS; const C* mon = &mono[size_t(g / 4) * T]; for (int k = 0; k < 3; k++) { p[k].r = all(c[k]) + all(q * h[k]) * mon[1 + k].r; p[k].i = all(q * h[k]) * mon[1 + k].i; } };
        for (int k = 0; k < 3; k++) par[k] = {all(c[k]), all(0)};
        W.centre(u, par); std::vector<C> path(size_t(pts / 4) * STEPS * 2); std::vector<double> X(2 * pts), Y(2 * pts);
        for (int g = 0; g < pts; g += 4) { C z[2] = {u[0], u[1]}; for (int s = 1; s <= STEPS; s++) { box(g, s, par); W.root(z, par); for (int i = 0; i < 2; i++) path[(size_t(g / 4) * STEPS + s - 1) * 2 + i] = z[i]; } for (int i = 0; i < 2; i++) for (int l = 0; l < 4; l++) X[size_t(i) * pts + g + l] = z[i].r[l], Y[size_t(i) * pts + g + l] = z[i].i[l]; }
        fit(P, W, X, Y, dU, box, out);
        for (int j = 0; j < K; j++) {
            double e[10]; for (double& x : e) x = std::ldexp(1.0, (int)word() - 60); C z0[5]; for (C& x : z0) { x.r = all(word()); x.i = all(word()); } int dY = (int)word(); Follow Q(S); std::vector<double> X5(5 * pts), Y5(5 * pts);
            auto five = [&](int g, int s, C* p) { box(g, s, p); for (int i = 0; i < 2; i++) p[3 + i] = path[(size_t(g / 4) * STEPS + s - 1) * 2 + i]; for (int i = 0; i < 10; i++) p[5 + i] = {all(e[i]), all(0)}; };
            for (int k = 0; k < 3; k++) par[k] = {all(c[k]), all(0)};
            par[3] = u[0]; par[4] = u[1]; for (int i = 0; i < 10; i++) par[5 + i] = {all(e[i]), all(0)};
            Q.centre(z0, par);
            for (int g = 0; g < pts; g += 4) { C z[5]; for (int i = 0; i < 5; i++) z[i] = z0[i]; for (int s = 1; s <= STEPS; s++) { five(g, s, par); Q.root(z, par); } for (int i = 0; i < 5; i++) for (int l = 0; l < 4; l++) X5[size_t(i) * pts + g + l] = z[i].r[l], Y5[size_t(i) * pts + g + l] = z[i].i[l]; }
            fit(S, Q, X5, Y5, dY, five, out);
        }
        fwrite(out.data(), 8, out.size(), stdout); fflush(stdout);
    }
    return 0;
}
