// ring.cpp: for a small box in three parameters, the numbers of one record of a leaf:
//   the root of a system of m equations as polynomials of degree 4 (cut to 52 leading bits), the inverse of its Jacobian along them (degree 3, 32 bits),
//   the K member roots of w^K = u_0 + u_1 w + .. + u_{K-1} w^(K-1) and the means of groups of them (degree 4, 52 bits), and the key polynomials (whole numbers).
// The coefficients are Fourier sums over 12^3 points of the torus |z_1| = |z_2| = |z_3| = 1 (parameter i = c_i + h_i z_i), unit 2^-60.
// First part: only + - * / on doubles, each rounded by itself, in a fixed order (no fused steps, no library): every machine gives the same numbers. Second part: whole numbers.
//   ring PROGRAMS text < REQUESTS > five lines a record: members, means, root, inverse, keys;    ring PROGRAMS raw: the numbers of the first part as doubles;    both: first raw, then text
// PROGRAMS: for each system   P name m nF nJ nK nO,  then nF lines of the equations, nJ lines of the Jacobian and nK lines of the keys (f i unknown, p i parameter, c re im constant in units of 2^-60,
//           a x y sum, s x y difference, m x y product, n x negative, k r x multiple; x, y = numbers of earlier lines), then the m rows, the m*m entries and the nO keys (numbers of lines, -1 = zero)
// REQUESTS: name  c0 c1 c2  h0 h1 h2  (units of 2^-60)  2m numbers (a rough root at the centre)  K  2K numbers (rough members)  G  and G lists of members, each: n i1 .. in;
//           with text also: m radii, G radii, n and n pairs (polynomial, bits dropped), n and n pairs (steps from the number before, change of the last kept bit)
// c++ -O3 -std=c++17 -ffp-contract=off -o ring ring.cpp        (-mavx2 makes it faster, the numbers stay the same)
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
typedef __int128 I;
typedef unsigned __int128 U;
struct C { V r, i; };
static inline V all(double x) { return V{x, x, x, x}; }
static inline C mul(const C& a, const C& b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline double top(const V& a) { double m = 0; for (int l = 0; l < 4; l++) { double x = std::fabs(a[l]); if (!(x <= m)) m = x; } return m; }
static inline bool none(const C& a) { for (int l = 0; l < 4; l++) if (a.r[l] != 0 || a.i[l] != 0) return false; return true; }
static const int N = 12, pts = N * N * N;
static int E[35][3], sum4[35][35];                                   // exponents, by degree; place of a product
static const double R3 = 0x1.bb67ae8584caap-1, TC[12] = {1, R3, .5, 0, -.5, -R3, -1, -R3, -.5, 0, .5, R3}, TS[12] = {0, .5, R3, 1, R3, .5, 0, -.5, -R3, -1, -R3, -.5};
struct Pair { int i, j, t; };
static std::vector<Pair> pairs4;
struct Ins { char o; int x, y; double r, i; I a, b; };
struct Prog { int m; std::vector<Ins> F, J, K; std::vector<int> fo, jo, ko; };
static I whole(const std::string& s) { I v = 0; for (char c : s) if (c != '-') v = v * 10 + (c - '0'); return s[0] == '-' ? -v : v; }
// ---- first part: doubles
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
struct Poly { double a[35], b[35]; };
static void series(const std::vector<Ins>& P, const std::vector<Poly>& u, const Poly* par, std::vector<Poly>& v) {      // the same program on power series up to degree 4
    v.resize(P.size());
    for (size_t k = 0; k < P.size(); k++) {
        const Ins& q = P[k]; Poly& z = v[k]; const Poly *x = &v[0] + q.x, *y = &v[0] + q.y;
        switch (q.o) {
            case 'f': z = u[q.x]; break;
            case 'p': z = par[q.x]; break;
            case 'c': std::memset(&z, 0, sizeof z); z.a[0] = q.r; z.b[0] = q.i; break;
            case 'a': for (int t = 0; t < 35; t++) z.a[t] = x->a[t] + y->a[t], z.b[t] = x->b[t] + y->b[t]; break;
            case 's': for (int t = 0; t < 35; t++) z.a[t] = x->a[t] - y->a[t], z.b[t] = x->b[t] - y->b[t]; break;
            case 'm': std::memset(&z, 0, sizeof z); for (const Pair& p : pairs4) { z.a[p.t] += x->a[p.i] * y->a[p.j] - x->b[p.i] * y->b[p.j]; z.b[p.t] += x->a[p.i] * y->b[p.j] + x->b[p.i] * y->a[p.j]; } break;
            case 'n': for (int t = 0; t < 35; t++) z.a[t] = -x->a[t], z.b[t] = -x->b[t]; break;
            case 'k': for (int t = 0; t < 35; t++) z.a[t] = q.r * x->a[t], z.b[t] = q.r * x->b[t]; break;
        }
    }
}
static void inverse(int m, const int* piv, C* A, C* B) {             // inverse of m x m matrices, the pivots in a given order
    for (int c = 0; c < m; c++) {
        C* R = A + piv[c] * m; C p = R[c]; V d = p.r * p.r + p.i * p.i; C q = {p.r / d, -p.i / d}; R[c] = {all(1), all(0)};
        for (int j = 0; j < m; j++) R[j] = mul(R[j], q);
        for (int i = 0; i < m; i++) if (i != piv[c]) {
            C* T = A + i * m; C f = T[c]; if (none(f)) continue;
            T[c] = {all(0), all(0)};
            for (int j = 0; j < m; j++) { T[j].r -= f.r * R[j].r - f.i * R[j].i; T[j].i -= f.r * R[j].i + f.i * R[j].r; }
        }
    }
    for (int c = 0; c < m; c++) for (int j = 0; j < m; j++) B[c * m + piv[j]] = A[piv[c] * m + j];
}
static int n4[5][5], n3[4][4];
static void fourier(const double* x, const double* y, Poly& P) {     // Fourier coefficients up to degree 4 of one function given at the points
    double A1[5], B1[5], A2[15], B2[15]; std::memset(&P, 0, sizeof P);
    for (int i = 0; i < N; i++) {
        std::memset(A2, 0, sizeof A2); std::memset(B2, 0, sizeof B2);
        for (int j = 0; j < N; j++) {
            std::memset(A1, 0, sizeof A1); std::memset(B1, 0, sizeof B1);
            for (int k = 0; k < N; k++) { double a = x[(i * N + j) * N + k], b = y[(i * N + j) * N + k]; for (int e = 0; e <= 4; e++) { double u = TC[e * k % N], v = TS[e * k % N]; A1[e] += a * u + b * v; B1[e] += b * u - a * v; } }
            for (int e = 0; e <= 4; e++) for (int f = 0; e + f <= 4; f++) { double u = TC[f * j % N], v = TS[f * j % N], a = A1[e], b = B1[e]; A2[n4[e][f]] += a * u + b * v; B2[n4[e][f]] += b * u - a * v; }
        }
        for (int t = 0; t < 35; t++) { double u = TC[E[t][0] * i % N], v = TS[E[t][0] * i % N], a = A2[n4[E[t][2]][E[t][1]]], b = B2[n4[E[t][2]][E[t][1]]]; P.a[t] += a * u + b * v; P.b[t] += b * u - a * v; }
    }
    for (int t = 0; t < 35; t++) P.a[t] /= pts, P.b[t] /= pts;
}
static void torus(int p, int l, int* i) { p += l; i[0] = p / (N * N); i[1] = p / N % N; i[2] = p % N; }
static void unitpowers(int g, C* mon) {                              // the monomials at the points g .. g + 3
    for (int t = 0; t < 35; t++) for (int l = 0; l < 4; l++) { int i[3]; torus(g, l, i); int a = E[t][0] * i[0] % N, b = E[t][1] * i[1] % N, e = E[t][2] * i[2] % N; double x = TC[a] * TC[b] - TS[a] * TS[b], y = TC[a] * TS[b] + TS[a] * TC[b]; mon[t].r[l] = x * TC[e] - y * TS[e]; mon[t].i[l] = x * TS[e] + y * TC[e]; }
}
static C value(const Poly& p, const C* mon) { C s = {all(0), all(0)}; for (int t = 0; t < 35; t++) { s.r += all(p.a[t]) * mon[t].r - all(p.b[t]) * mon[t].i; s.i += all(p.a[t]) * mon[t].i + all(p.b[t]) * mon[t].r; } return s; }
struct Record { std::vector<double> x; std::vector<int> at, terms, bits; };                                        // all numbers in units of 2^-60, polynomial by polynomial
static void keep(Record& R, const double* a, const double* b, int terms, int bits) {
    R.at.push_back((int)R.x.size()); R.terms.push_back(terms); R.bits.push_back(bits); double m = 0; size_t n = R.x.size();
    for (int t = 0; t < terms; t++) R.x.push_back(std::nearbyint(a[t] * 0x1p60));
    for (int t = 0; t < terms; t++) R.x.push_back(std::nearbyint(b[t] * 0x1p60));
    for (size_t k = n; k < R.x.size(); k++) m = std::max(m, std::fabs(R.x[k]));
    if (m < 1024) std::fill(R.x.begin() + n, R.x.end(), 0.0);        // rounding noise of an entry that is zero
}
static void numbers(const Prog& P, const double* c, const double* h, const std::vector<double>& start, int K, const std::vector<double>& w0, const std::vector<std::vector<int>>& lists, Record& out) {
    const int m = P.m, mm = m * m; std::vector<C> u(m), v(std::max(P.F.size(), P.J.size())), A(mm), B(mm), r(m), z(m); C par[3]; std::vector<int> piv(m);
    for (int i = 0; i < m; i++) u[i] = {all(start[2 * i]), all(start[2 * i + 1])};
    auto jac = [&](const C* z) { run(P.J, z, par, v.data()); for (int k = 0; k < mm; k++) A[k] = P.jo[k] < 0 ? C{all(0), all(0)} : v[P.jo[k]]; };
    auto pivots = [&]() {                                                                              // the order of the pivots: the largest entry left in each column
        std::vector<double> x(mm), y(mm); std::vector<char> used(m, 0); for (int k = 0; k < mm; k++) x[k] = A[k].r[0], y[k] = A[k].i[0];
        for (int c = 0; c < m; c++) {
            int p = -1; double best = -1; for (int i = 0; i < m; i++) if (!used[i]) { double q = std::fabs(x[i * m + c]) + std::fabs(y[i * m + c]); if (q > best) best = q, p = i; }
            piv[c] = p; used[p] = 1; double a = x[p * m + c], b = y[p * m + c], d = a * a + b * b, s = a / d, t = -b / d;
            for (int i = 0; i < m; i++) if (!used[i]) { double e = x[i * m + c] * s - y[i * m + c] * t, g = x[i * m + c] * t + y[i * m + c] * s; for (int j = c; j < m; j++) { x[i * m + j] -= e * x[p * m + j] - g * y[p * m + j]; y[i * m + j] -= e * y[p * m + j] + g * x[p * m + j]; } }
        } };
    std::vector<double> scale(m, 1.0);
    auto step = [&](C* z) {                                                                            // z - B F(z); the largest change
        run(P.F, z, par, v.data()); double big = 0; for (int i = 0; i < m; i++) { C d = {all(0), all(0)}; for (int j = 0; j < m; j++) { const C &x = B[i * m + j], &y = v[P.fo[j]]; d.r += x.r * y.r - x.i * y.i; d.i += x.r * y.i + x.i * y.r; } r[i] = d; }
        for (int i = 0; i < m; i++) { z[i].r -= r[i].r; z[i].i -= r[i].i; double q = std::max(top(r[i].r), top(r[i].i)) / scale[i]; if (!(q <= big)) big = q; } return big; };
    double first = 0;
    auto root = [&](C* z) {                                                                            // steps with the inverse at the start, a new one where they get slow
        for (int t = 0; t < 12; t++) { jac(z); inverse(m, piv.data(), A.data(), B.data()); double last = 1e300; for (int k = 0; k < 60; k++) { double q = step(z); if (t == 0 && k == 0) first = q; if (q < 0x1p-54 || (last < 1e-11 && !(q < .5 * last))) return true; if (last < 1e299 && !(q < .2 * last)) break; last = q; } } return false; };
    for (int k = 0; k < 3; k++) par[k] = {all(c[k]), all(0)};
    jac(u.data()); pivots(); root(u.data()); { double g = 0; for (int i = 0; i < m; i++) scale[i] = std::max(std::fabs(u[i].r[0]), std::fabs(u[i].i[0])), g = std::max(g, scale[i]); for (double& q : scale) q = std::max(q, 1e-3 * g); }
    jac(u.data()); pivots(); inverse(m, piv.data(), A.data(), B.data());
    std::vector<Poly> s(m), W; Poly ps[3]; std::memset(ps, 0, sizeof ps); for (int k = 0; k < 3; k++) ps[k].a[0] = c[k], ps[k].a[1 + k] = h[k];
    for (int i = 0; i < m; i++) { std::memset(&s[i], 0, sizeof s[i]); s[i].a[0] = u[i].r[0]; s[i].b[0] = u[i].i[0]; }
    for (int g = 1; g <= 4; g++) { series(P.F, s, ps, W); for (int i = 0; i < m; i++) for (int t = 1; t < 35; t++) { double p = 0, q = 0; for (int j = 0; j < m; j++) { double x = B[i * m + j].r[0], y = B[i * m + j].i[0], a = W[P.fo[j]].a[t], b = W[P.fo[j]].b[t]; p += x * a - y * b; q += x * b + y * a; } s[i].a[t] -= p; s[i].b[t] -= q; } }
    std::vector<double> X(size_t(m) * pts), Y(size_t(m) * pts); C mon[35];                             // the root at the points of the torus
    for (int g = 0; g < pts; g += 4) {
        unitpowers(g, mon); for (int i = 0; i < m; i++) z[i] = value(s[i], mon);
        for (int k = 0; k < 3; k++) { par[k].r = all(c[k]) + all(h[k]) * mon[1 + k].r; par[k].i = all(h[k]) * mon[1 + k].i; }
        bool ok = root(z.data());
        if (!ok || !(first < .05)) { z = u; for (int q = 1; q <= 16; q++) { double f = q / 16.0; for (int k = 0; k < 3; k++) { par[k].r = all(c[k]) + all(f * h[k]) * mon[1 + k].r; par[k].i = all(f * h[k]) * mon[1 + k].i; } ok = root(z.data()); } }      // along the ray where the series is too rough
        for (int i = 0; i < m; i++) for (int l = 0; l < 4; l++) X[size_t(i) * pts + g + l] = z[i].r[l], Y[size_t(i) * pts + g + l] = z[i].i[l];
    }
    std::vector<Poly> cen(m); for (int i = 0; i < m; i++) { fourier(&X[size_t(i) * pts], &Y[size_t(i) * pts], cen[i]); keep(out, cen[i].a, cen[i].b, 35, 52); }
    std::vector<double> a1(8 * mm), a2(20 * mm), a3(40 * mm, 0.0); std::vector<C> s1(4 * mm);          // the inverse of the Jacobian along the polynomials, its Fourier sums taken line by line
    for (int i = 0; i < N; i++) {
        std::fill(a2.begin(), a2.end(), 0.0);
        for (int j = 0; j < N; j++) {
            for (C& x : s1) x = {all(0), all(0)};
            for (int g = 0; g < N; g += 4) {
                unitpowers((i * N + j) * N + g, mon); for (int k = 0; k < 3; k++) { par[k].r = all(c[k]) + all(h[k]) * mon[1 + k].r; par[k].i = all(h[k]) * mon[1 + k].i; }
                for (int k = 0; k < m; k++) z[k] = value(cen[k], mon);
                jac(z.data()); inverse(m, piv.data(), A.data(), B.data());
                for (int e = 0; e <= 3; e++) { C q; for (int l = 0; l < 4; l++) { q.r[l] = TC[e * (g + l) % N]; q.i[l] = -TS[e * (g + l) % N]; } C* s = &s1[e * mm]; for (int k = 0; k < mm; k++) { s[k].r += B[k].r * q.r - B[k].i * q.i; s[k].i += B[k].r * q.i + B[k].i * q.r; } }
            }
            for (int e = 0; e <= 3; e++) for (int k = 0; k < mm; k++) { const C& s = s1[e * mm + k]; a1[2 * e * mm + k] = (s.r[0] + s.r[1]) + (s.r[2] + s.r[3]); a1[(2 * e + 1) * mm + k] = (s.i[0] + s.i[1]) + (s.i[2] + s.i[3]); }
            for (int e = 0; e <= 3; e++) for (int f = 0; e + f <= 3; f++) { double x = TC[f * j % N], y = -TS[f * j % N]; const double *a = &a1[2 * e * mm], *b = a + mm; double *p = &a2[2 * n3[e][f] * mm], *q = p + mm; for (int k = 0; k < mm; k++) { p[k] += a[k] * x - b[k] * y; q[k] += a[k] * y + b[k] * x; } }
        }
        for (int t = 0; t < 20; t++) { double x = TC[E[t][0] * i % N], y = -TS[E[t][0] * i % N]; const double *a = &a2[2 * n3[E[t][2]][E[t][1]] * mm], *b = a + mm; double *p = &a3[2 * t * mm], *q = p + mm; for (int k = 0; k < mm; k++) { p[k] += a[k] * x - b[k] * y; q[k] += a[k] * y + b[k] * x; } }
    }
    for (int k = 0; k < mm; k++) { double a[20], b[20]; for (int t = 0; t < 20; t++) a[t] = a3[2 * t * mm + k] / pts, b[t] = a3[(2 * t + 1) * mm + k] / pts; keep(out, a, b, 20, 32); }
    std::vector<double> Mr(size_t(K) * pts), Mi(size_t(K) * pts), sr, si, er(K), ei(K), nr, ni, cr(K), ci(K);           // the members, followed from the centre along the ray to each point in 20 steps
    auto solve = [&](const double* ur, const double* ui, std::vector<double>& x, std::vector<double>& y) {              // all K roots at once, from the values given
        for (int it = 0; it < 200; it++) { double big = 0; for (int k = 0; k < K; k++) {
                double pr = 1, pi = 0; for (int e = K - 1; e >= 0; e--) { double a = pr * x[k] - pi * y[k] - ur[e], b = pr * y[k] + pi * x[k] - ui[e]; pr = a; pi = b; }
                double dr = 1, di = 0; for (int e = 0; e < K; e++) if (e != k) { double p = x[k] - x[e], q = y[k] - y[e], a = dr * p - di * q, b = dr * q + di * p; dr = a; di = b; }
                double d = dr * dr + di * di, a = (pr * dr + pi * di) / d, b = (pi * dr - pr * di) / d; x[k] -= a; y[k] -= b; double g = (std::fabs(a) + std::fabs(b)) / (std::fabs(x[k]) + std::fabs(y[k])); if (!(g <= big)) big = g; }
            if (big < 0x1p-51) return; } };
    for (int k = 0; k < K; k++) cr[k] = w0[2 * k], ci[k] = w0[2 * k + 1], er[k] = cen[k].a[0], ei[k] = cen[k].b[0];
    solve(er.data(), ei.data(), cr, ci);
    for (int g = 0; g < pts; g += 4) {
        unitpowers(g, mon);
        for (int l = 0; l < 4; l++) {
            std::vector<double> dr(5 * K, 0.0), di(5 * K, 0.0); for (int k = 0; k < K; k++) for (int t = 0; t < 35; t++) { int d = E[t][0] + E[t][1] + E[t][2]; dr[5 * k + d] += cen[k].a[t] * mon[t].r[l] - cen[k].b[t] * mon[t].i[l]; di[5 * k + d] += cen[k].a[t] * mon[t].i[l] + cen[k].b[t] * mon[t].r[l]; }
            sr = cr; si = ci;
            for (int s = 1; s <= 20; s++) {
                double q = s / 20.0; for (int k = 0; k < K; k++) { double x = 0, y = 0; for (int d = 4; d >= 0; d--) x = x * q + dr[5 * k + d], y = y * q + di[5 * k + d]; er[k] = x; ei[k] = y; }
                nr = sr; ni = si; solve(er.data(), ei.data(), nr, ni); std::vector<char> used(K, 0);
                for (int k = 0; k < K; k++) { int b = -1; double f = 0; for (int e = 0; e < K; e++) if (!used[e]) { double x = nr[e] - sr[k], y = ni[e] - si[k], d = x * x + y * y; if (b < 0 || d < f) b = e, f = d; } used[b] = 1; er[k] = nr[b]; ei[k] = ni[b]; }
                sr = er; si = ei;
            }
            for (int k = 0; k < K; k++) Mr[size_t(k) * pts + g + l] = sr[k], Mi[size_t(k) * pts + g + l] = si[k];
        }
    }
    Poly q; for (int k = 0; k < K; k++) { fourier(&Mr[size_t(k) * pts], &Mi[size_t(k) * pts], q); keep(out, q.a, q.b, 35, 52); }
    for (const auto& l : lists) { std::vector<double> a(pts, 0.0), b(pts, 0.0); for (int i : l) for (int p = 0; p < pts; p++) a[p] += Mr[size_t(i) * pts + p], b[p] += Mi[size_t(i) * pts + p]; for (int p = 0; p < pts; p++) a[p] /= l.size(), b[p] /= l.size(); fourier(a.data(), b.data(), q); keep(out, q.a, q.b, 35, 52); }
}
// ---- second part: whole numbers. A model: real and imaginary coefficients, a bound of their sum, a radius
struct Big { uint64_t a, b, c; };                                    // 192 bits, two's complement
static inline void add(Big& s, const Big& x) { U t = (U)s.a + x.a; s.a = (uint64_t)t; t = (t >> 64) + s.b + x.b; s.b = (uint64_t)t; s.c += x.c + (uint64_t)(t >> 64); }
static inline Big minus(const Big& x) { Big r = {~x.a, ~x.b, ~x.c}; add(r, {1, 0, 0}); return r; }
static inline Big prod(U x, U y) { uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64), y0 = (uint64_t)y, y1 = (uint64_t)(y >> 64); U p = (U)x0 * y0, q = (U)x0 * y1, r = (U)x1 * y0, m = (p >> 64) + (uint64_t)q + (uint64_t)r; return {(uint64_t)p, (uint64_t)m, (uint64_t)((m >> 64) + (q >> 64) + (r >> 64)) + x1 * y1}; }
static inline void addprod(Big& s, I x, I y, bool neg) { Big p = prod(x < 0 ? -(U)x : (U)x, y < 0 ? -(U)y : (U)y); add(s, ((x < 0) != (y < 0)) != neg ? minus(p) : p); }
static inline I down(const Big& s) { return (I)(((U)((s.b >> 60) | (s.c << 4)) << 64) | ((s.a >> 60) | (s.b << 4))); }
static inline U up(Big s) { add(s, {(uint64_t(1) << 60) - 1, 0, 0}); return (U)down(s); }
struct Model { I a[35], b[35]; U L, e; };
static int full[35][35];                                             // place of a product among the exponents up to 8
static bool low[729]; static int lowat[729];
static void product(const Model& x, const Model& y, Model& z) {
    static thread_local Big p[729], q[729]; std::memset(p, 0, sizeof p); std::memset(q, 0, sizeof q);
    for (int i = 0; i < 35; i++) { if (!x.a[i] && !x.b[i]) continue; for (int j = 0; j < 35; j++) { int t = full[i][j]; if (y.a[j]) { addprod(p[t], x.a[i], y.a[j], false); addprod(q[t], x.b[i], y.a[j], false); } if (y.b[j]) { addprod(p[t], x.b[i], y.b[j], true); addprod(q[t], x.a[i], y.b[j], false); } } }
    Big kept = {0, 0, 0}, rest = {0, 0, 0}; Model r;
    for (int t = 0; t < 729; t++) for (const Big* s : {&p[t], &q[t]}) { if (low[t]) (s == &p[t] ? r.a : r.b)[lowat[t]] = down(*s); add(low[t] ? kept : rest, (s->c >> 63) ? minus(*s) : *s); }
    add(rest, prod(x.e, y.L + y.e)); add(rest, prod(y.e, x.L)); r.L = up(kept) + 70; r.e = up(rest) + 70; z = r;
}
static U size(I x) { return x < 0 ? -(U)x : (U)x; }
static void keyrun(const std::vector<Ins>& P, const std::vector<Model>& u, const std::vector<Model>& par, std::vector<Model>& v) {
    v.resize(P.size());
    for (size_t k = 0; k < P.size(); k++) {
        const Ins& q = P[k]; Model& z = v[k]; const Model *x = &v[0] + q.x, *y = &v[0] + q.y;
        switch (q.o) {
            case 'f': z = u[q.x]; break;
            case 'p': z = par[q.x]; break;
            case 'c': std::memset(&z, 0, sizeof z); z.a[0] = q.a; z.b[0] = q.b; z.L = size(q.a) + size(q.b); break;
            case 'a': for (int t = 0; t < 35; t++) z.a[t] = x->a[t] + y->a[t], z.b[t] = x->b[t] + y->b[t]; z.L = x->L + y->L; z.e = x->e + y->e; break;
            case 's': for (int t = 0; t < 35; t++) z.a[t] = x->a[t] - y->a[t], z.b[t] = x->b[t] - y->b[t]; z.L = x->L + y->L; z.e = x->e + y->e; break;
            case 'm': product(*x, *y, z); break;
            case 'n': for (int t = 0; t < 35; t++) z.a[t] = -x->a[t], z.b[t] = -x->b[t]; z.L = x->L; z.e = x->e; break;
            case 'k': for (int t = 0; t < 35; t++) z.a[t] = q.a * x->a[t], z.b[t] = q.a * x->b[t]; z.L = size(q.a) * x->L; z.e = size(q.a) * x->e; break;
        }
    }
}
// ---- text
static int order[35];                                                // the order of the coefficients in a packed number
static std::string line;
static void nat(const std::vector<uint64_t>& w) {
    size_t n = w.size(); while (n > 1 && !w[n - 1]) n--; char b[40];
    if (n == 1) { snprintf(b, sizeof b, "(nat_lit %llu)", (unsigned long long)w[0]); line += b; return; }
    line += "(nathex% \""; snprintf(b, sizeof b, "%llx", (unsigned long long)w[n - 1]); line += b; for (size_t k = n - 1; k-- > 0;) { snprintf(b, sizeof b, "%016llx", (unsigned long long)w[k]); line += b; } line += "\")";
}
static void nat(U x) { nat(std::vector<uint64_t>{(uint64_t)x, (uint64_t)(x >> 64)}); }
static int length(U x) { int n = 0; while (x) x >>= 1, n++; return n; }
static void packed(const I* co) {                                    // 35 whole numbers in one: width, count, then the numbers with an offset
    int c = 0; U m = 0; for (int t = 0; t < 35; t++) { I v = co[order[t]]; if (v) c = t + 1; if (size(v) > m) m = size(v); }
    int w = m ? length(m) + 1 : 1, n = length(c); std::vector<uint64_t> b((14 + n + w * c) / 64 + 3, 0); int at = 0;
    auto put = [&](U x, int k) { int i = at >> 6, s = at & 63; b[i] |= (uint64_t)x << s; U y = s ? x >> (64 - s) : x >> 64; b[i + 1] |= (uint64_t)y; if ((size_t)i + 2 < b.size()) b[i + 2] |= (uint64_t)(y >> 64); at += k; };
    put(w, 7); put(n, 7); put(c, n); for (int t = 0; t < c; t++) put((U)(co[order[t]] + ((I)1 << (w - 1))), w); nat(b);
}
static void pair(const I* a, const I* b) { line += '('; packed(a); line += ", "; packed(b); line += ')'; }
int main(int argc, char** argv) {
    int n = 0; for (int d = 0; d <= 4; d++) for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { E[n][0] = a; E[n][1] = b; E[n][2] = d - a - b; n++; }
    for (int i = 0; i < 35; i++) for (int j = 0; j < 35; j++) { full[i][j] = ((E[i][0] + E[j][0]) * 9 + E[i][1] + E[j][1]) * 9 + E[i][2] + E[j][2]; for (int t = 0; t < 35; t++) if (E[t][0] == E[i][0] + E[j][0] && E[t][1] == E[i][1] + E[j][1] && E[t][2] == E[i][2] + E[j][2]) pairs4.push_back({i, j, t}); }
    for (int t = 0; t < 35; t++) { int p = (E[t][0] * 9 + E[t][1]) * 9 + E[t][2]; low[p] = true; lowat[p] = t; }
    n = 0; for (int a = 0; a <= 4; a++) for (int b = 0; a + b <= 4; b++) for (int c = 0; a + b + c <= 4; c++, n++) for (int t = 0; t < 35; t++) if (E[t][0] == a && E[t][1] == b && E[t][2] == c) order[n] = t;
    n = 0; for (int e = 0; e <= 4; e++) for (int f = 0; e + f <= 4; f++) n4[e][f] = n++; n = 0; for (int e = 0; e <= 3; e++) for (int f = 0; e + f <= 3; f++) n3[e][f] = n++;
    std::map<std::string, Prog> G; std::ifstream f(argv[1]); std::string w, name; int nF, nJ, nK, nO; const std::string mode = argc > 2 ? argv[2] : "text";
    while (f >> w >> name) {
        Prog& P = G[name]; f >> P.m >> nF >> nJ >> nK >> nO; std::vector<int> to[3]; std::vector<Ins>* list[3] = {&P.F, &P.J, &P.K}; const int count[3] = {nF, nJ, nK};
        auto readers = [](const Ins& q) { return q.o == 'f' || q.o == 'p' || q.o == 'c' ? 0 : q.o == 'n' || q.o == 'k' ? 1 : 2; };       // how many earlier lines a line uses
        for (int l = 0; l < 3; l++) {                                                                    // equal lines are kept once
            std::map<std::tuple<char, int, int, std::string, std::string>, int> seen;
            for (int k = 0; k < count[l]; k++) {
                Ins q{}; std::string a, b; f >> q.o;
                if (q.o == 'c') { f >> a >> b; q.a = whole(a); q.b = whole(b); q.r = (double)q.a * 0x1p-60; q.i = (double)q.b * 0x1p-60; } else if (q.o == 'k') { f >> a >> q.x; q.a = whole(a); q.r = (double)q.a; } else { f >> q.x; if (readers(q) == 2) f >> q.y; }
                if (readers(q) > 0) q.x = to[l][q.x]; if (readers(q) > 1) q.y = to[l][q.y];
                auto it = seen.emplace(std::make_tuple(q.o, q.x, q.y, a, b), (int)list[l]->size()); to[l].push_back(it.first->second); if (it.second) list[l]->push_back(q);
            }
        }
        std::vector<int>* outs[3] = {&P.fo, &P.jo, &P.ko}; const int size[3] = {P.m, P.m * P.m, nO};
        for (int l = 0; l < 3; l++) {                                                                    // the results, and only the lines that they need
            std::vector<Ins>& L = *list[l]; std::vector<int>& o = *outs[l]; std::vector<char> use(L.size(), 0); std::vector<int> now(L.size(), -1); std::vector<Ins> M; o.resize(size[l]);
            for (int& v : o) { f >> v; if (v >= 0) v = to[l][v], use[v] = 1; }
            for (size_t i = L.size(); i-- > 0;) if (use[i]) { if (readers(L[i]) > 0) use[L[i].x] = 1; if (readers(L[i]) > 1) use[L[i].y] = 1; }
            for (size_t i = 0; i < L.size(); i++) if (use[i]) { Ins q = L[i]; if (readers(q) > 0) q.x = now[q.x]; if (readers(q) > 1) q.y = now[q.y]; now[i] = (int)M.size(); M.push_back(q); }
            for (int& v : o) if (v >= 0) v = now[v];
            L.swap(M);
        }
    }
    auto word = [&]() { std::string t; std::cin >> t; return t; };
    while (std::cin >> name) {
        if (!G.count(name)) { fprintf(stderr, "no system %s\n", name.c_str()); return 2; }
        const Prog& P = G[name]; const int m = P.m; I ci[3], hi[3]; double c[3], h[3]; for (int k = 0; k < 3; k++) ci[k] = whole(word()), c[k] = (double)ci[k] * 0x1p-60; for (int k = 0; k < 3; k++) hi[k] = whole(word()), h[k] = (double)hi[k] * 0x1p-60;
        std::vector<double> start(2 * m); for (double& x : start) x = strtod(word().c_str(), 0); int K = std::stoi(word()); std::vector<double> w0(2 * K); for (double& x : w0) x = strtod(word().c_str(), 0);
        std::vector<std::vector<int>> lists(std::stoi(word())); for (auto& l : lists) { l.resize(std::stoi(word())); for (int& i : l) i = std::stoi(word()); }
        Record R; numbers(P, c, h, start, K, w0, lists, R);
        if (mode != "text") { fwrite(R.x.data(), 8, R.x.size(), stdout); fflush(stdout); if (mode == "raw") continue; }
        const int Q = (int)R.at.size(), L = (int)lists.size(); std::vector<I> rad(m), disc(L); for (I& x : rad) x = whole(word()); for (I& x : disc) x = whole(word());
        std::vector<int> d(Q); for (int p = 0; p < Q; p++) { double g = 1; for (int t = 0; t < 2 * R.terms[p]; t++) g = std::max(g, std::fabs(R.x[R.at[p] + t])); int e; std::frexp(g, &e); d[p] = std::max(0, e - R.bits[p]); }
        for (int k = std::stoi(word()); k > 0; k--) { int p = std::stoi(word()); d[p] = std::stoi(word()); }
        std::vector<int64_t> y(R.x.size()); for (int p = 0; p < Q; p++) for (int t = 0; t < 2 * R.terms[p]; t++) y[R.at[p] + t] = (int64_t)std::floor(std::ldexp(R.x[R.at[p] + t], -d[p]));
        long at = -1; for (int k = std::stoi(word()); k > 0; k--) { at += std::stol(word()); y[at] += std::stoll(word()); }
        std::vector<Model> M(Q); for (int p = 0; p < Q; p++) { Model& z = M[p]; std::memset(&z, 0, sizeof z); for (int t = 0; t < R.terms[p]; t++) { z.a[t] = (I)y[R.at[p] + t] * ((I)1 << d[p]); z.b[t] = (I)y[R.at[p] + R.terms[p] + t] * ((I)1 << d[p]); z.L += size(z.a[t]) + size(z.b[t]); } }
        const Model *cen = &M[0], *inv = cen + m, *mem = inv + m * m, *mean = mem + K;
        std::vector<Model> u(cen, cen + m), par(3), v; for (int i = 0; i < m; i++) u[i].e = (U)rad[i]; for (int k = 0; k < 3; k++) { std::memset(&par[k], 0, sizeof par[k]); par[k].a[0] = ci[k]; par[k].a[1 + k] = hi[k]; par[k].L = size(ci[k]) + size(hi[k]); }
        for (int k = 0; k < K; k++) par.push_back(mem[k]); for (int k = 0; k < L; k++) par.push_back(mean[k]); for (int k = 0; k < L; k++) { par.push_back(mean[k]); par.back().e = (U)disc[k]; }
        keyrun(P.K, u, par, v);
        auto list = [&](const Model* p, int n) { line += '['; for (int k = 0; k < n; k++) { if (k) line += ", "; pair(p[k].a, p[k].b); } line += ']'; };
        line.clear(); list(mem, K); line += '\n'; list(mean, L); line += '\n'; list(cen, m); line += "\n["; for (int i = 0; i < m; i++) { if (i) line += ", "; list(inv + i * m, m); } line += "]\n[";
        for (size_t k = 0; k < P.ko.size(); k++) { const Model& z = v[P.ko[k]]; if (k) line += ", "; line += '('; packed(z.a); line += ", "; packed(z.b); line += ", "; nat(z.L); line += ", "; nat(z.e); line += ')'; }
        line += "]\n"; fwrite(line.data(), 1, line.size(), stdout); fflush(stdout);
    }
    return 0;
}
