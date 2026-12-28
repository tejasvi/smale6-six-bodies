// tube_numbers.cpp: the centre and the approximate inverse of a certified tube, computed from its box and its root with double (or double-double)
// operations in a fixed order, so that every machine gives the same whole numbers.
// The system is a straight-line program over three parameters and six unknowns. X = truncated power series (degree cd) of the solution through the root;
// Y = truncated series (degree yd) of the inverse of the Jacobian along X.
//   tube_numbers PROGRAMS [double] < REQUESTS
//   PROGRAMS: "P name count", then count instructions "op a b c", then "O o0 o1 o2 o3 o4 o5"
//   a request (one line): name cd yd pc0 pc1 pc2 h0 h1 h2 x0re x0im .. x5re x5im   (whole numbers, unit 2^-64)
//   the answer (one line): all coefficients of X (for each unknown the real parts, then the imaginary parts), then of Y (row by row), whole numbers, unit 2^-64
// c++ -O2 -std=c++17 -ffp-contract=off -o tube_numbers tube_numbers.cpp        (never with -ffast-math)
#include <algorithm>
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
typedef __int128 i128;

// ---- numbers: double, or the sum of two doubles (about 106 bits)
struct dd {
    double h, l;
    dd(double a = 0) : h(a), l(0) {}
    dd(double a, double b) : h(a), l(b) {}
};
static inline dd two(double a, double b) { double s = a + b, t = s - a; return dd(s, (a - (s - t)) + (b - t)); }
static inline dd quick(double a, double b) { double s = a + b; return dd(s, b - (s - a)); }
static inline dd prod(double a, double b) {
    double p = a * b, c = 134217729.0 * a, ah = c - (c - a), al = a - ah, d = 134217729.0 * b, bh = d - (d - b), bl = b - bh;
    return dd(p, ((ah * bh - p) + ah * bl + al * bh) + al * bl);
}
static inline dd operator+(dd a, dd b) { dd s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = quick(s.h, s.l); s.l += t.l; return quick(s.h, s.l); }
static inline dd operator-(dd a) { return dd(-a.h, -a.l); }
static inline dd operator-(dd a, dd b) { return a + (-b); }
static inline dd operator*(dd a, dd b) { dd p = prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return quick(p.h, p.l); }
static inline dd operator/(dd a, dd b) { double q = a.h / b.h; dd r = a - b * dd(q); double q2 = r.h / b.h; r = r - b * dd(q2); double q3 = r.h / b.h; return quick(q, q2) + dd(q3); }
static inline double high(double a) { return a; }
static inline double high(dd a) { return a.h; }
static i128 unit(double v) { return (i128)std::nearbyint(v * 18446744073709551616.0); }
static i128 unit(dd v) { return unit(v.h); }       // the nearest double
static double back(i128 n) { return std::ldexp((double)n, -64); }

// ---- polynomials in three variables up to a total degree
struct Basis { int g, n; std::vector<std::array<int, 3>> m; std::vector<int> I, J, T; int u[3]; };
static const Basis& basis(int g) {
    static std::map<int, Basis> M; auto f = M.find(g); if (f != M.end()) return f->second;
    Basis& B = M[g]; B.g = g; std::map<std::array<int, 3>, int> ix;
    for (int d = 0; d <= g; d++) for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { std::array<int, 3> k = {a, b, d - a - b}; ix[k] = (int)B.m.size(); B.m.push_back(k); }
    B.n = (int)B.m.size();
    for (int t = 0; t < 3; t++) { std::array<int, 3> k = {t == 0, t == 1, t == 2}; B.u[t] = g ? ix[k] : 0; }
    for (int i = 0; i < B.n; i++) for (int j = 0; j < B.n; j++) {
        auto a = B.m[i], b = B.m[j];
        if (a[0] + a[1] + a[2] + b[0] + b[1] + b[2] <= g) { std::array<int, 3> k = {a[0] + b[0], a[1] + b[1], a[2] + b[2]}; B.I.push_back(i); B.J.push_back(j); B.T.push_back(ix[k]); }
    }
    return B;
}
template <class R> struct S { std::vector<R> a, b; S(int n = 0) : a(n), b(n) {} };       // real parts, imaginary parts
template <class R> S<R> add(const S<R>& x, const S<R>& y) { S<R> z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] + y.a[i], z.b[i] = x.b[i] + y.b[i]; return z; }
template <class R> S<R> sub(const S<R>& x, const S<R>& y) { S<R> z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] - y.a[i], z.b[i] = x.b[i] - y.b[i]; return z; }
template <class R> S<R> scale(const S<R>& x, R p, R q) { S<R> z((int)x.a.size()); for (size_t i = 0; i < x.a.size(); i++) z.a[i] = x.a[i] * p - x.b[i] * q, z.b[i] = x.a[i] * q + x.b[i] * p; return z; }
template <class R> S<R> mul(const Basis& B, const S<R>& x, const S<R>& y) {
    S<R> z(B.n);
    for (size_t k = 0; k < B.I.size(); k++) { int i = B.I[k], j = B.J[k], t = B.T[k]; z.a[t] = z.a[t] + (x.a[i] * y.a[j] - x.b[i] * y.b[j]); z.b[t] = z.b[t] + (x.a[i] * y.b[j] + x.b[i] * y.a[j]); }
    return z;
}

// ---- the straight-line program: values, and slopes with respect to the unknowns (variables 3 to 8)
struct Ins { char o; int x, y, z; };
struct Prog { std::vector<Ins> p; int out[6]; };
template <class R> void run(const Prog& P, const Basis& B, const std::vector<S<R>>& env, bool jac, std::vector<S<R>>& F, std::vector<S<R>>& Jc) {
    size_t N = P.p.size(); std::vector<S<R>> V(N), PW(N); const R one(1.0), none(-1.0), nil(0.0);
    auto cst = [&](double a, double b) { S<R> s(B.n); s.a[0] = R(a); s.b[0] = R(b); return s; };
    for (size_t r = 0; r < N; r++) {
        const Ins& t = P.p[r];
        switch (t.o) {
            case 'v': V[r] = env[t.x]; break;
            case 'c': V[r] = cst(t.x, t.y); break;
            case 'a': V[r] = add(V[t.x], V[t.y]); break;
            case 's': V[r] = sub(V[t.x], V[t.y]); break;
            case 'm': V[r] = mul(B, V[t.x], V[t.y]); break;
            case 'n': V[r] = scale(V[t.x], none, nil); break;
            case 'k': V[r] = scale(V[t.x], R((double)t.y), R((double)t.z)); break;
            case 'p': { S<R> acc = V[t.x]; for (int i = 0; i < t.y - 2; i++) acc = mul(B, acc, V[t.x]); PW[r] = acc; V[r] = mul(B, acc, V[t.x]); break; }
            default: fprintf(stderr, "unknown instruction %c\n", t.o); exit(4);
        }
    }
    F.clear(); for (int i = 0; i < 6; i++) F.push_back(V[P.out[i]]);
    if (!jac) return;
    std::vector<std::vector<S<R>>> D(N, std::vector<S<R>>(6)); auto has = [](const S<R>& s) { return !s.a.empty(); };
    for (size_t r = 0; r < N; r++) {
        const Ins& t = P.p[r]; if (t.o == 'c') continue;
        for (int j = 0; j < 6; j++) {
            S<R>& d = D[r][j];
            switch (t.o) {
                case 'v': if (t.x - 3 == j) d = cst(1, 0); break;
                case 'a': case 's': { const S<R>&p = D[t.x][j], &q = D[t.y][j]; if (has(p) && has(q)) d = t.o == 'a' ? add(p, q) : sub(p, q); else if (has(p)) d = p; else if (has(q)) d = t.o == 'a' ? q : scale(q, none, nil); break; }
                case 'n': if (has(D[t.x][j])) d = scale(D[t.x][j], none, nil); break;
                case 'k': if (has(D[t.x][j])) d = scale(D[t.x][j], R((double)t.y), R((double)t.z)); break;
                case 'm': { bool p = has(D[t.x][j]), q = has(D[t.y][j]); if (q) d = mul(B, V[t.x], D[t.y][j]); if (p) { S<R> u = mul(B, D[t.x][j], V[t.y]); d = q ? add(d, u) : u; } break; }
                case 'p': if (has(D[t.x][j])) d = mul(B, scale(PW[r], R((double)t.y), nil), D[t.x][j]); break;
            }
        }
    }
    (void)one; Jc.clear(); for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) Jc.push_back(has(D[P.out[i]][j]) ? D[P.out[i]][j] : S<R>(B.n));
}

// ---- the inverse of a complex 6 x 6 matrix
template <class R> struct C { R a, b; C(R x = R(0.0), R y = R(0.0)) : a(x), b(y) {} };
template <class R> C<R> operator*(C<R> p, C<R> q) { return C<R>(p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a); }
template <class R> C<R> operator-(C<R> p, C<R> q) { return C<R>(p.a - q.a, p.b - q.b); }
template <class R> C<R> inv(C<R> p) { R n = p.a * p.a + p.b * p.b; return C<R>(p.a / n, (R(0.0) - p.b) / n); }
template <class R> void inverse(const std::vector<S<R>>& J, C<R> Y[6][6]) {
    C<R> M[6][12];
    for (int i = 0; i < 6; i++) for (int j = 0; j < 12; j++) M[i][j] = j < 6 ? C<R>(J[6 * i + j].a[0], J[6 * i + j].b[0]) : C<R>(R(j - 6 == i ? 1.0 : 0.0));
    for (int c = 0; c < 6; c++) {
        int p = c; double best = -1;
        for (int i = c; i < 6; i++) { double q = std::fabs(high(M[i][c].a)) + std::fabs(high(M[i][c].b)); if (q > best) best = q, p = i; }
        if (p != c) for (int j = 0; j < 12; j++) std::swap(M[c][j], M[p][j]);
        C<R> q = inv(M[c][c]); for (int j = 0; j < 12; j++) M[c][j] = M[c][j] * q;
        for (int i = 0; i < 6; i++) if (i != c) { C<R> f = M[i][c]; for (int j = 0; j < 12; j++) M[i][j] = M[i][j] - f * M[c][j]; }
    }
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) Y[i][j] = M[i][6 + j];
}

// ---- one tube
template <class R> std::vector<S<R>> params(const Basis& B, const double* pc, const double* h) { std::vector<S<R>> e; for (int t = 0; t < 3; t++) { S<R> s(B.n); s.a[0] = R(pc[t]); if (B.g) s.a[B.u[t]] = R(h[t]); e.push_back(s); } return e; }
template <class R> void tube(const Prog& P, int cd, int yd, const double* pc, const double* h, const double* x0, std::vector<i128>& out) {
    const Basis &B0 = basis(0), &B = basis(cd), &BY = basis(yd); std::vector<S<R>> F, J; C<R> Y0[6][6];
    std::vector<S<R>> e = params<R>(B0, pc, h);
    for (int j = 0; j < 6; j++) { S<R> s(1); s.a[0] = R(x0[2 * j]); s.b[0] = R(x0[2 * j + 1]); e.push_back(s); }
    run(P, B0, e, true, F, J); inverse(J, Y0);
    e = params<R>(B, pc, h);
    for (int j = 0; j < 6; j++) { S<R> s(B.n); s.a[0] = R(x0[2 * j]); s.b[0] = R(x0[2 * j + 1]); e.push_back(s); }
    for (int it = 0; it < cd + 3; it++) {
        run(P, B, e, false, F, J);
        for (int i = 0; i < 6; i++) for (int k = 1; k < B.n; k++) {      // the constant terms stay: they are the root as it is stored
            C<R> d; for (int j = 0; j < 6; j++) { C<R> q = Y0[i][j] * C<R>(F[j].a[k], F[j].b[k]); d.a = d.a + q.a; d.b = d.b + q.b; }
            e[3 + i].a[k] = e[3 + i].a[k] - d.a; e[3 + i].b[k] = e[3 + i].b[k] - d.b;
        }
    }
    out.clear();
    for (int j = 0; j < 6; j++) { for (int k = 0; k < B.n; k++) out.push_back(unit(e[3 + j].a[k])); for (int k = 0; k < B.n; k++) out.push_back(unit(e[3 + j].b[k])); }
    std::vector<S<R>> f = params<R>(BY, pc, h);
    for (int j = 0; j < 6; j++) { S<R> s(BY.n); for (int k = 0; k < BY.n; k++) s.a[k] = e[3 + j].a[k], s.b[k] = e[3 + j].b[k]; f.push_back(s); }
    run(P, BY, f, true, F, J); inverse(J, Y0); std::vector<S<R>> Y;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { S<R> s(BY.n); s.a[0] = Y0[i][j].a; s.b[0] = Y0[i][j].b; Y.push_back(s); }
    for (int it = 0; it < 5; it++) {
        std::vector<S<R>> Z(36), N(36);
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { S<R> a(BY.n); for (int l = 0; l < 6; l++) a = add(a, mul(BY, J[6 * i + l], Y[6 * l + j])); a = scale(a, R(-1.0), R(0.0)); if (i == j) a.a[0] = a.a[0] + R(2.0); Z[6 * i + j] = a; }
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) { S<R> a(BY.n); for (int l = 0; l < 6; l++) a = add(a, mul(BY, Y[6 * i + l], Z[6 * l + j])); N[6 * i + j] = a; }
        Y = N;
    }
    for (int q = 0; q < 36; q++) { for (int k = 0; k < BY.n; k++) out.push_back(unit(Y[q].a[k])); for (int k = 0; k < BY.n; k++) out.push_back(unit(Y[q].b[k])); }
}
static i128 num(const std::string& s) { i128 v = 0; size_t i = s[0] == '-'; for (; i < s.size(); i++) v = v * 10 + (s[i] - '0'); return s[0] == '-' ? -v : v; }
static void put(std::string& o, i128 v) { if (v < 0) { o += '-'; v = -v; } char b[48]; int n = 0; do { b[n++] = (char)('0' + (int)(v % 10)); v /= 10; } while (v); while (n) o += b[--n]; }
int main(int c, char** v) {
    if (c < 2) return 2;
    std::map<std::string, Prog> M; FILE* f = fopen(v[1], "r"); if (!f) return 2;
    char t[64], n[128]; int k;
    while (fscanf(f, " %63s", t) == 1) {
        if (fscanf(f, "%127s %d", n, &k) != 2) return 2;
        Prog& P = M[n];
        for (int i = 0; i < k; i++) { Ins q; if (fscanf(f, " %c %d %d %d", &q.o, &q.x, &q.y, &q.z) != 4) return 2; P.p.push_back(q); }
        if (fscanf(f, " O %d %d %d %d %d %d", P.out, P.out + 1, P.out + 2, P.out + 3, P.out + 4, P.out + 5) != 6) return 2;
    }
    fclose(f); bool plain = c > 2 && !strcmp(v[2], "double"); std::ios::sync_with_stdio(false); std::string l; std::vector<i128> out;
    while (std::getline(std::cin, l)) {
        std::istringstream s(l); std::string m, w; int cd = 0, yd = 0; double pc[3], h[3], x[12]; s >> m >> cd >> yd;
        for (double& q : pc) { s >> w; q = back(num(w)); }
        for (double& q : h) { s >> w; q = back(num(w)); }
        for (double& q : x) { s >> w; q = back(num(w)); }
        if (!s || !M.count(m)) { std::cout << "BAD REQUEST\n" << std::flush; continue; }
        if (plain) tube<double>(M[m], cd, yd, pc, h, x, out); else tube<dd>(M[m], cd, yd, pc, h, x, out);
        std::string o; for (size_t i = 0; i < out.size(); i++) { if (i) o += ' '; put(o, out[i]); }
        o += '\n'; std::cout << o << std::flush;
    }
    return 0;
}
