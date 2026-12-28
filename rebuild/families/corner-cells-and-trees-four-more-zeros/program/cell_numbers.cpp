// cell_numbers.cpp (two grids): the centre and the approximate inverse of a certified cell, computed from its box and its root with double operations in a fixed order, so that every machine gives the same whole numbers.
// The system is a straight-line program over 3 parameters (variables 0 .. 2) and n unknowns (variables 3 .. n+2).  The box is pc + h u with u in [-1, 1]^3.
// Grid: the G x G x G points with coordinates cos((2 i + 1) pi / (2 G)), G = cd + 3 = 9 or 11.  In every grid point the zero of the system near the root is found by Newton steps.
// X = the polynomial of total degree cd that lies nearest to the zeros in the grid points (least squares); Y = the polynomial of total degree yd nearest to the inverse Jacobians there.
//   cell_numbers PROGRAMS < REQUESTS
//   PROGRAMS: "P name count 3 n", then count instructions "op a b c", then "O o0 .. o<n-1>"; instructions: v i (variable), c x y (x + i y), d x y z ((x + i y) / 2^z), a p q (sum), s p q (difference), m p q (product), n p (minus), k p x y (times x + i y)
//   a request (one line): name cd yd pc0 pc1 pc2 h0 h1 h2 x0re x0im .. (whole numbers, unit 2^-64)
//   the answer (one line): all coefficients of X (for each unknown the real parts, then the imaginary parts), then of Y (row by row), whole numbers, unit 2^-64
// c++ -O3 -std=c++17 -ffp-contract=off -o cell_numbers cell_numbers.cpp        (never with -ffast-math)
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
typedef __int128 i128;
static const int W = 27;      // W points are worked on together
// ---- sums of two doubles, for the grid polynomials and the long sums
struct dd { double h, l; };
static inline dd two(double a, double b) { double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline dd quick(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline dd prod(double a, double b) { double p = a * b, c = 134217729.0 * a, ah = c - (c - a), al = a - ah, d = 134217729.0 * b, bh = d - (d - b), bl = b - bh; return {p, ((ah * bh - p) + ah * bl + al * bh) + al * bl}; }
static inline dd add(dd a, dd b) { dd s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = quick(s.h, s.l); s.l += t.l; return quick(s.h, s.l); }
static inline dd mul(dd a, dd b) { dd p = prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return quick(p.h, p.l); }
static inline dd mul(dd a, double b) { dd p = prod(a.h, b); p.l += a.l * b; return quick(p.h, p.l); }
static const dd COS9[10] = {{1.0, 0.0}, {0x1.f838b8c811c17p-1, 0x1.682ec6bde69d5p-55}, {0x1.e11f642522d1cp-1, -0x1.94741676559d4p-55}, {0x1.bb67ae8584caap-1, 0x1.cec95d0b5c1e3p-55}, {0x1.8836fa2cf5039p-1, 0x1.913ad5051e83cp-56},
    {0x1.491b7523c161dp-1, -0x1.518a0c6797c16p-55}, {0.5, 0.0}, {0x1.5e3a8748a0bf5p-2, 0x1.7371a64afcbd6p-56}, {0x1.63a1a7e0b738ap-3, -0x1.744603e3937c7p-57}, {0.0, 0.0}};      // cos(k pi / 18)
static const dd COS11[12] = {{1.0, 0.0}, {0x1.fac9e043842efp-1, 0x1.bc277adc49143p-55}, {0x1.eb42a9bcd5057p-1, 0x1.87cd8cc247dc7p-56}, {0x1.d1bb48eee2c13p-1, 0x1.7cf05afa09ca7p-55}, {0x1.aeb8c8764f0bap-1, -0x1.5202f49e43cb7p-55}, {0x1.82f19bb3a28a1p-1, 0x1.124b5241e2d65p-56},
    {0x1.4f49e7f775887p-1, -0x1.5124b191f7dcdp-55}, {0x1.14cedf8bb580bp-1, 0x1.ec1e4bd5f0a6fp-56}, {0x1.a9628d9c712b6p-2, -0x1.60866dd41c94ep-57}, {0x1.207e7fd768dbfp-2, 0x1.ec17471546617p-56}, {0x1.2375f640f44dbp-3, -0x1.ce6a4e2770219p-59}, {0.0, 0.0}};      // cos(k pi / 22)
static dd cosine(int k, int G) { const dd* t = G == 9 ? COS9 : COS11; k %= 4 * G; if (k > 2 * G) k = 4 * G - k; if (k <= G) return t[k]; dd c = t[2 * G - k]; return {-c.h, -c.l}; }
typedef std::array<int, 3> Mono;
static std::vector<Mono> monos(int g) { std::vector<Mono> m; for (int d = 0; d <= g; d++) for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) m.push_back({a, b, d - a - b}); return m; }
// the matrix of the least squares fit: Chebyshev polynomials are orthogonal on the grid
struct Fit { int n; std::vector<double> p; };
static const Fit& fit(int g, int G) {
    const int NODES = G * G * G; static std::map<std::pair<int, int>, Fit> M; auto f = M.find({g, G}); if (f != M.end()) return f->second;
    long t[12][12] = {}; t[0][0] = 1; t[1][1] = 1; for (int i = 2; i <= g; i++) for (int a = 0; a <= i; a++) t[i][a] = (a ? 2 * t[i - 1][a - 1] : 0) - t[i - 2][a];
    std::vector<Mono> m = monos(g); Fit& F = M[{g, G}]; F.n = (int)m.size(); F.p.assign(F.n * NODES, 0.0); std::vector<dd> q(F.n * NODES, dd{0, 0}); dd part; { double r = 1.0 / G; dd e = prod(r, (double)G); part = quick(r, -(((e.h - 1.0) + e.l)) / G); }
    std::vector<std::array<dd, 11>> T(g + 1); for (int i = 0; i <= g; i++) for (int r = 0; r < G; r++) { T[i][r] = mul(cosine(i * (2 * r + 1), G), part); if (i) T[i][r] = {2 * T[i][r].h, 2 * T[i][r].l}; }
    for (const Mono& c : m) for (int r = 0; r < G; r++) for (int s = 0; s < G; s++) for (int u = 0; u < G; u++) {
        dd v = mul(mul(T[c[0]][r], T[c[1]][s]), T[c[2]][u]);
        for (int k = 0; k < F.n; k++) { const Mono& a = m[k]; if (a[0] > c[0] || a[1] > c[1] || a[2] > c[2]) continue; double w = (double)(t[c[0]][a[0]] * t[c[1]][a[1]] * t[c[2]][a[2]]); if (w != 0) { dd& z = q[k * NODES + (r * G + s) * G + u]; z = add(z, mul(v, w)); } }
    }
    for (size_t i = 0; i < q.size(); i++) F.p[i] = q[i].h; return F;
}
// ---- the program at W points at once: values and slopes with respect to the unknowns
struct Ins { char o; int x, y, z; };
struct Prog { std::vector<Ins> p; std::vector<int> out; int n; };
struct V { double a[W], b[W]; };
struct Work { std::vector<V> v; std::vector<V> g; std::vector<char> has; };
static inline void vmul(const V& x, const V& y, V& z) { for (int i = 0; i < W; i++) { double a = x.a[i] * y.a[i] - x.b[i] * y.b[i], b = x.a[i] * y.b[i] + x.b[i] * y.a[i]; z.a[i] = a; z.b[i] = b; } }
static inline void vadd(const V& x, const V& y, V& z) { for (int i = 0; i < W; i++) z.a[i] = x.a[i] + y.a[i], z.b[i] = x.b[i] + y.b[i]; }
static inline void vsub(const V& x, const V& y, V& z) { for (int i = 0; i < W; i++) z.a[i] = x.a[i] - y.a[i], z.b[i] = x.b[i] - y.b[i]; }
static inline void vneg(const V& x, V& z) { for (int i = 0; i < W; i++) z.a[i] = -x.a[i], z.b[i] = -x.b[i]; }
static inline void vscale(const V& x, double p, double q, V& z) { for (int i = 0; i < W; i++) { double a = x.a[i] * p - x.b[i] * q, b = x.a[i] * q + x.b[i] * p; z.a[i] = a; z.b[i] = b; } }
static void run(const Prog& P, const V* env, Work& w) {
    const int n = P.n, N = (int)P.p.size(); w.v.resize(N); w.g.resize((size_t)N * n); w.has.assign((size_t)N * n, 0);
    for (int r = 0; r < N; r++) {
        const Ins& t = P.p[r]; V& v = w.v[r]; V* g = &w.g[(size_t)r * n]; char* h = &w.has[(size_t)r * n]; const V *gx = nullptr, *gy = nullptr; const char *hx = nullptr, *hy = nullptr;
        if (t.o != 'v' && t.o != 'c' && t.o != 'd') gx = &w.g[(size_t)t.x * n], hx = &w.has[(size_t)t.x * n];
        if (t.o == 'a' || t.o == 's' || t.o == 'm') gy = &w.g[(size_t)t.y * n], hy = &w.has[(size_t)t.y * n];
        switch (t.o) {
            case 'v': v = env[t.x]; if (t.x >= 3) { h[t.x - 3] = 1; for (int i = 0; i < W; i++) g[t.x - 3].a[i] = 1, g[t.x - 3].b[i] = 0; } break;
            case 'c': for (int i = 0; i < W; i++) v.a[i] = t.x, v.b[i] = t.y; break;
            case 'd': for (int i = 0; i < W; i++) v.a[i] = std::ldexp((double)t.x, -t.z), v.b[i] = std::ldexp((double)t.y, -t.z); break;
            case 'a': vadd(w.v[t.x], w.v[t.y], v); for (int j = 0; j < n; j++) if (hx[j] && hy[j]) vadd(gx[j], gy[j], g[j]), h[j] = 1; else if (hx[j]) g[j] = gx[j], h[j] = 1; else if (hy[j]) g[j] = gy[j], h[j] = 1; break;
            case 's': vsub(w.v[t.x], w.v[t.y], v); for (int j = 0; j < n; j++) if (hx[j] && hy[j]) vsub(gx[j], gy[j], g[j]), h[j] = 1; else if (hx[j]) g[j] = gx[j], h[j] = 1; else if (hy[j]) vneg(gy[j], g[j]), h[j] = 1; break;
            case 'm': { vmul(w.v[t.x], w.v[t.y], v); V a, b; for (int j = 0; j < n; j++) { if (hx[j]) vmul(gx[j], w.v[t.y], a); if (hy[j]) vmul(w.v[t.x], gy[j], b); if (hx[j] && hy[j]) vadd(a, b, g[j]), h[j] = 1; else if (hx[j]) g[j] = a, h[j] = 1; else if (hy[j]) g[j] = b, h[j] = 1; } break; }
            case 'n': vneg(w.v[t.x], v); for (int j = 0; j < n; j++) if (hx[j]) vneg(gx[j], g[j]), h[j] = 1; break;
            case 'k': vscale(w.v[t.x], t.y, t.z, v); for (int j = 0; j < n; j++) if (hx[j]) vscale(gx[j], t.y, t.z, g[j]), h[j] = 1; break;
            default: fprintf(stderr, "unknown instruction %c\n", t.o); exit(4);
        }
    }
}
struct C { double a, b; };
static inline C operator*(C p, C q) { return {p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a}; }
static inline C operator-(C p, C q) { return {p.a - q.a, p.b - q.b}; }
static inline C inv(C p) { double n = p.a * p.a + p.b * p.b; return {p.a / n, -p.b / n}; }
// M (n rows, w columns): Gauss steps with the largest pivot; the right part becomes the solution
static void gauss(int n, int w, C* M) {
    for (int c = 0; c < n; c++) {
        int p = c; double best = -1; for (int i = c; i < n; i++) { double q = std::fabs(M[i * w + c].a) + std::fabs(M[i * w + c].b); if (q > best) best = q, p = i; }
        if (p != c) for (int j = c; j < w; j++) std::swap(M[c * w + j], M[p * w + j]);
        C q = inv(M[c * w + c]); for (int j = c + 1; j < w; j++) M[c * w + j] = M[c * w + j] * q;
        for (int i = c + 1; i < n; i++) { C f = M[i * w + c]; for (int j = c + 1; j < w; j++) M[i * w + j] = M[i * w + j] - f * M[c * w + j]; }
    }
    for (int c = n - 1; c > 0; c--) for (int i = 0; i < c; i++) { C f = M[i * w + c]; for (int j = n; j < w; j++) M[i * w + j] = M[i * w + j] - f * M[c * w + j]; }
}
// Newton steps for a list of points; stops for a point when its step is small, one more step then
static void newton(const Prog& P, int cnt, const double* pr, double* X, int its, double tol, C* Y) {      // pr: cnt x 3, X: cnt x 2n, Y: cnt x n x n or null
    const int n = P.n; static thread_local Work w; std::vector<V> env(n + 3); std::vector<C> M(n * 2 * n);
    for (int at = 0; at < cnt; at += W) {
        int m = std::min(W, cnt - at); char done[W] = {};
        for (int it = 0; ; it++) {
            for (int i = 0; i < W; i++) { int q = at + std::min(i, m - 1); for (int b = 0; b < 3; b++) env[b].a[i] = pr[3 * q + b], env[b].b[i] = 0; for (int j = 0; j < n; j++) env[3 + j].a[i] = X[2 * n * q + 2 * j], env[3 + j].b[i] = X[2 * n * q + 2 * j + 1]; }
            run(P, env.data(), w); bool all = true;
            if (it == its) break;
            for (int i = 0; i < m; i++) {
                if (done[i] > 1) continue; double* x = X + 2 * n * (at + i);
                for (int r = 0; r < n; r++) { int o = P.out[r]; for (int j = 0; j < n; j++) M[r * (n + 1) + j] = w.has[(size_t)o * n + j] ? C{w.g[(size_t)o * n + j].a[i], w.g[(size_t)o * n + j].b[i]} : C{0, 0}; M[r * (n + 1) + n] = {w.v[o].a[i], w.v[o].b[i]}; }
                gauss(n, n + 1, M.data()); double s = 1, e = 0;
                for (int j = 0; j < n; j++) { C d = M[j * (n + 1) + n]; x[2 * j] -= d.a; x[2 * j + 1] -= d.b; e = std::max(e, std::max(std::fabs(d.a), std::fabs(d.b))); s = std::max(s, std::max(std::fabs(x[2 * j]), std::fabs(x[2 * j + 1]))); }
                if (done[i]) done[i] = 2; else if (e <= tol * s) done[i] = 1; if (done[i] < 2) all = false;
            }
            if (all && it > 0) { its = std::min(its, it + 1); }
        }
        if (Y) for (int i = 0; i < m; i++) {
            for (int r = 0; r < n; r++) { int o = P.out[r]; for (int j = 0; j < n; j++) M[r * 2 * n + j] = w.has[(size_t)o * n + j] ? C{w.g[(size_t)o * n + j].a[i], w.g[(size_t)o * n + j].b[i]} : C{0, 0}, M[r * 2 * n + n + j] = {r == j ? 1.0 : 0.0, 0.0}; }
            gauss(n, 2 * n, M.data()); for (int r = 0; r < n; r++) for (int j = 0; j < n; j++) Y[(size_t)(at + i) * n * n + n * r + j] = M[r * 2 * n + n + j];
        }
    }
}
static i128 unit(double v) { return (i128)std::nearbyint(v * 18446744073709551616.0); }
static double back(i128 n) { return std::ldexp((double)n, -64); }
static void print(i128 v) { char s[48]; int k = 47; s[k] = 0; bool m = v < 0; unsigned __int128 u = m ? -(unsigned __int128)v : (unsigned __int128)v; if (!u) s[--k] = '0'; while (u) s[--k] = '0' + (int)(u % 10), u /= 10; if (m) s[--k] = '-'; fputs(s + k, stdout); }
static i128 whole(const char* s) { bool m = *s == '-'; if (m) s++; i128 v = 0; for (; *s; s++) v = v * 10 + (*s - '0'); return m ? -v : v; }
int main(int c, char** a) {
    if (c < 2) return 2; std::map<std::string, Prog> Q; { FILE* f = fopen(a[1], "r"); if (!f) return 3; char w[4096], nm[256]; int cnt, k, n; while (fscanf(f, " %3s", w) == 1) { if (strcmp(w, "P")) return 3; if (fscanf(f, "%255s %d %d %d", nm, &cnt, &k, &n) != 4 || k != 3) return 3; Prog& P = Q[nm]; P.n = n; for (int i = 0; i < cnt; i++) { Ins t; int x, y, z; if (fscanf(f, " %c %d %d %d", &t.o, &x, &y, &z) != 4) return 3; t.x = x; t.y = y; t.z = z; P.p.push_back(t); } if (fscanf(f, " %3s", w) != 1 || strcmp(w, "O")) return 3; for (int i = 0; i < n; i++) { int o; if (fscanf(f, "%d", &o) != 1) return 3; P.out.push_back(o); } } fclose(f); }
    char* line = nullptr; size_t cap = 0;
    while (getline(&line, &cap, stdin) > 0) {
        std::vector<char*> t; for (char* p = strtok(line, " \n"); p; p = strtok(nullptr, " \n")) t.push_back(p); if (t.empty()) continue; auto f = Q.find(t[0]); if (f == Q.end()) { puts("BAD name"); fflush(stdout); continue; }
        const Prog& P = f->second; const int n = P.n; if ((int)t.size() != 9 + 2 * n) { puts("BAD request"); fflush(stdout); continue; } int cd = atoi(t[1]), yd = atoi(t[2]), G = cd + 3, NODES = G * G * G; if (G != 9 && G != 11) { puts("BAD degree"); fflush(stdout); continue; } double pc[3], h[3];
        std::vector<double> U; for (int r = 0; r < G; r++) for (int s = 0; s < G; s++) for (int u = 0; u < G; u++) U.push_back(cosine(2 * r + 1, G).h), U.push_back(cosine(2 * s + 1, G).h), U.push_back(cosine(2 * u + 1, G).h);
        for (int b = 0; b < 3; b++) pc[b] = back(whole(t[3 + b])), h[b] = back(whole(t[6 + b]));
        std::vector<double> x(2 * n); for (int j = 0; j < 2 * n; j++) x[j] = back(whole(t[9 + j]));
        newton(P, 1, pc, x.data(), 12, 1e-13, nullptr);
        // 27 points with coordinates -9/10, 0, 9/10 in two steps, a quadratic polynomial through them as first guess for the grid
        double e[3] = {-0.9, 0.0, 0.9}; std::vector<double> pr(81), X27; for (int q = 0; q < 27; q++) X27.insert(X27.end(), x.begin(), x.end());
        for (double s : {0.5, 1.0}) { for (int q = 0; q < 27; q++) { int k[3] = {q / 9, q / 3 % 3, q % 3}; for (int b = 0; b < 3; b++) pr[3 * q + b] = pc[b] + h[b] * s * e[k[b]]; } newton(P, 27, pr.data(), X27.data(), 12, 1e-9, nullptr); }
        std::vector<double> PR(3 * NODES), Z((size_t)NODES * 2 * n);
        for (int q = 0; q < NODES; q++) {      // product of three quadratic interpolations
            double w[3][3]; for (int b = 0; b < 3; b++) { double u = U[3 * q + b]; PR[3 * q + b] = pc[b] + h[b] * u; double v = u / 0.9; w[b][0] = v * (v - 1) / 2; w[b][1] = 1 - v * v; w[b][2] = v * (v + 1) / 2; }
            for (int j = 0; j < 2 * n; j++) { double s = 0; for (int r = 0; r < 27; r++) s += w[0][r / 9] * w[1][r / 3 % 3] * w[2][r % 3] * X27[2 * n * r + j]; Z[(size_t)q * 2 * n + j] = s; }
        }
        std::vector<C> Y((size_t)NODES * n * n); newton(P, NODES, PR.data(), Z.data(), 10, 1e-11, Y.data());
        const Fit &A = fit(cd, G), &B = fit(yd, G); bool first = true; auto put = [&](double v) { if (!first) putchar(' '); first = false; print(unit(v)); };
        auto sum = [&](const double* p, auto get) { double s = 0, e2 = 0; for (int q = 0; q < NODES; q++) { double v = p[q] * get(q), y = s + v, d = y - s; e2 += (s - (y - d)) + (v - d); s = y; } return s + e2; };
        for (int j = 0; j < n; j++) for (int part = 0; part < 2; part++) for (int k = 0; k < A.n; k++) put(sum(&A.p[(size_t)k * NODES], [&](int q) { return Z[(size_t)q * 2 * n + 2 * j + part]; }));
        for (int j = 0; j < n * n; j++) for (int part = 0; part < 2; part++) for (int k = 0; k < B.n; k++) put(sum(&B.p[(size_t)k * NODES], [&](int q) { const C& y = Y[(size_t)q * n * n + j]; return part ? y.b : y.a; }));
        putchar('\n'); fflush(stdout);
    }
    return 0;
}
