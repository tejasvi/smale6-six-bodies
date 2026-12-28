// chart_numbers.cpp: the numbers of a certificate over a box: polynomials of degree 6 that follow ten unknowns, and a linear approximation of the inverse of the derivative.
// The equations are a short program in three parameters and ten unknowns. They are solved with Newton's method at the 7 x 7 x 7 Chebyshev points of the box; the polynomials are the least-squares
// fits over these points. Plain double operations in a fixed order (the fixed matrix of the fit in double-double), so every machine gives the same whole numbers.
//   chart_numbers PROGRAMS < REQUESTS
//   PROGRAMS: "K name count", then lines "op a b" (p parameter | u unknown | c constant, unit 2^-40 | + | - | *), then "R r0 .. r9"
//   a request: name pc0 pc1 pc2 h0 h1 h2 (unit 2^-40) SZ SY x0re x0im .. x9re x9im (unit 2^-12)      the answer: 10 x 84 pairs (unit 2^-SZ), 100 x 4 pairs (unit 2^-SY)
// c++ -O3 -std=c++17 -ffp-contract=off -o chart_numbers chart_numbers.cpp        (never with -ffast-math)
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
static const int N = 10, B = 16, NP = 343, NM = 84;
struct dd { double h, l; };
static inline dd two(double a, double b) { double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline dd quick(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline dd prod(double a, double b) { double p = a * b, c = 134217729.0 * a, ah = c - (c - a), al = a - ah, d = 134217729.0 * b, bh = d - (d - b), bl = b - bh; return {p, ((ah * bh - p) + ah * bl + al * bh) + al * bl}; }
static inline dd operator+(dd a, dd b) { dd s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = quick(s.h, s.l); s.l += t.l; return quick(s.h, s.l); }
static inline dd operator-(dd a) { return {-a.h, -a.l}; }
static inline dd operator-(dd a, dd b) { return a + (-b); }
static inline dd operator*(dd a, dd b) { dd p = prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return quick(p.h, p.l); }
static inline dd operator/(dd a, dd b) { double q = a.h / b.h; dd r = a - b * dd{q, 0}; double q2 = r.h / b.h; r = r - b * dd{q2, 0}; double q3 = r.h / b.h; return quick(q, q2) + dd{q3, 0}; }
struct Op { char o; int a, b; double c; };
struct Prog { std::vector<Op> p; int r[N]; };
struct cx { double r, i; };
static inline cx mu(cx a, cx b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static double U[NP][3], FIT[NM][NP], LIN[3]; static std::vector<std::array<int, 3>> MO;
// cos(pi (2 k + 1) / 14), k = 0 .. 6
static const double CH[7] = {0.97492791218182360702, 0.78183148246802980871, 0.43388373911755812048, 0.0, -0.43388373911755812048, -0.78183148246802980871, -0.97492791218182360702};
static void fit_matrix() {
    for (int i = 0; i < NP; i++) U[i][0] = CH[i / 49], U[i][1] = CH[i / 7 % 7], U[i][2] = CH[i % 7];
    for (int d = 0; d <= 6; d++) for (int a = 0; a <= d; a++) for (int b = 0; b <= d - a; b++) MO.push_back({a, b, d - a - b});
    std::vector<std::vector<dd>> V(NM, std::vector<dd>(NP)), M(NM, std::vector<dd>(2 * NM, dd{0, 0}));
    for (int m = 0; m < NM; m++) for (int i = 0; i < NP; i++) { dd t = {1, 0}; for (int k = 0; k < 3; k++) for (int e = 0; e < MO[m][k]; e++) t = t * dd{U[i][k], 0}; V[m][i] = t; }
    for (int m = 0; m < NM; m++) { for (int n = 0; n < NM; n++) { dd s = {0, 0}; for (int i = 0; i < NP; i++) s = s + V[m][i] * V[n][i]; M[m][n] = s; } M[m][NM + m] = {1, 0}; }
    for (int c = 0; c < NM; c++) { int p = c; for (int i = c + 1; i < NM; i++) if (std::fabs(M[i][c].h) > std::fabs(M[p][c].h)) p = i; std::swap(M[p], M[c]); dd q = dd{1, 0} / M[c][c]; for (int j = 0; j < 2 * NM; j++) M[c][j] = M[c][j] * q; for (int i = 0; i < NM; i++) if (i != c) { dd f = M[i][c]; if (f.h == 0) continue; for (int j = c; j < 2 * NM; j++) M[i][j] = M[i][j] - f * M[c][j]; } }
    for (int m = 0; m < NM; m++) for (int i = 0; i < NP; i++) { dd s = {0, 0}; for (int n = 0; n < NM; n++) s = s + M[m][NM + n] * V[n][i]; FIT[m][i] = s.h; }
    for (int k = 0; k < 3; k++) { double s = 0; for (int i = 0; i < NP; i++) s += U[i][k] * U[i][k]; LIN[k] = s; }
}
typedef std::vector<double> V;
// values and slopes at B points side by side; w[node][0 = value, 1 + j = slope with respect to unknown j][re B, im B]
static void run(const Prog& P, const double* z, const double* p, V& w) {
    const int S = 2 * B, T = (N + 1) * S; if (w.size() < P.p.size() * T) w.resize(P.p.size() * T);
    for (size_t n = 0; n < P.p.size(); n++) {
        const Op& q = P.p[n]; double* x = &w[n * T]; const double *a = &w[(q.o == '+' || q.o == '-' || q.o == '*' ? q.a : 0) * (size_t)T], *b = &w[(q.o == '+' || q.o == '-' || q.o == '*' ? q.b : 0) * (size_t)T];
        if (q.o == 'p') { memset(x, 0, sizeof(double) * T); memcpy(x, p + q.a * B, sizeof(double) * B); }
        else if (q.o == 'u') { memset(x, 0, sizeof(double) * T); memcpy(x, z + q.a * S, sizeof(double) * S); for (int i = 0; i < B; i++) x[(1 + q.a) * S + i] = 1; }
        else if (q.o == 'c') { memset(x, 0, sizeof(double) * T); for (int i = 0; i < B; i++) x[i] = q.c; }
        else if (q.o == '+') for (int i = 0; i < T; i++) x[i] = a[i] + b[i];
        else if (q.o == '-') for (int i = 0; i < T; i++) x[i] = a[i] - b[i];
        else { const double *ai = a + B, *bi = b + B; for (int i = 0; i < B; i++) { double u = a[i] * b[i] - ai[i] * bi[i], v = a[i] * bi[i] + ai[i] * b[i]; x[i] = u; x[B + i] = v; }
            for (int j = 1; j <= N; j++) { const double *da = a + j * S, *db = b + j * S, *dai = da + B, *dbi = db + B; double *y = x + j * S, *yi = y + B; for (int i = 0; i < B; i++) { double u = (a[i] * db[i] - ai[i] * dbi[i]) + (da[i] * b[i] - dai[i] * bi[i]), v = (a[i] * dbi[i] + ai[i] * db[i]) + (da[i] * bi[i] + dai[i] * b[i]); y[i] = u; yi[i] = v; } } }
    }
}
static bool solve(cx* M, cx* R, int k) {
    for (int c = 0; c < N; c++) {
        int p = c; double best = -1; for (int i = c; i < N; i++) { double q = std::fabs(M[i * N + c].r) + std::fabs(M[i * N + c].i); if (q > best) best = q, p = i; }
        if (!(best > 0)) return false;
        if (p != c) { for (int j = 0; j < N; j++) std::swap(M[c * N + j], M[p * N + j]); for (int j = 0; j < k; j++) std::swap(R[c * k + j], R[p * k + j]); }
        double n = M[c * N + c].r * M[c * N + c].r + M[c * N + c].i * M[c * N + c].i; cx q = {M[c * N + c].r / n, -M[c * N + c].i / n};
        for (int i = c + 1; i < N; i++) { cx f = mu(M[i * N + c], q); for (int j = c + 1; j < N; j++) { cx t = mu(f, M[c * N + j]); M[i * N + j].r -= t.r; M[i * N + j].i -= t.i; } for (int j = 0; j < k; j++) { cx t = mu(f, R[c * k + j]); R[i * k + j].r -= t.r; R[i * k + j].i -= t.i; } }
        M[c * N + c] = q;
    }
    for (int c = N - 1; c >= 0; c--) for (int j = 0; j < k; j++) { cx s = R[c * k + j]; for (int l = c + 1; l < N; l++) { cx t = mu(M[c * N + l], R[l * k + j]); s.r -= t.r; s.i -= t.i; } R[c * k + j] = mu(s, M[c * N + c]); }
    return true;
}
static void put(std::string& o, double x) { char b[40]; long long v = (long long)std::nearbyint(x); int n = snprintf(b, sizeof b, "%lld ", v); o.append(b, n); }
static bool box(const Prog& P, const double* c, const double* h, int SZ, int SY, const double* x0, std::string& o) {
    V w, z(N * 2 * B), p(3 * B), zc; std::vector<cx> M(N * N), R(N), I(N * N); static double Z[N][2][NP], Y[N * N][2][NP]; const int S = 2 * B, T = (N + 1) * S;
    auto newton = [&]() { run(P, z.data(), p.data(), w); for (int i = 0; i < B; i++) { for (int r = 0; r < N; r++) { const double* x = &w[(size_t)P.r[r] * T]; R[r] = {x[i], x[B + i]}; for (int j = 0; j < N; j++) M[r * N + j] = {x[(1 + j) * S + i], x[(1 + j) * S + B + i]}; } if (!solve(M.data(), R.data(), 1)) return false; for (int j = 0; j < N; j++) z[j * S + i] -= R[j].r, z[j * S + B + i] -= R[j].i; } return true; };
    for (int j = 0; j < N; j++) for (int i = 0; i < B; i++) z[j * S + i] = x0[2 * j], z[j * S + B + i] = x0[2 * j + 1];
    for (int k = 0; k < 3; k++) for (int i = 0; i < B; i++) p[k * B + i] = c[k];
    for (int it = 0; it < 8; it++) if (!newton()) return false;
    zc = z;
    for (int b = 0; b < NP; b += B) {
        z = zc; V z1 = zc, z2;
        for (int s = 1; s <= 4; s++) {
            for (int k = 0; k < 3; k++) for (int i = 0; i < B; i++) { int q = b + i < NP ? b + i : NP - 1; p[k * B + i] = c[k] + (s / 4.0) * h[k] * U[q][k]; }
            if (s > 1) { z2 = z1; z1 = z; for (size_t i = 0; i < z.size(); i++) z[i] = 2.0 * z1[i] - z2[i]; }
            for (int it = 0; it < 3; it++) if (!newton()) return false;
        }
        for (int it = 0; it < 2; it++) if (!newton()) return false;
        run(P, z.data(), p.data(), w);
        for (int i = 0; i < B && b + i < NP; i++) {
            for (int r = 0; r < N; r++) { const double* x = &w[(size_t)P.r[r] * T]; for (int j = 0; j < N; j++) M[r * N + j] = {x[(1 + j) * S + i], x[(1 + j) * S + B + i]}, I[r * N + j] = {r == j ? 1.0 : 0.0, 0.0}; }
            if (!solve(M.data(), I.data(), N)) return false;
            for (int j = 0; j < N; j++) Z[j][0][b + i] = z[j * S + i], Z[j][1][b + i] = z[j * S + B + i];
            for (int j = 0; j < N * N; j++) Y[j][0][b + i] = I[j].r, Y[j][1][b + i] = I[j].i;
        }
    }
    double a = std::ldexp(1.0, SZ), e = std::ldexp(1.0, SY);
    for (int j = 0; j < N; j++) for (int m = 0; m < NM; m++) for (int q = 0; q < 2; q++) { double s = 0; for (int i = 0; i < NP; i++) s += FIT[m][i] * Z[j][q][i]; put(o, s * a); }
    for (int j = 0; j < N * N; j++) for (int m = 0; m < 4; m++) for (int q = 0; q < 2; q++) { double s = 0; if (!m) { for (int i = 0; i < NP; i++) s += Y[j][q][i]; s /= NP; } else { for (int i = 0; i < NP; i++) s += U[i][3 - m] * Y[j][q][i]; s /= LIN[3 - m]; } put(o, s * e); }
    return true;
}
int main(int argc, char** argv) {
    if (argc < 2) return 2;
    std::map<std::string, Prog> K; FILE* f = fopen(argv[1], "r"); if (!f) return 2; char nm[128], t[8]; int n; fit_matrix();
    while (fscanf(f, " K %127s %d", nm, &n) == 2) { Prog& P = K[nm]; for (int i = 0; i < n; i++) { char o; long long a, b; if (fscanf(f, " %c %lld %lld", &o, &a, &b) != 3) return 2; P.p.push_back({o, (int)a, (int)b, (double)a / 1099511627776.0}); } if (fscanf(f, " %7s", t) != 1) return 2; for (int& r : P.r) if (fscanf(f, "%d", &r) != 1) return 2; }
    fclose(f); std::ios::sync_with_stdio(false); std::string l, o;
    while (std::getline(std::cin, l)) {
        std::istringstream s(l); std::string id; long long v[6]; int SZ, SY, x; double c[3], h[3], x0[2 * N]; bool ok = bool(s >> id); for (auto& q : v) ok = ok && (s >> q); ok = ok && (s >> SZ >> SY); for (double& q : x0) { ok = ok && (s >> x); q = x / 4096.0; }
        for (int k = 0; k < 3; k++) c[k] = v[k] / 1099511627776.0, h[k] = v[3 + k] / 1099511627776.0;
        o.clear(); if (!ok || !K.count(id) || !box(K[id], c, h, SZ, SY, x0, o)) o = "NO"; std::cout << o << "\n" << std::flush;
    }
}
