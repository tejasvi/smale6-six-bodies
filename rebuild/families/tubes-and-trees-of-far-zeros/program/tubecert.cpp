/* The range coder in this file writes its bytes in the steps of RangeEnc_ShiftLow of the LZMA SDK by Igor Pavlov, which is in the public domain (7-zip.org/sdk.html). */
// tubecert.cpp : Lean texts FARB1.C.* (certificates of large tubes) from small tables, and back.
//   tubecert enc < TEXT > RECORD      tubecert dec < RECORD > TEXT
// The long lists of a certificate (polynomials of the zero in the three box parameters, inverse matrix) are computed here from its short numbers with plain double arithmetic
// (only + - * / and square root, no library function, build with -ffp-contract=off), so every machine gets the same digits; the record holds the short numbers and the distances of the last digits.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
typedef __int128 I; typedef unsigned __int128 U;
[[noreturn]] static void die(const string& s) { cerr << "tubecert: " << s << "\n"; exit(3); }
struct C { double r, i; };
static inline C operator+(C a, C b) { return {a.r + b.r, a.i + b.i}; }
static inline C operator-(C a, C b) { return {a.r - b.r, a.i - b.i}; }
static inline C operator*(C a, C b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline C operator*(double a, C b) { return {a * b.r, a * b.i}; }
static inline C inv(C a) { double n = a.r * a.r + a.i * a.i; return {a.r / n, -a.i / n}; }
static inline double ab(C a) { return sqrt(a.r * a.r + a.i * a.i); }
struct Z3 { int v[3]; };
static Z3 za(Z3 a, Z3 b) { for (int k = 0; k < 3; k++) a.v[k] += b.v[k]; return a; }
static Z3 zs(Z3 a, Z3 b) { for (int k = 0; k < 3; k++) a.v[k] -= b.v[k]; return a; }
static Z3 zm(Z3 a, Z3 b) { for (int k = 0; k < 3; k++) a.v[k] = min(a.v[k], b.v[k]); return a; }
static const int PR[6][3] = {{0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {1, 2, 7}, {1, 3, 8}, {2, 3, 9}};
struct T { int sg, k, a, b; };
static const vector<T> RT[4] = {{{1, 0, 0, -1}, {1, 1, 1, -1}, {1, 2, 2, -1}, {1, 3, 3, -1}}, {{1, 0, 0, 4}, {1, 2, 2, 7}, {1, 3, 3, 8}, {-1, 1, 1, 4}, {-1, 2, 2, 5}, {-1, 3, 3, 6}},
    {{1, 0, 0, 5}, {1, 1, 1, 7}, {1, 3, 3, 9}, {-1, 1, 1, 4}, {-1, 2, 2, 5}, {-1, 3, 3, 6}}, {{1, 0, 0, 6}, {1, 1, 1, 8}, {1, 2, 2, 9}, {-1, 1, 1, 4}, {-1, 2, 2, 5}, {-1, 3, 3, 6}}};
static double ip(double x, int n) { if (n < 0) return 1.0 / ip(x, -n); double r = 1; while (n) { if (n & 1) r *= x; x *= x; n >>= 1; } return r; }

struct Cert {
    string name; vector<long long> G, E, kP; vector<I> rho, ucR, ucI, xA, xB, lam, rd, ell; int deg = 0; vector<vector<I>> up, ys;      // up: 20 lists of 84 digits, ys: 200 lists of 4 digits
};
struct Chart {
    struct P { Z3 a, b, c, d; C cP, cR; } p[6]; struct S { C c; Z3 e; int a, b; }; vector<S> s[4];
    Chart(const Cert& q, const C* uc) {
        Z3 E[10], G[3], Z = {{0, 0, 0}}; for (int j = 0; j < 10; j++) for (int k = 0; k < 3; k++) E[j].v[k] = (int)q.E[3 * j + k]; for (int j = 0; j < 3; j++) for (int k = 0; k < 3; k++) G[j].v[k] = (int)q.G[3 * j + k];
        for (int t = 0; t < 6; t++) {
            int i = PR[t][0], j = PR[t][1], r = PR[t][2]; Z3 nP = za(E[i], E[j]), m = zm(Z, nP), n; for (int k = 0; k < 3; k++) n.v[k] = 3 * E[r].v[k] + 2 * m.v[k]; Z3 M = zm(Z, n);
            p[t] = {zs(Z, m), zs(nP, m), zs(n, M), zs(Z, M), uc[i] * uc[j], uc[r] * uc[r] * uc[r]};
        }
        for (int w = 0; w < 4; w++) {
            for (const T& t : RT[w]) { Z3 e = t.k ? G[t.k - 1] : Z; double c = t.sg * (t.k ? (double)q.rho[t.k - 1] / 18446744073709551616.0 : 1.0); e = za(e, E[t.a]); C x = c * uc[t.a]; if (t.b >= 0) { e = za(e, E[t.b]); x = x * uc[t.b]; } s[w].push_back({x, e, t.a, t.b}); }
            Z3 mn = s[w][0].e; double sc = 0; for (auto& l : s[w]) { mn = zm(mn, l.e); sc = max(sc, ab(l.c)); } for (auto& l : s[w]) { l.c = {l.c.r / sc, l.c.i / sc}; l.e = zs(l.e, mn); }
        }
    }
    static double X(const double* x, const Z3& e) { return ip(x[0], e.v[0]) * ip(x[1], e.v[1]) * ip(x[2], e.v[2]); }
    void at(const double* x, const C* h, C* F, C J[10][10]) const {
        for (int i = 0; i < 10; i++) { F[i] = {0, 0}; for (int l = 0; l < 10; l++) J[i][l] = {0, 0}; }
        for (auto& l : s[0]) { C v = X(x, l.e) * l.c; F[0] = F[0] + v * h[l.a]; J[0][l.a] = J[0][l.a] + v; }
        for (int t = 0; t < 6; t++) {
            int i = PR[t][0], j = PR[t][1], r = PR[t][2]; double A = X(x, p[t].a), D = X(x, p[t].d); C B = X(x, p[t].b) * p[t].cP, R = X(x, p[t].c) * p[t].cR, O = B * (h[i] * h[j]); O.r += A; C Q = R * (h[r] * h[r]), QO = Q * O; F[1 + t] = QO * h[r] * O; F[1 + t].r -= D;
            C w = 2.0 * (QO * h[r]) * B; J[1 + t][i] = J[1 + t][i] + w * h[j]; J[1 + t][j] = J[1 + t][j] + w * h[i]; J[1 + t][r] = J[1 + t][r] + 3.0 * (QO * O);
        }
        for (int w = 1; w < 4; w++) for (auto& l : s[w]) { C v = X(x, l.e) * l.c; F[6 + w] = F[6 + w] + v * (h[l.a] * h[l.b]); J[6 + w][l.a] = J[6 + w][l.a] + v * h[l.b]; J[6 + w][l.b] = J[6 + w][l.b] + v * h[l.a]; }
    }
};
static bool solve(C A[10][10], C B[][10], int m) {                    // A x = b for m right sides (rows of B are the right sides), partial pivots
    int p[10]; for (int i = 0; i < 10; i++) p[i] = i;
    for (int c = 0; c < 10; c++) {
        int q = c; double best = -1; for (int i = c; i < 10; i++) { double v = A[p[i]][c].r * A[p[i]][c].r + A[p[i]][c].i * A[p[i]][c].i; if (v > best) best = v, q = i; } if (!(best > 0)) return false; swap(p[c], p[q]); C d = inv(A[p[c]][c]);
        for (int i = c + 1; i < 10; i++) { C f = A[p[i]][c] * d; if (f.r == 0 && f.i == 0) continue; for (int l = c + 1; l < 10; l++) A[p[i]][l] = A[p[i]][l] - f * A[p[c]][l]; for (int k = 0; k < m; k++) B[k][p[i]] = B[k][p[i]] - f * B[k][p[c]]; }
    }
    for (int k = 0; k < m; k++) { C x[10]; for (int c = 9; c >= 0; c--) { C v = B[k][p[c]]; for (int l = c + 1; l < 10; l++) v = v - A[p[c]][l] * x[l]; x[c] = v * inv(A[p[c]][c]); } for (int c = 0; c < 10; c++) B[k][c] = x[c]; }
    return true;
}
// ---- doubled precision (a number = sum of two doubles), only + - *, for the residual of the last step
struct D2 { double h, l; };
static inline D2 qs(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline D2 ts(double a, double b) { double s = a + b, v = s - a; return {s, (a - (s - v)) + (b - v)}; }
static inline D2 tp(double a, double b) { double p = a * b, c = 134217729.0 * a, x = c - (c - a), y = a - x, d = 134217729.0 * b, z = d - (d - b), w = b - z; return {p, ((x * z - p) + x * w + y * z) + y * w}; }
static inline D2 operator+(D2 a, D2 b) { D2 s = ts(a.h, b.h), t = ts(a.l, b.l); s.l += t.h; s = qs(s.h, s.l); s.l += t.l; return qs(s.h, s.l); }
static inline D2 operator-(D2 a) { return {-a.h, -a.l}; }
static inline D2 operator*(D2 a, D2 b) { D2 p = tp(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return qs(p.h, p.l); }
struct C2 { D2 r, i; };
static inline C2 up2(C a) { return {{a.r, 0}, {a.i, 0}}; }
static inline C2 operator+(C2 a, C2 b) { return {a.r + b.r, a.i + b.i}; }
static inline C2 operator*(C2 a, C2 b) { return {a.r * b.r + -(a.i * b.i), a.r * b.i + a.i * b.r}; }
static inline C2 operator*(D2 a, C2 b) { return {a * b.r, a * b.i}; }
static D2 ip2(D2 x, int n) { D2 r = {1, 0}; while (n) { if (n & 1) r = r * x; x = x * x; n >>= 1; } return r; }
struct Exact {                                                        // residuals of the ten equations in doubled precision (exponents of the chart are never negative)
    const Chart& c; C2 cP[6], cR[6]; vector<C2> s[4];
    Exact(const Chart& ch, const Cert& q, const C* uc) : c(ch) {
        for (int t = 0; t < 6; t++) { cP[t] = up2(uc[PR[t][0]]) * up2(uc[PR[t][1]]); C2 u = up2(uc[PR[t][2]]); cR[t] = u * u * u; }
        for (int w = 0; w < 4; w++) { double sc = 0; vector<C> d; for (const T& t : RT[w]) { C x = (t.sg * (t.k ? (double)q.rho[t.k - 1] / 18446744073709551616.0 : 1.0)) * uc[t.a]; if (t.b >= 0) x = x * uc[t.b]; sc = max(sc, ab(x)); } double f = 1.0 / sc; for (const T& t : RT[w]) { double k = t.sg * (t.k ? (double)q.rho[t.k - 1] / 18446744073709551616.0 : 1.0); C2 x = D2{k, 0} * up2(uc[t.a]); if (t.b >= 0) x = x * up2(uc[t.b]); s[w].push_back(D2{f, 0} * x); } }
    }
    static D2 X(const D2* x, const Z3& e) { return ip2(x[0], e.v[0]) * ip2(x[1], e.v[1]) * ip2(x[2], e.v[2]); }
    void at(const D2* x, const C* h, C* F) const {
        C2 g[10]; for (int j = 0; j < 10; j++) g[j] = up2(h[j]); C2 v = up2(C{0, 0}); for (size_t k = 0; k < s[0].size(); k++) v = v + X(x, c.s[0][k].e) * s[0][k] * g[c.s[0][k].a]; F[0] = {v.r.h, v.i.h};
        for (int t = 0; t < 6; t++) { C2 o = X(x, c.p[t].b) * cP[t] * (g[PR[t][0]] * g[PR[t][1]]); o.r = o.r + X(x, c.p[t].a); C2 r = g[PR[t][2]], y = X(x, c.p[t].c) * cR[t] * (r * r * r) * (o * o); y.r = y.r + -X(x, c.p[t].d); F[1 + t] = {y.r.h, y.i.h}; }
        for (int w = 1; w < 4; w++) { v = up2(C{0, 0}); for (size_t k = 0; k < s[w].size(); k++) v = v + X(x, c.s[w][k].e) * s[w][k] * (g[c.s[w][k].a] * g[c.s[w][k].b]); F[6 + w] = {v.r.h, v.i.h}; }
    }
};
// Chebyshev nodes cos(pi (2k+1) / 14) and cos(pi (2k+1) / 6)
static const double N7[7] = {0x1.f329c0558e969p-1, 0x1.904c37505de4bp-1, 0x1.bc4c04d71abc1p-2, 0, -0x1.bc4c04d71abc1p-2, -0x1.904c37505de4bp-1, -0x1.f329c0558e969p-1}, N3[3] = {0x1.bb67ae8584caap-1, 0, -0x1.bb67ae8584caap-1};
static vector<Z3> monos(int D) { vector<Z3> m; for (int g = 0; g <= D; g++) for (int a = 0; a <= g; a++) for (int b = 0; b <= g - a; b++) m.push_back({{a, b, g - a - b}}); return m; }
static vector<vector<double>> cheb(int D) { vector<vector<double>> t(D + 1, vector<double>(D + 1, 0)); t[0][0] = 1; if (D) t[1][1] = 1; for (int n = 2; n <= D; n++) for (int k = 0; k <= D; k++) t[n][k] = (k ? 2 * t[n - 1][k - 1] : 0) - t[n - 2][k]; return t; }
static vector<vector<double>> fit(int D, const double* nd, int n) {   // least squares on the product grid = the cut Chebyshev series, as polynomials: weight [monomial][node]
    auto M = monos(D); auto t = cheb(D); vector<vector<double>> v(D + 1, vector<double>(n)); for (int d = 0; d <= D; d++) for (int k = 0; k < n; k++) { double a = 0; for (int q = D; q >= 0; q--) a = a * nd[k] + t[d][q]; v[d][k] = a * (d ? 2.0 : 1.0) / n; }
    vector<vector<double>> W(M.size(), vector<double>(n * n * n, 0));
    for (size_t m = 0; m < M.size(); m++) for (auto& q : M) { double c = t[q.v[0]][M[m].v[0]] * t[q.v[1]][M[m].v[1]] * t[q.v[2]][M[m].v[2]]; if (c != 0) for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) for (int e = 0; e < n; e++) W[m][(a * n + b) * n + e] += c * (v[q.v[0]][a] * v[q.v[1]][b] * v[q.v[2]][e]); }
    return W;
}
static const auto M6 = monos(6); static const auto M1 = monos(1); static const auto P6 = fit(6, N7, 7); static const auto P1 = fit(1, N3, 3);
static void base(const Cert& q, vector<vector<double>>& up, vector<vector<double>>& ys) {
    const double S = 18446744073709551616.0; C uc[10]; double al[3], be[3]; for (int j = 0; j < 10; j++) uc[j] = {(double)q.ucR[j] / S, (double)q.ucI[j] / S}; for (int k = 0; k < 3; k++) al[k] = (double)q.xA[k] / S, be[k] = (double)q.xB[k] / S; Chart ch(q, uc); Exact ex(ch, q, uc);
    vector<vector<C>> Cc(10, vector<C>(84, C{0, 0}));
    for (int n = 0; n < 343; n++) {
        double t[3] = {N7[n / 49], N7[n / 7 % 7], N7[n % 7]}, x[3]; C h[10], pv[10], F[1][10], J[10][10]; for (auto& v : h) v = {1, 0};
        for (int k = 1; k <= 4; k++) {
            for (int a = 0; a < 3; a++) x[a] = al[a] + (k / 4.0) * be[a] * t[a]; C g[10]; for (int j = 0; j < 10; j++) g[j] = k == 1 ? h[j] : 2.0 * h[j] - pv[j]; double last = 1e9; bool ok = false;
            for (int it = 0; it < 14; it++) { ch.at(x, g, F[0], J); for (auto& v : F[0]) v = {-v.r, -v.i}; if (!solve(J, F, 1)) die("singular matrix " + q.name); double m = 0; for (int j = 0; j < 10; j++) { g[j] = g[j] + F[0][j]; m = max(m, max(fabs(F[0][j].r), fabs(F[0][j].i))); } if (m < 1e-12 && (m > last / 4 || m < 1e-15)) { ok = true; break; } last = m; if (it == 13 && m < 1e-9) ok = true; }
            if (!ok) die("no convergence " + q.name); for (int j = 0; j < 10; j++) pv[j] = h[j], h[j] = g[j];
        }
        { D2 y[3]; for (int a = 0; a < 3; a++) y[a] = D2{al[a], 0} + tp(be[a], t[a]); for (int k = 0; k < 2; k++) { ex.at(y, h, F[0]); C G[10]; ch.at(x, h, G, J); for (auto& v : F[0]) v = {-v.r, -v.i}; if (!solve(J, F, 1)) die("singular matrix " + q.name); for (int j = 0; j < 10; j++) h[j] = h[j] + F[0][j]; } }      // last steps with the residual in doubled precision
        for (int m = 0; m < 84; m++) for (int j = 0; j < 10; j++) Cc[j][m] = Cc[j][m] + P6[m][n] * h[j];
    }
    vector<vector<vector<C>>> Y(10, vector<vector<C>>(10, vector<C>(4, C{0, 0})));
    for (int n = 0; n < 27; n++) {
        double t[3] = {N3[n / 9], N3[n / 3 % 3], N3[n % 3]}, x[3]; for (int a = 0; a < 3; a++) x[a] = al[a] + be[a] * t[a]; C h[10], F[10], J[10][10], B[10][10]; for (int j = 0; j < 10; j++) { h[j] = {0, 0}; for (int m = 0; m < 84; m++) h[j] = h[j] + (ip(t[0], M6[m].v[0]) * ip(t[1], M6[m].v[1]) * ip(t[2], M6[m].v[2])) * Cc[j][m]; }
        ch.at(x, h, F, J); for (int a = 0; a < 10; a++) for (int b = 0; b < 10; b++) B[a][b] = {a == b ? 1.0 : 0.0, 0}; if (!solve(J, B, 10)) die("singular inverse " + q.name);
        for (int i = 0; i < 10; i++) for (int j = 0; j < 10; j++) for (int m = 0; m < 4; m++) Y[i][j][m] = Y[i][j][m] + P1[m][n] * B[j][i];
    }
    for (int j = 0; j < 10; j++) for (int p = 0; p < 2; p++) { vector<double> v; for (int m = 0; m < 84; m++) v.push_back(p ? Cc[j][m].i : Cc[j][m].r); up.push_back(v); }
    for (int i = 0; i < 10; i++) for (int j = 0; j < 10; j++) for (int p = 0; p < 2; p++) { vector<double> v; for (int m = 0; m < 4; m++) v.push_back(p ? Y[i][j][m].i : Y[i][j][m].r); ys.push_back(v); }
}
// ---- long numbers
static I fromD(double x, int sh, int& tz) {                           // x 2^sh to the nearest whole number; tz: number of zero bits at the end that a double of this size has
    tz = 0; if (x == 0) return 0; int e; double m = frexp(x, &e); long long k = (long long)(m * 9007199254740992.0); int s = e - 53 + sh; if (s >= 0) { tz = s; return (I)k << s; } if (s < -62) return 0; long long half = 1LL << (-s - 1); long long a = k < 0 ? -k : k; a = (a + half) >> (-s); return k < 0 ? -(I)a : (I)a;
}
static string dec(I v) { if (v == 0) return "0"; string s; U a = v < 0 ? -(U)v : (U)v; while (a) s += char('0' + (int)(a % 10)), a /= 10; if (v < 0) s += '-'; return string(s.rbegin(), s.rend()); }
static string big(const vector<I>& d, const vector<int>& w) {         // digits (size, sign) in lanes of w bits -> decimal text
    int bits = 0; for (int x : w) bits += x; vector<uint32_t> a(bits / 32 + 2, 0); int off = 0; for (size_t i = 0; i < d.size(); i++) { U v = d[i] < 0 ? ((U)(-d[i]) << 1) | 1 : (U)d[i] << 1; for (int b = 0; b < 128 && v; ) { int p = (off + b) / 32, s = (off + b) % 32, t = 32 - s; a[p] |= (uint32_t)((v & (((U)1 << t) - 1)) << s); v >>= t; b += t; } off += w[i]; }
    int n = a.size(); while (n && !a[n - 1]) n--; if (!n) return "0"; string s; while (n) { uint64_t r = 0; for (int i = n - 1; i >= 0; i--) { r = r << 32 | a[i]; a[i] = (uint32_t)(r / 1000000000u); r %= 1000000000u; } while (n && !a[n - 1]) n--; for (int k = 0; k < 9; k++) { s += char('0' + r % 10); r /= 10; } } while (s.size() > 1 && s.back() == '0') s.pop_back(); return string(s.rbegin(), s.rend());
}
static vector<I> unbig(const string& t, const vector<int>& w) {
    vector<uint32_t> a; for (size_t i = 0; i < t.size(); ) { size_t k = min<size_t>(9, t.size() - i); uint64_t c = strtoul(t.substr(i, k).c_str(), 0, 10), f = 1; for (size_t q = 0; q < k; q++) f *= 10; for (auto& x : a) { c += (uint64_t)x * f; x = (uint32_t)c; c >>= 32; } while (c) a.push_back((uint32_t)c), c >>= 32; i += k; }
    vector<I> d; size_t off = 0; for (int n : w) { U v = 0; for (int b = 0; b < n; ) { size_t p = (off + b) / 32; int s = (off + b) % 32, k = min(32 - s, n - b); U x = p < a.size() ? (a[p] >> s) : 0; if (k < 32) x &= ((U)1 << k) - 1; v |= x << b; b += k; } off += n; d.push_back(v & 1 ? -(I)(v >> 1) : (I)(v >> 1)); if ((v & 1) && !(v >> 1)) die("minus zero"); }
    for (size_t p = off / 32; p < a.size(); p++) if (p * 32 >= off ? a[p] : a[p] >> (off % 32)) die("number too long"); return d;
}
static const vector<int> W6 = [] { vector<int> w; for (auto& m : M6) w.push_back(m.v[0] + m.v[1] + m.v[2] <= 1 ? 96 : 80); return w; }(); static const vector<int> W1(4, 64);
// ---- record: adaptive binary range coder; a number = its length in bits (tree of adaptive choices in a context) and then its bits, the first two of them adaptive too
static string O, IN; static size_t at_ = 0; static uint64_t lo_ = 0; static uint32_t rg_ = 0xffffffffu, cd_ = 0; static uint8_t cache_ = 0; static uint64_t pend_ = 1; static bool enc_ = true;
static void shiftLow() { if ((uint32_t)lo_ < 0xff000000u || (lo_ >> 32)) { uint8_t t = cache_; do { O += char((uint8_t)(t + (uint8_t)(lo_ >> 32))); t = 0xff; } while (--pend_); cache_ = (uint8_t)(lo_ >> 24); } pend_++; lo_ = (uint64_t)((uint32_t)lo_ << 8); }
static uint8_t nextB() { if (at_ >= IN.size() + 8) die("record cut"); return at_ < IN.size() ? (uint8_t)IN[at_++] : (at_++, 0); }
struct Bit { uint16_t p = 1024, n = 0; };
static int code(Bit& b, int v) {                                      // one choice with an adaptive probability (11 bits)
    uint32_t m = (rg_ >> 11) * b.p; if (enc_) { if (!v) rg_ = m; else lo_ += m, rg_ -= m; } else { if (cd_ < m) rg_ = m, v = 0; else cd_ -= m, rg_ -= m, v = 1; }
    int k = b.n < 4 ? (b.n++, 2) : b.n < 20 ? (b.n++, 4) : 5; if (!v) b.p += (2048 - b.p) >> k; else b.p -= b.p >> k; if (b.p < 31) b.p = 31; if (b.p > 2017) b.p = 2017;
    while (rg_ < (1u << 24)) { rg_ <<= 8; if (enc_) shiftLow(); else cd_ = cd_ << 8 | nextB(); } return v;
}
static int raw(int v) { rg_ >>= 1; if (enc_) { if (v) lo_ += rg_; } else { if (cd_ >= rg_) cd_ -= rg_, v = 1; else v = 0; } while (rg_ < (1u << 24)) { rg_ <<= 8; if (enc_) shiftLow(); else cd_ = cd_ << 8 | nextB(); } return v; }
struct Ctx { Bit len[128], top[128][4]; };
static U codeU(Ctx& c, U v) {
    int n = 0; if (enc_) { U x = v; while (x) n++, x >>= 1; } int t = 1; for (int i = 6; i >= 0; i--) t = t * 2 + code(c.len[t], (n >> i) & 1); n = t - 128; if (n < 2) return n; U r = 1; int k = 1;
    for (int i = n - 2; i >= 0; i--) { int b = (int)((v >> i) & 1); if (n - 2 - i < 2) { b = code(c.top[n][k], b); k = k * 2 + b; if (k > 3) k = 3; } else b = raw(b); r = r * 2 + b; } return r;
}
static Ctx CX[64]; static int cx_ = 0;                                // 0: text and counts, 1: small numbers, 2: short long numbers, 3: radii, 8 ..: distances
static void pu(U v) { codeU(CX[cx_], v); }
static void ps(I v) { pu(v < 0 ? ((U)(-v) << 1) - 1 : (U)v << 1); }
static U gu() { return codeU(CX[cx_], 0); }
static I gs() { U v = gu(); return v & 1 ? -(I)((v + 1) >> 1) : (I)(v >> 1); }
static void startE() { enc_ = true; }
static void endE() { for (int i = 0; i < 5; i++) shiftLow(); }
static void startD() { enc_ = false; at_ = 1; for (int i = 0; i < 4; i++) cd_ = cd_ << 8 | nextB(); }
static Bit TX[256];
static char codeC(char c) { int t = 1, v = (uint8_t)c; for (int i = 7; i >= 0; i--) t = t * 2 + code(TX[t], (v >> i) & 1); return char(t - 256); }
static void pstr(const string& s) { pu(s.size()); for (char c : s) codeC(c); }
static string gstr() { size_t n = (size_t)gu(); string s; for (size_t i = 0; i < n; i++) s += codeC(0); return s; }
static double absd(double x, double y) { return sqrt(x * x + y * y); }
static vector<I> lams(const Cert& q) {
    const double S = 18446744073709551616.0; vector<I> L; for (int w = 0; w < 4; w++) { double mx = 0; for (const T& t : RT[w]) { C c = {1, 0}; if (t.k) c = {(double)q.rho[t.k - 1] / S, 0}; c = c * C{(double)q.ucR[t.a] / S, (double)q.ucI[t.a] / S}; if (t.b >= 0) c = c * C{(double)q.ucR[t.b] / S, (double)q.ucI[t.b] / S}; mx = max(mx, absd(c.r, c.i)); } int z; L.push_back(fromD(1.0 / mx, 64, z)); } return L;
}
static void deltas(const vector<vector<double>>& b, vector<vector<I>>& v, int sh, bool enc) {
    for (size_t a = 0; a < b.size(); a++) for (size_t m = 0; m < b[a].size(); m++) {
        int z; I g = fromD(b[a][m], sh, z); const Z3& q = b[a].size() == 84 ? M6[m] : M1[m]; cx_ = b[a].size() == 84 ? 8 + (q.v[0] + q.v[1] + q.v[2]) * 7 + min(6, z / 2) : 57 + (m ? 1 : 0); I u = (I)1 << z;      // context: degree of the term and size of its last place
        if (enc) { I d = v[a][m] - g; if (d % u == 0) { d /= u; pu(d < 0 ? (U)(-d) * 2 : d > 0 ? (U)d * 2 + 1 : 1); } else { pu(0); cx_ = 4; ps(d); } }
        else { U c = gu(); if (c == 0) { cx_ = 4; v[a][m] = g + gs(); } else v[a][m] = g + (c & 1 ? (I)(c >> 1) : -(I)(c >> 1)) * u; }
    } cx_ = 0;
}
static string lst(const vector<I>& v) { string s = "["; for (size_t i = 0; i < v.size(); i++) { if (i) s += ", "; s += dec(v[i]); } return s + "]"; }
static string lst(const vector<long long>& v) { vector<I> w(v.begin(), v.end()); return lst(w); }
static string text(const string& mod, const string& head, vector<Cert>& L, int nl) {     // nl: 1 = nat_lit before the long numbers, 2 = axiom lines at the end, 4 = the check proved directly
    string o = head; const char* p = nl & 1 ? "nat_lit " : ""; for (auto& c : L) {
        o += "noncomputable def " + c.name + " : NKDSharp.V2.NKCert2 where\n  G := " + lst(c.G) + "\n  E := " + lst(c.E) + "\n  rhoC := " + lst(c.rho) + "\n  ucR := " + lst(c.ucR) + "\n  ucI := " + lst(c.ucI) + "\n  xA := " + lst(c.xA) + "\n  xB := " + lst(c.xB) + "\n  lam := " + lst(c.lam) + "\n  kP := " + lst(c.kP) + "\n  rd := " + lst(c.rd) + "\n  ell := " + lst(c.ell) + "\n  degUsed := " + to_string(c.deg) + "\n  uPolys := [";
        for (size_t i = 0; i < c.up.size(); i++) o += (i ? ", " : "") + string(p) + big(c.up[i], W6); o += "]\n  ys := ["; for (size_t i = 0; i < c.ys.size(); i++) o += (i ? ", " : "") + string(p) + big(c.ys[i], W1);
        o += "]\n\ntheorem " + c.name + "_ok : NKDSharp.V2.checkNK2 " + c.name + " = true := " + (nl & 4 ? string("by decide +kernel") : "FGCE2.NK1.V2.ok_of_fast2_v2 " + c.name + " (by decide +kernel)") + "\n\n";
    }
    o += "end " + mod + "\n"; if (nl & 2) { o += "\n"; for (auto& c : L) o += "#print axioms " + mod + "." + c.name + "_ok\n"; } return o;
}
static vector<string> split(const string& s) { vector<string> r; string x; for (char c : s) { if (c == ',' ) r.push_back(x), x.clear(); else if (c != ' ' && c != '[' && c != ']') x += c; } if (!x.empty()) r.push_back(x); return r; }
static I num(const string& s) { size_t i = 0; bool n = false; if (s[0] == '-') n = true, i = 1; if (s.size() > 38) die("short number too long"); U v = 0; for (; i < s.size(); i++) { if (s[i] < '0' || s[i] > '9') die("not a number " + s.substr(0, 40)); v = v * 10 + (s[i] - '0'); } return n ? -(I)v : (I)v; }
int main(int argc, char** argv) {
    ios::sync_with_stdio(false); string md = argc > 1 ? argv[1] : ""; IN.assign(istreambuf_iterator<char>(cin), {}); vector<Cert> L; string mod, head; int nl = 1;
    auto field = [&](const string& ln, const char* k) { string h = string("  ") + k + " := "; if (ln.compare(0, h.size(), h)) die(string("field ") + k + " expected, line " + ln.substr(0, 60)); return ln.substr(h.size()); };
    if (md == "enc") {
        size_t p = IN.find("noncomputable def "); if (p == string::npos) die("no certificate"); head = IN.substr(0, p); size_t n = head.rfind("namespace "); mod = head.substr(n + 10, head.find('\n', n) - n - 10); auto line = [&]() { size_t e = IN.find('\n', p); if (e == string::npos) die("text cut"); string s = IN.substr(p, e - p); p = e + 1; return s; };
        while (IN.compare(p, 18, "noncomputable def ") == 0) {
            Cert c; string s = line(); c.name = s.substr(18, s.find(' ', 18) - 18); auto vi = [&](const char* k) { vector<I> r; for (auto& x : split(field(line(), k))) r.push_back(num(x)); return r; }; auto vl = [&](const char* k) { vector<long long> r; for (I x : vi(k)) r.push_back((long long)x); return r; };
            c.G = vl("G"); c.E = vl("E"); c.rho = vi("rhoC"); c.ucR = vi("ucR"); c.ucI = vi("ucI"); c.xA = vi("xA"); c.xB = vi("xB"); c.lam = vi("lam"); c.kP = vl("kP"); c.rd = vi("rd"); c.ell = vi("ell"); c.deg = atoi(field(line(), "degUsed").c_str());
            auto lg = [&](const char* k, const vector<int>& w, vector<vector<I>>& o) { for (auto& x : split(field(line(), k))) { bool b = x.compare(0, 7, "nat_lit") == 0; if (L.empty() && o.empty()) nl = b; o.push_back(unbig(b ? x.substr(7) : x, w)); } }; lg("uPolys", W6, c.up); lg("ys", W1, c.ys);
            if (c.G.size() != 9 || c.E.size() != 30 || c.rho.size() != 3 || c.ucR.size() != 10 || c.ucI.size() != 10 || c.xA.size() != 3 || c.xB.size() != 3 || c.lam.size() != 4 || c.kP.size() != 6 || c.rd.size() != 10 || c.ell.size() != 10 || c.up.size() != 20 || c.ys.size() != 200) die("lengths " + c.name); line(); line(); line(); L.push_back(c);
        }
        if (IN.find("\n#print axioms ", p) != string::npos) nl |= 2; if (IN.find("ok_of_fast2_v2") == string::npos) nl |= 4; if (text(mod, head, L, nl) != IN) die("another form of text " + mod);
        startE(); cx_ = 0; pstr(mod); pstr(head); pu(nl); pu(L.size()); vector<I> pr(3, 0);
        for (auto& c : L) {
            cx_ = 0; pstr(c.name); cx_ = 1; for (auto x : c.G) ps(x); for (auto x : c.E) ps(x); cx_ = 2; for (int k = 0; k < 3; k++) ps(c.rho[k] - pr[k]), pr[k] = c.rho[k]; for (int k = 0; k < 3; k++) ps(c.xA[k]), ps(c.xB[k]); for (int j = 0; j < 10; j++) ps(c.ucR[j]), ps(c.ucI[j]); cx_ = 3; for (int j = 0; j < 10; j++) ps(c.rd[j]), ps(c.rd[j] - 2 * c.ell[j]); cx_ = 1; for (auto x : c.kP) ps(x); pu(c.deg); auto l = lams(c); for (int k = 0; k < 4; k++) ps(c.lam[k] - l[k]);
            vector<vector<double>> u, y; base(c, u, y); deltas(u, c.up, 64, true); deltas(y, c.ys, 32, true);
        }
        endE();
        cout << O;
    } else if (md == "dec") {
        startD(); cx_ = 0; mod = gstr(); head = gstr(); nl = (int)gu(); size_t n = (size_t)gu(); vector<I> pr(3, 0);
        for (size_t i = 0; i < n; i++) {
            Cert c; cx_ = 0; c.name = gstr(); cx_ = 1; for (int k = 0; k < 9; k++) c.G.push_back((long long)gs()); for (int k = 0; k < 30; k++) c.E.push_back((long long)gs()); cx_ = 2; for (int k = 0; k < 3; k++) c.rho.push_back(pr[k] += gs()); for (int k = 0; k < 3; k++) { c.xA.push_back(gs()); c.xB.push_back(gs()); } for (int j = 0; j < 10; j++) { c.ucR.push_back(gs()); c.ucI.push_back(gs()); }
            cx_ = 3; for (int j = 0; j < 10; j++) { I r = gs(), e = gs(); c.rd.push_back(r); c.ell.push_back((r - e) / 2); } cx_ = 1; for (int k = 0; k < 6; k++) c.kP.push_back((long long)gs()); c.deg = (int)gu(); c.lam = lams(c); for (int k = 0; k < 4; k++) c.lam[k] += gs();
            vector<vector<double>> u, y; base(c, u, y); c.up.assign(20, vector<I>(84)); c.ys.assign(200, vector<I>(4)); deltas(u, c.up, 64, false); deltas(y, c.ys, 32, false); L.push_back(c);
        }
        cout << text(mod, head, L, nl);
    } else die("enc or dec");
}
