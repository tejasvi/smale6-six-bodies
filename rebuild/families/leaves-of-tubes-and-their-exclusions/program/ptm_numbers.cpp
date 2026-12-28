// ptm_numbers.cpp: the numbers of a tube (polynomials that follow a solution over a box, and an approximate inverse of the derivative), computed from box and start value.
// The system is a straight-line program in three parameters and m unknowns; it is solved at the N x N x N points c + h w (w = roots of unity), first in double, then once in
// double-double; the coefficients are sums over these points. All operations have a fixed order: every machine gives the same whole numbers.
//   ptm_numbers PROGRAMS < REQUESTS
//   PROGRAMS: "K name m nF nJ", nF lines "op a b" (v parameter | f unknown | c constant re im, unit 2^-60 | + | - | n | * | s whole number, operand), "FO ..", nJ lines, "JO .." (m x m)
//   a request: name d dY N steps c0 c1 c2 h0 h1 h2 (unit 2^-60) x0re x0im ..   the answer: for each unknown "drop coefficients re, coefficients im", for each entry of the inverse the same; unit 2^-60 2^drop
// c++ -O3 -std=c++17 -ffp-contract=off -o ptm_numbers ptm_numbers.cpp        (never with -ffast-math)
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
typedef __int128 i128; typedef std::vector<double> V;
static const int B = 16;                 // points that go through the program side by side
struct dd { double h, l; };
static inline dd two(double a, double b) { double s = a + b, t = s - a; return {s, (a - (s - t)) + (b - t)}; }
static inline dd quick(double a, double b) { double s = a + b; return {s, b - (s - a)}; }
static inline dd prod(double a, double b) { double p = a * b, c = 134217729.0 * a, ah = c - (c - a), al = a - ah, d = 134217729.0 * b, bh = d - (d - b), bl = b - bh; return {p, ((ah * bh - p) + ah * bl + al * bh) + al * bl}; }
static inline dd operator+(dd a, dd b) { dd s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = quick(s.h, s.l); s.l += t.l; return quick(s.h, s.l); }
static inline dd operator-(dd a) { return {-a.h, -a.l}; }
static inline dd operator-(dd a, dd b) { return a + (-b); }
static inline dd operator*(dd a, dd b) { dd p = prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return quick(p.h, p.l); }
static inline dd by(dd a, double b) { dd p = prod(a.h, b); p.l += a.l * b; return quick(p.h, p.l); }

struct Node { char o; int a, b; double r, i; int s; };
struct Prog { std::vector<Node> n; std::vector<int> out; int slots = 0; };
static void plan(Prog& P) {               // only what the outputs need; places are used again as soon as a value has had its last reader
    int N = P.n.size(); std::vector<int> last(N, -1), need(N, 0); for (int k : P.out) need[k] = 1, last[k] = N;
    auto two_ = [](char o) { return o == '+' || o == '-' || o == '*'; }; auto one_ = [](char o) { return o == 'n' || o == 's'; };
    for (int k = N - 1; k >= 0; k--) if (need[k]) { Node& q = P.n[k]; int x[2] = {-1, -1}; if (two_(q.o)) x[0] = q.a, x[1] = q.b; else if (one_(q.o)) x[0] = q.a; for (int y : x) if (y >= 0) { need[y] = 1; if (last[y] < k) last[y] = k; } }
    std::vector<int> freed; std::vector<std::vector<int>> dies(N + 1); for (int k = 0; k < N; k++) if (need[k]) dies[last[k]].push_back(k);
    std::vector<Node> M; std::vector<int> slot(N, -1);
    for (int k = 0; k < N; k++) if (need[k]) {
        Node q = P.n[k]; if (freed.empty()) slot[k] = P.slots++; else { slot[k] = freed.back(); freed.pop_back(); }
        if (two_(q.o)) q.a = slot[q.a], q.b = slot[q.b]; else if (one_(q.o)) q.a = slot[q.a];
        q.s = slot[k]; M.push_back(q); for (int y : dies[k]) if (last[y] < N) freed.push_back(slot[y]);
    }
    for (int& k : P.out) k = slot[k];
    P.n = M;
}
struct Kind { int m; Prog F, J; };
// values at B points: W[slot * 2 * B + ..] real parts, then imaginary parts; a place never is read and written by the same instruction (the plan frees places after the write)
static void runD(const Prog& P, const double* z, const double* p, V& W) {
    if (W.size() < (size_t)P.slots * 2 * B) W.resize((size_t)P.slots * 2 * B);
    double* w = W.data();
    for (const Node& q : P.n) {
        double *x = w + (size_t)q.s * 2 * B, *y = x + B; const double *a = w + (size_t)(q.o == 'v' || q.o == 'f' || q.o == 'c' ? 0 : q.a) * 2 * B, *b = w + (size_t)(q.o == '+' || q.o == '-' || q.o == '*' ? q.b : 0) * 2 * B, *c = a + B, *d = b + B;
        switch (q.o) {
            case 'v': memcpy(x, p + q.a * 2 * B, sizeof(double) * 2 * B); break;
            case 'f': memcpy(x, z + q.a * 2 * B, sizeof(double) * 2 * B); break;
            case 'c': for (int i = 0; i < B; i++) x[i] = q.r, y[i] = q.i; break;
            case '+': for (int i = 0; i < B; i++) x[i] = a[i] + b[i], y[i] = c[i] + d[i]; break;
            case '-': for (int i = 0; i < B; i++) x[i] = a[i] - b[i], y[i] = c[i] - d[i]; break;
            case 'n': for (int i = 0; i < B; i++) x[i] = -a[i], y[i] = -c[i]; break;
            case 's': for (int i = 0; i < B; i++) x[i] = q.r * a[i], y[i] = q.r * c[i]; break;
            case '*': for (int i = 0; i < B; i++) { double u = a[i] * b[i] - c[i] * d[i], v = a[i] * d[i] + c[i] * b[i]; x[i] = u; y[i] = v; } break;
        }
    }
}
static void runQ(const Prog& P, const double* z, const double* p, std::vector<dd>& W) {   // the same in double-double (arguments are doubles)
    if (W.size() < (size_t)P.slots * 2 * B) W.resize((size_t)P.slots * 2 * B);
    dd* w = W.data();
    for (const Node& q : P.n) {
        dd *x = w + (size_t)q.s * 2 * B, *y = x + B; const dd *a = w + (size_t)(q.o == 'v' || q.o == 'f' || q.o == 'c' ? 0 : q.a) * 2 * B, *b = w + (size_t)(q.o == '+' || q.o == '-' || q.o == '*' ? q.b : 0) * 2 * B, *c = a + B, *d = b + B;
        switch (q.o) {
            case 'v': for (int i = 0; i < 2 * B; i++) x[i] = {p[q.a * 2 * B + i], 0.0}; break;
            case 'f': for (int i = 0; i < 2 * B; i++) x[i] = {z[q.a * 2 * B + i], 0.0}; break;
            case 'c': for (int i = 0; i < B; i++) x[i] = {q.r, 0.0}, y[i] = {q.i, 0.0}; break;
            case '+': for (int i = 0; i < B; i++) x[i] = a[i] + b[i], y[i] = c[i] + d[i]; break;
            case '-': for (int i = 0; i < B; i++) x[i] = a[i] - b[i], y[i] = c[i] - d[i]; break;
            case 'n': for (int i = 0; i < B; i++) x[i] = -a[i], y[i] = -c[i]; break;
            case 's': for (int i = 0; i < B; i++) x[i] = by(a[i], q.r), y[i] = by(c[i], q.r); break;
            case '*': for (int i = 0; i < B; i++) { dd u = a[i] * b[i] - c[i] * d[i], v = a[i] * d[i] + c[i] * b[i]; x[i] = u; y[i] = v; } break;
        }
    }
}
struct cx { double r, i; };
static inline cx mu(cx a, cx b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
static inline cx di(cx a) { double n = a.r * a.r + a.i * a.i; return {a.r / n, -a.i / n}; }
static bool solve(int m, cx* M, cx* R, int k) {       // M X = R (k right sides), elimination with the largest entry of the column first
    for (int c = 0; c < m; c++) {
        int p = c; double best = -1; for (int i = c; i < m; i++) { double q = std::fabs(M[i * m + c].r) + std::fabs(M[i * m + c].i); if (q > best) best = q, p = i; }
        if (!(best > 0)) return false;
        if (p != c) { for (int j = c; j < m; j++) std::swap(M[c * m + j], M[p * m + j]); for (int j = 0; j < k; j++) std::swap(R[c * k + j], R[p * k + j]); }
        cx q = di(M[c * m + c]);
        for (int i = c + 1; i < m; i++) { cx f = mu(M[i * m + c], q); if (f.r == 0 && f.i == 0) continue; for (int j = c + 1; j < m; j++) { cx t = mu(f, M[c * m + j]); M[i * m + j].r -= t.r; M[i * m + j].i -= t.i; } for (int j = 0; j < k; j++) { cx t = mu(f, R[c * k + j]); R[i * k + j].r -= t.r; R[i * k + j].i -= t.i; } }
        M[c * m + c] = q;
    }
    for (int c = m - 1; c >= 0; c--) for (int j = 0; j < k; j++) { cx s = R[c * k + j]; for (int l = c + 1; l < m; l++) { cx t = mu(M[c * m + l], R[l * k + j]); s.r -= t.r; s.i -= t.i; } R[c * k + j] = mu(s, M[c * m + c]); }
    return true;
}
static dd sinq(dd x, bool co) { dd t = co ? dd{1, 0} : x, s = t, y = x * x; for (int k = co ? 1 : 2; k < 40; k += 2) { t = -(t * y); double n = (double)k * (k + 1); double a = t.h / n; dd r = t - prod(a, n); double b = r.h / n; r = r - prod(b, n); t = quick(a, b) + dd{r.h / n, 0}; s = s + t; } return s; }
static void roots(int N, std::vector<dd>& c, std::vector<dd>& s) {   // exp(2 pi i k / N) in double-double
    const dd pi = {3.141592653589793116, 1.2246467991473532e-16}; c.resize(N); s.resize(N);
    for (int k = 0; k < N; k++) { int q = (8 * k + N) / (2 * N), r = 4 * k - q * N; dd x = by(pi, (double)r); { double a = x.h / (2.0 * N); dd e = x - prod(a, 2.0 * N); double b = e.h / (2.0 * N); e = e - prod(b, 2.0 * N); x = quick(a, b) + dd{e.h / (2.0 * N), 0}; } dd C = sinq(x, true), S = sinq(x, false); q &= 3; c[k] = q == 0 ? C : q == 1 ? -S : q == 2 ? -C : S; s[k] = q == 0 ? S : q == 1 ? C : q == 2 ? -S : -C; }
}
#include "roots_double.h"
static i128 whole(dd v) { dd t = {v.h * 1152921504606846976.0, v.l * 1152921504606846976.0}; double a = std::nearbyint(t.h); double r = (t.h - a) + t.l; return (i128)a + (i128)std::nearbyint(r); }
static int bits(i128 v) { if (v < 0) v = -v; int n = 0; while (v) n++, v >>= 1; return n; }
static void put(std::string& o, i128 v) { if (v < 0) { o += '-'; v = -v; } char b[48]; int n = 0; do { b[n++] = (char)('0' + (int)(v % 10)); v /= 10; } while (v); while (n) o += b[--n]; o += ' '; }
static void pairOut(std::string& o, const std::vector<dd>& re, const std::vector<dd>& im, int keep) { i128 mx = 1; std::vector<i128> v; for (auto x : re) v.push_back(whole(x)); for (auto x : im) v.push_back(whole(x)); for (i128 x : v) { i128 y = x < 0 ? -x : x; if (y > mx) mx = y; } int d = bits(mx) - keep; if (d < 0) d = 0; put(o, d); for (i128 x : v) put(o, x >> d); }

static bool tube(const Kind& K, int d, int dY, int N, int steps, const double* c, const double* h, const double* x0, std::string& o) {
    int m = K.m, n3 = N * N * N; const double* w0 = root_table(N); if (!w0) return false; std::vector<dd> wc, ws; roots(N, wc, ws);
    int nb = (n3 + B - 1) / B; V W, z(m * 2 * B), y(m * 2 * B), p(3 * 2 * B), Z((size_t)m * 2 * n3); std::vector<dd> Q, X((size_t)m * 2 * n3); std::vector<cx> M(m * m), R(m), I(m * m);
    auto newton = [&](int cnt) { runD(K.J, z.data(), p.data(), W); std::vector<cx> JJ((size_t)m * m * B); for (int i = 0; i < m * m; i++) for (int k = 0; k < B; k++) JJ[(size_t)k * m * m + i] = {W[(size_t)K.J.out[i] * 2 * B + k], W[(size_t)K.J.out[i] * 2 * B + B + k]};
        runD(K.F, z.data(), p.data(), W); for (int k = 0; k < cnt; k++) { for (int i = 0; i < m; i++) R[i] = {W[(size_t)K.F.out[i] * 2 * B + k], W[(size_t)K.F.out[i] * 2 * B + B + k]}; if (!solve(m, &JJ[(size_t)k * m * m], R.data(), 1)) return false; for (int i = 0; i < m; i++) z[i * 2 * B + k] -= R[i].r, z[i * 2 * B + B + k] -= R[i].i; } return true; };
    auto point = [&](int q, int k, double sig) { int ix[3] = {q / (N * N), q / N % N, q % N}; for (int t = 0; t < 3; t++) { double s = sig * h[t]; p[t * 2 * B + k] = c[t] + s * w0[2 * ix[t]]; p[t * 2 * B + B + k] = s * w0[2 * ix[t] + 1]; } };
    for (int i = 0; i < m; i++) for (int k = 0; k < B; k++) z[i * 2 * B + k] = x0[2 * i], z[i * 2 * B + B + k] = x0[2 * i + 1];
    for (int k = 0; k < B; k++) point(0, k, 0.0); for (int it = 0; it < 8; it++) if (!newton(B)) return false;
    V zc = z;
    for (int b = 0; b < nb; b++) {
        z = zc; V z1 = zc, z2;
        for (int s = 1; s <= steps; s++) {
            double sig = (double)s / steps; for (int k = 0; k < B; k++) { int q = b * B + k; point(q < n3 ? q : n3 - 1, k, sig); }
            if (s > 1) { z2 = z1; z1 = z; for (size_t i = 0; i < z.size(); i++) z[i] = 2.0 * z1[i] - z2[i]; } else z1 = zc;
            for (int it = 0; it < 2; it++) if (!newton(B)) return false;
        }
        for (int it = 0; it < 3; it++) if (!newton(B)) return false;
        runD(K.J, z.data(), p.data(), W); std::vector<cx> JJ((size_t)m * m * B); for (int i = 0; i < m * m; i++) for (int k = 0; k < B; k++) JJ[(size_t)k * m * m + i] = {W[(size_t)K.J.out[i] * 2 * B + k], W[(size_t)K.J.out[i] * 2 * B + B + k]};
        runQ(K.F, z.data(), p.data(), Q);
        for (int k = 0; k < B; k++) { int q = b * B + k; if (q >= n3) break; for (int i = 0; i < m; i++) { dd u = Q[(size_t)K.F.out[i] * 2 * B + k], v = Q[(size_t)K.F.out[i] * 2 * B + B + k]; R[i] = {u.h, v.h}; } if (!solve(m, &JJ[(size_t)k * m * m], R.data(), 1)) return false;
            for (int i = 0; i < m; i++) X[(size_t)i * 2 * n3 + q] = two(z[i * 2 * B + k], -R[i].r), X[(size_t)i * 2 * n3 + n3 + q] = two(z[i * 2 * B + B + k], -R[i].i); }
    }
    // coefficients of degree <= d: sums over the points, one variable after the other
    std::vector<std::array<int, 3>> E; for (int a = 0; a <= d; a++) for (int b = 0; b <= d - a; b++) for (int e = 0; e <= d - a - b; e++) E.push_back({a, b, e});
    double inv = 1.0 / N; (void)inv; int D1 = d + 1; std::vector<std::vector<dd>> CR(m), CI(m);
    auto divn = [&](dd x) { double n = n3; double a = x.h / n; dd r = x - prod(a, n); double b = r.h / n; r = r - prod(b, n); return quick(a, b) + dd{r.h / n, 0}; };
    for (int i = 0; i < m; i++) {
        const dd *xr = &X[(size_t)i * 2 * n3], *xi = xr + n3; std::vector<dd> ar(N * N * D1), ai(N * N * D1), br(N * D1 * D1), bi(N * D1 * D1);
        for (int q = 0; q < N * N; q++) for (int e = 0; e < D1; e++) { dd r = {0, 0}, s = {0, 0}; for (int k = 0; k < N; k++) { int t = e * k % N; dd u = xr[q * N + k], v = xi[q * N + k]; r = r + (u * wc[t] + v * ws[t]); s = s + (v * wc[t] - u * ws[t]); } ar[q * D1 + e] = r; ai[q * D1 + e] = s; }
        for (int q = 0; q < N; q++) for (int f = 0; f < D1; f++) for (int e = 0; e < D1; e++) { if (e + f > d) continue; dd r = {0, 0}, s = {0, 0}; for (int k = 0; k < N; k++) { int t = f * k % N; dd u = ar[(q * N + k) * D1 + e], v = ai[(q * N + k) * D1 + e]; r = r + (u * wc[t] + v * ws[t]); s = s + (v * wc[t] - u * ws[t]); } br[(q * D1 + f) * D1 + e] = r; bi[(q * D1 + f) * D1 + e] = s; }
        for (auto& g : E) { dd r = {0, 0}, s = {0, 0}; for (int k = 0; k < N; k++) { int t = g[0] * k % N; dd u = br[(k * D1 + g[1]) * D1 + g[2]], v = bi[(k * D1 + g[1]) * D1 + g[2]]; r = r + (u * wc[t] + v * ws[t]); s = s + (v * wc[t] - u * ws[t]); } CR[i].push_back(divn(r)); CI[i].push_back(divn(s)); }
        pairOut(o, CR[i], CI[i], 52);
    }
    // the inverse of the derivative along these polynomials, degree <= dY, in double
    std::vector<V> pw(D1); V wr(N), wi(N); for (int k = 0; k < N; k++) wr[k] = wc[k].h, wi[k] = ws[k].h;
    V T((size_t)m * m * 2 * n3);
    for (int b = 0; b < nb; b++) {
        for (int k = 0; k < B; k++) { int q = b * B + k; if (q >= n3) q = n3 - 1; point(q, k, 1.0); int a0 = q / (N * N), a1 = q / N % N, a2 = q % N;
            for (int i = 0; i < m; i++) { double r = 0, s = 0; for (size_t e = 0; e < E.size(); e++) { int t = (E[e][0] * a0 + E[e][1] * a1 + E[e][2] * a2) % N; double u = CR[i][e].h, v = CI[i][e].h; r += u * wr[t] - v * wi[t]; s += u * wi[t] + v * wr[t]; } z[i * 2 * B + k] = r; z[i * 2 * B + B + k] = s; } }
        runD(K.J, z.data(), p.data(), W);
        for (int k = 0; k < B; k++) { int q = b * B + k; if (q >= n3) break; for (int i = 0; i < m * m; i++) M[i] = {W[(size_t)K.J.out[i] * 2 * B + k], W[(size_t)K.J.out[i] * 2 * B + B + k]}, I[i] = {0, 0}; for (int i = 0; i < m; i++) I[i * m + i] = {1, 0}; if (!solve(m, M.data(), I.data(), m)) return false; for (int i = 0; i < m * m; i++) T[(size_t)i * 2 * n3 + q] = I[i].r, T[(size_t)i * 2 * n3 + n3 + q] = I[i].i; }
    }
    int F1 = dY + 1; std::vector<dd> yr, yi;
    for (int i = 0; i < m * m; i++) {
        const double *xr = &T[(size_t)i * 2 * n3], *xi = xr + n3; V ar(N * N * F1), ai(N * N * F1), br(N * F1 * F1), bi(N * F1 * F1); yr.clear(); yi.clear();
        for (int q = 0; q < N * N; q++) for (int e = 0; e < F1; e++) { double r = 0, s = 0; for (int k = 0; k < N; k++) { int t = e * k % N; double u = xr[q * N + k], v = xi[q * N + k]; r += u * wr[t] + v * wi[t]; s += v * wr[t] - u * wi[t]; } ar[q * F1 + e] = r; ai[q * F1 + e] = s; }
        for (int q = 0; q < N; q++) for (int f = 0; f < F1; f++) for (int e = 0; e + f < F1; e++) { double r = 0, s = 0; for (int k = 0; k < N; k++) { int t = f * k % N; double u = ar[(q * N + k) * F1 + e], v = ai[(q * N + k) * F1 + e]; r += u * wr[t] + v * wi[t]; s += v * wr[t] - u * wi[t]; } br[(q * F1 + f) * F1 + e] = r; bi[(q * F1 + f) * F1 + e] = s; }
        for (int a = 0; a <= d; a++) for (int f = 0; f <= d - a; f++) for (int e = 0; e <= d - a - f; e++) { if (a + f + e > dY) { yr.push_back({0, 0}); yi.push_back({0, 0}); continue; } double r = 0, s = 0; for (int k = 0; k < N; k++) { int t = a * k % N; double u = br[(k * F1 + f) * F1 + e], v = bi[(k * F1 + f) * F1 + e]; r += u * wr[t] + v * wi[t]; s += v * wr[t] - u * wi[t]; } yr.push_back({r / n3, 0}); yi.push_back({s / n3, 0}); }
        pairOut(o, yr, yi, 32);
    }
    return true;
}
int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "ptm_numbers PROGRAMS < REQUESTS\n"); return 2; }
    std::map<std::string, Kind> KS; FILE* f = fopen(argv[1], "r"); if (!f) return 2; char nm[256], tk[16]; int m, nF, nJ;
    while (fscanf(f, " K %255s %d %d %d", nm, &m, &nF, &nJ) == 4) {
        Kind& K = KS[nm]; K.m = m;
        for (int g = 0; g < 2; g++) { Prog& P = g ? K.J : K.F; int n = g ? nJ : nF, no = g ? m * m : m; for (int i = 0; i < n; i++) { char o; long long a, b; if (fscanf(f, " %c %lld %lld", &o, &a, &b) != 3) return 2; Node q = {o, (int)a, (int)b, 0, 0, 0}; if (o == 'c') q.a = q.b = 0, q.r = (double)a / 1152921504606846976.0, q.i = (double)b / 1152921504606846976.0; if (o == 's') q.r = (double)a, q.a = (int)b, q.b = 0; P.n.push_back(q); } if (fscanf(f, " %15s", tk) != 1) return 2; P.out.resize(no); for (int& k : P.out) if (fscanf(f, "%d", &k) != 1) return 2; plan(P); }
    }
    fclose(f); std::ios::sync_with_stdio(false); std::string l, o, id;
    while (std::getline(std::cin, l)) {
        std::istringstream s(l); int d, dY, N, st; long long ci[3], hi[3]; if (!(s >> id >> d >> dY >> N >> st >> ci[0] >> ci[1] >> ci[2] >> hi[0] >> hi[1] >> hi[2])) continue; auto g = KS.find(id); o.clear();
        if (g == KS.end()) o = "NO KIND"; else { V x(2 * g->second.m); std::string t; bool ok = true; for (double& v : x) { if (!(s >> t)) ok = false; else v = strtod(t.c_str(), nullptr); } double c[3], h[3]; for (int i = 0; i < 3; i++) c[i] = (double)ci[i] / 1152921504606846976.0, h[i] = (double)hi[i] / 1152921504606846976.0; if (!ok || !tube(g->second, d, dY, N, st, c, h, x.data(), o)) o = "NO TUBE"; }
        std::cout << o << "\n" << std::flush;
    }
}
