// pair_texts.cpp: Lean texts with certified pair tubes, made small and made again byte for byte.
//   pair_texts pack   SYSTEMS < texts.tar | zstd -19 --long=27 > block.zst
//   zstd -dcq --long=27 block.zst | pair_texts unpack SYSTEMS  > texts.tar
// g++ -O2 -std=c++17 -ffp-contract=off -o pair_texts pair_texts.cpp        (never with -ffast-math; tested on x86-64)
//
// A tube is a list of polynomials in the three box variables: the centre X (n unknowns, total degree 6) and an approximate inverse Y of the Jacobian (degree 2 or 6).
// X is the power series of the solution through the root of the box, Y the series of the inverse Jacobian along X. The saved numbers came out of a numerical search, so they
// differ from the series in the last digits only. This program computes the series again with double operations in a fixed order (the same bits on every machine) and keeps
//   * the start of the root to 20 binary places,
//   * for each number the difference to the computed one, in units of the last place of a double, written with an adaptive arithmetic coder.
// A block begins with these numbers (a line "@@ count", then count bytes, each with 7 bits of the code and its highest bit set); the skeleton of the texts follows: "== path" and the
// lines of the text, with "@R" (root), "@r" (root taken over from a larger box) and "@t" (tube) and their radii in place of the long lines.
// Everything else of a text stays in the skeleton as it is. The line of a tube is replaced only if it comes out byte for byte, so a text that is written otherwise stays whole.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef double R;

// ---- numbers
static const double U60 = 1152921504606846976.0;      // the unit of all whole numbers is 2^-60
static i128 whole(double v) { return (i128)std::nearbyint(v * U60); }
static void from(double& r, i128 n) { r = std::ldexp((double)n, -60); }

// ---- polynomials in three variables up to total degree 6: 84 places, ordered by total degree
enum { G = 6, M = 84 };
static int E[M][3], ST[G + 2], IX[G + 1][G + 1][G + 1], LEX[M], PK[M];      // LEX, PK: the two orders in which the texts list the places
struct Pair { short i, j, t; };
static std::vector<Pair> PR[G + 1];      // PR[d]: the products whose total degree is d
static void init() {
    int n = 0;
    for (int d = 0; d <= G; d++) { ST[d] = n; for (int a = d; a >= 0; a--) for (int b = d - a; b >= 0; b--) { E[n][0] = a, E[n][1] = b, E[n][2] = d - a - b; IX[a][b][d - a - b] = n; n++; } }
    ST[G + 1] = n; int k = 0, l = 0;
    for (int a = 0; a <= G; a++) for (int b = 0; a + b <= G; b++) for (int c = 0; a + b + c <= G; c++) LEX[k++] = IX[a][b][c];
    for (int d = 0; d <= G; d++) { std::vector<std::pair<int, int>> v; for (int t = ST[d]; t < ST[d + 1]; t++) v.push_back({E[t][0] + 13 * E[t][1] + 169 * E[t][2], t}); std::sort(v.begin(), v.end()); for (auto& q : v) PK[l++] = q.second; }
    for (int d = 0; d <= G; d++) for (int t = ST[d]; t < ST[d + 1]; t++) for (int i = 0; i < M; i++) {
        int a = E[t][0] - E[i][0], b = E[t][1] - E[i][1], c = E[t][2] - E[i][2]; if (a >= 0 && b >= 0 && c >= 0) PR[d].push_back({(short)i, (short)IX[a][b][c], (short)t});
    }
}
struct S { int k; R a[M], b[M]; };      // k: 0 nothing, 1 a constant, 2 a series
static void clear(S& v, int n) { v.k = 0; for (int i = 0; i < n; i++) v.a[i] = R(0.0), v.b[i] = R(0.0); }
static void addto(S& z, const S& x, bool minus, int g) {
    if (!x.k) return; int n = x.k == 1 ? 1 : ST[g + 1];
    if (!minus) for (int i = 0; i < n; i++) z.a[i] = z.a[i] + x.a[i], z.b[i] = z.b[i] + x.b[i];
    else for (int i = 0; i < n; i++) z.a[i] = z.a[i] - x.a[i], z.b[i] = z.b[i] - x.b[i];
    if (x.k > z.k) z.k = x.k;
}
static void multo(S& z, const S& x, const S& y, int g) {      // z += x y, up to total degree g
    if (!x.k || !y.k) return;
    if (x.k == 1 || y.k == 1) {
        const S&c = x.k == 1 ? x : y, &p = x.k == 1 ? y : x; R u = c.a[0], v = c.b[0]; int n = p.k == 1 ? 1 : ST[g + 1];
        if (v == 0.0) for (int i = 0; i < n; i++) z.a[i] = z.a[i] + p.a[i] * u, z.b[i] = z.b[i] + p.b[i] * u;
        else for (int i = 0; i < n; i++) z.a[i] = z.a[i] + (p.a[i] * u - p.b[i] * v), z.b[i] = z.b[i] + (p.a[i] * v + p.b[i] * u);
        if (p.k > z.k) z.k = p.k; return;
    }
    for (int d = 0; d <= g; d++) for (const Pair& p : PR[d]) {
        z.a[p.t] = z.a[p.t] + (x.a[p.i] * y.a[p.j] - x.b[p.i] * y.b[p.j]); z.b[p.t] = z.b[p.t] + (x.a[p.i] * y.b[p.j] + x.b[p.i] * y.a[p.j]);
    }
    z.k = 2;
}

// ---- the systems: straight-line programs. o: p = parameter, f = unknown, c = constant, K = 2 to the power of an exponent, a / s / m = sum, difference, product, k = whole number times
struct Ins { char o; int x, y; double c, d; };
struct Prog { std::vector<Ins> p; std::vector<int> out; int n = 0; std::vector<char> live, zero; std::vector<std::vector<char>> dl; };
static std::map<std::string, Prog> SYS;
static void study(Prog& P) {      // which values and which slopes are needed at all
    size_t N = P.p.size(); std::vector<std::vector<char>> nz(N, std::vector<char>(P.n, 0)); P.zero.assign(N, 0); P.live.assign(N, 0); P.dl.assign(N, std::vector<char>(P.n, 0));
    for (size_t r = 0; r < N; r++) {
        const Ins& t = P.p[r]; if (t.o == 'c') P.zero[r] = t.c == 0 && t.d == 0; else if (t.o == 'm') P.zero[r] = P.zero[t.x] || P.zero[t.y]; else if (t.o == 'a' || t.o == 's') P.zero[r] = P.zero[t.x] && P.zero[t.y]; else if (t.o == 'k') P.zero[r] = P.zero[t.y];
        for (int j = 0; j < P.n; j++) switch (t.o) { case 'f': nz[r][j] = t.x == j; break; case 'a': case 's': nz[r][j] = nz[t.x][j] || nz[t.y][j]; break; case 'm': nz[r][j] = (nz[t.x][j] && !P.zero[t.y]) || (nz[t.y][j] && !P.zero[t.x]); break; case 'k': nz[r][j] = nz[t.y][j]; break; default: break; }
    }
    for (int q : P.out) { P.live[q] = 1; for (int j = 0; j < P.n; j++) P.dl[q][j] = nz[q][j]; }
    for (size_t r = N; r-- > 0;) {
        const Ins& t = P.p[r]; bool two = t.o == 'a' || t.o == 's' || t.o == 'm';
        for (int j = 0; j < P.n; j++) if (P.dl[r][j]) {
            if (t.o == 'k') P.dl[t.y][j] = nz[t.y][j];
            if (two && nz[t.x][j]) { if (t.o != 'm') P.dl[t.x][j] = 1; else if (!P.zero[t.y]) P.dl[t.x][j] = 1, P.live[t.y] = 1; }
            if (two && nz[t.y][j]) { if (t.o != 'm') P.dl[t.y][j] = 1; else if (!P.zero[t.x]) P.dl[t.y][j] = 1, P.live[t.x] = 1; }
        }
        if (P.live[r] && !P.zero[r]) { if (two) P.live[t.x] = P.live[t.y] = 1; if (t.o == 'k') P.live[t.y] = 1; }
    }
}
struct Run {
    std::vector<S> v, D; const S none = [] { S z; clear(z, M); return z; }(); std::vector<int> at;
    void values(const Prog& P, const std::vector<S>& par, const std::vector<S>& x, const double* ex, int g) {
        size_t N = P.p.size(); if (v.size() < N) v.resize(N); const int n = ST[g + 1];
        for (size_t r = 0; r < N; r++) if (P.live[r]) {
            const Ins& t = P.p[r]; S& z = v[r]; clear(z, n); if (P.zero[r]) continue;
            switch (t.o) {
                case 'p': addto(z, par[t.x], false, g); break;
                case 'f': addto(z, x[t.x], false, g); break;
                case 'c': z.k = 1, z.a[0] = R(t.c), z.b[0] = R(t.d); break;
                case 'K': z.k = 1, z.a[0] = R(ex[t.x]); break;
                case 'a': addto(z, v[t.x], false, g); addto(z, v[t.y], false, g); break;
                case 's': addto(z, v[t.x], false, g); addto(z, v[t.y], true, g); break;
                case 'm': multo(z, v[t.x], v[t.y], g); break;
                case 'k': { const S& p = v[t.y]; z.k = p.k; for (int i = 0; i < n; i++) z.a[i] = p.a[i] * R(t.c), z.b[i] = p.b[i] * R(t.c); break; }
            }
        }
    }
    const S& slope(const Prog& P, int r, int j) const { return P.dl[r][j] ? D[r * P.n + j] : none; }
    void slopes(const Prog& P, int g) {      // after values(): the derivative of every value by unknown j
        size_t N = P.p.size(); if (D.size() < N * P.n) D.resize(N * P.n); const int n = ST[g + 1];
        for (size_t r = 0; r < N; r++) for (int j = 0; j < P.n; j++) if (P.dl[r][j]) {
            const Ins& t = P.p[r]; S& z = D[r * P.n + j]; clear(z, n);
            switch (t.o) {
                case 'f': z.k = 1, z.a[0] = R(1.0); break;
                case 'a': addto(z, slope(P, t.x, j), false, g); addto(z, slope(P, t.y, j), false, g); break;
                case 's': addto(z, slope(P, t.x, j), false, g); addto(z, slope(P, t.y, j), true, g); break;
                case 'm': if (P.dl[t.y][j] && !P.zero[t.x]) multo(z, v[t.x], D[t.y * P.n + j], g); if (P.dl[t.x][j] && !P.zero[t.y]) multo(z, D[t.x * P.n + j], v[t.y], g); break;
                case 'k': { const S& p = slope(P, t.y, j); z.k = p.k; for (int i = 0; i < n; i++) z.a[i] = p.a[i] * R(t.c), z.b[i] = p.b[i] * R(t.c); break; }
                default: break;
            }
        }
    }
};
struct C { R a, b; C(R x = R(0.0), R y = R(0.0)) : a(x), b(y) {} };
static C operator*(C p, C q) { return C(p.a * q.a - p.b * q.b, p.a * q.b + p.b * q.a); }
static C operator-(C p, C q) { return C(p.a - q.a, p.b - q.b); }
static C operator+(C p, C q) { return C(p.a + q.a, p.b + q.b); }
static C inv(C p) { R n = p.a * p.a + p.b * p.b; return C(p.a / n, (R(0.0) - p.b) / n); }
static void inverse(int n, const std::vector<C>& J, std::vector<C>& Y) {      // Gauss with pivots
    const int w = 2 * n; std::vector<C> A(n * w);
    for (int i = 0; i < n; i++) for (int j = 0; j < w; j++) A[i * w + j] = j < n ? J[n * i + j] : C(R(j - n == i ? 1.0 : 0.0));
    for (int c = 0; c < n; c++) {
        int p = c; double best = -1;
        for (int i = c; i < n; i++) { double q = std::fabs(A[i * w + c].a) + std::fabs(A[i * w + c].b); if (q > best) best = q, p = i; }
        if (p != c) for (int j = 0; j < w; j++) std::swap(A[c * w + j], A[p * w + j]);
        C q = inv(A[c * w + c]); for (int j = c; j < w; j++) A[c * w + j] = A[c * w + j] * q;
        for (int i = 0; i < n; i++) if (i != c) { C f = A[i * w + c]; for (int j = c; j < w; j++) A[i * w + j] = A[i * w + j] - f * A[c * w + j]; }
    }
    Y.assign(n * n, C()); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) Y[n * i + j] = A[i * w + n + j];
}
// x: comes with the start of the root as constant terms, leaves as the series; Y: the inverse up to degree yd; polish = Newton steps of the start
static Run RUN;
static void solve(const Prog& P, const std::vector<S>& par, const double* ex, std::vector<S>& x, std::vector<S>& Y, int polish, int yd) {
    const int n = P.n; std::vector<C> J(n * n), Y0;
    auto jac0 = [&]() { RUN.values(P, par, x, ex, 0); RUN.slopes(P, 0); for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) { const S& d = RUN.slope(P, P.out[i], j); J[n * i + j] = d.k ? C(d.a[0], d.b[0]) : C(); } inverse(n, J, Y0); };
    jac0();
    for (int it = 0; it < polish; it++) {
        std::vector<C> f(n); for (int i = 0; i < n; i++) { const S& v = RUN.v[P.out[i]]; f[i] = v.k ? C(v.a[0], v.b[0]) : C(); }
        for (int i = 0; i < n; i++) { C s; for (int j = 0; j < n; j++) s = s + Y0[n * i + j] * f[j]; x[i].a[0] = x[i].a[0] - s.a; x[i].b[0] = x[i].b[0] - s.b; }
        jac0();
    }
    for (int d = 1; d <= G; d++) {
        RUN.values(P, par, x, ex, d);
        for (int i = 0; i < n; i++) x[i].k = 2;
        for (int t = ST[1]; t < ST[d + 1]; t++) for (int i = 0; i < n; i++) {
            C s; for (int j = 0; j < n; j++) { const S& v = RUN.v[P.out[j]]; if (v.k) s = s + Y0[n * i + j] * C(v.a[t], v.b[t]); }
            x[i].a[t] = x[i].a[t] - s.a; x[i].b[t] = x[i].b[t] - s.b;
        }
    }
    RUN.values(P, par, x, ex, yd); RUN.slopes(P, yd);
    Y.resize(n * n); for (auto& y : Y) clear(y, M);
    for (int i = 0; i < n * n; i++) Y[i].k = 2, Y[i].a[0] = Y0[i].a, Y[i].b[0] = Y0[i].b;
    std::vector<C> W(n * n);
    for (int d = 1; d <= yd; d++) for (int t = ST[d]; t < ST[d + 1]; t++) {      // Y_t = - Y_0 sum J_i Y_(t - i), i != 0
        for (auto& w : W) w = C();
        for (int i = 1; i < ST[d + 1]; i++) {
            int a = E[t][0] - E[i][0], b = E[t][1] - E[i][1], c = E[t][2] - E[i][2]; if (a < 0 || b < 0 || c < 0) continue; int l = IX[a][b][c];
            for (int r = 0; r < n; r++) for (int k = 0; k < n; k++) {
                const S& e = RUN.slope(P, P.out[r], k); if (e.k < 2) continue; C u(e.a[i], e.b[i]);
                for (int j = 0; j < n; j++) W[n * r + j] = W[n * r + j] + u * C(Y[n * k + j].a[l], Y[n * k + j].b[l]);
            }
        }
        for (int r = 0; r < n; r++) for (int j = 0; j < n; j++) { C s; for (int k = 0; k < n; k++) s = s + Y0[n * r + k] * W[n * k + j]; Y[n * r + j].a[t] = R(0.0) - s.a; Y[n * r + j].b[t] = R(0.0) - s.b; }
    }
}

// ---- the arithmetic coder: binary decisions with adaptive chances; the same functions write and read
// Its function raw follows Encoder::encode and Decoder::decode of libzpaq by Matt Mahoney, which is in the public domain (mattmahoney.net/zpaq);
// the step low += (low == 0) of libzpaq is left out.
struct Pr { uint16_t a = 32768, b = 32768; };
struct Coder {
    bool w; uint32_t low = 0, high = 0xffffffffu, curr = 0; std::vector<uint8_t> buf; size_t at = 0;
    void start(bool write) { w = write; if (!w) for (int i = 0; i < 4; i++) curr = curr << 8 | next(); }
    uint32_t next() { return at < buf.size() ? buf[at++] : 0; }
    int raw(int bit, uint32_t p) {
        uint32_t mid = low + (uint32_t)(((high - low) * (u64)p) >> 16);        // split the range
        if (!w) bit = curr <= mid;
        if (bit) high = mid; else low = mid + 1;                                // take one half
        while ((high ^ low) < 0x1000000) {                                      // equal leading bytes go out, or the next one comes in
            if (w) buf.push_back((uint8_t)(high >> 24)); else curr = curr << 8 | next();
            high = high << 8 | 255; low = low << 8;
        }
        return bit;
    }
    int bit(Pr& p, int b) { uint32_t q = ((uint32_t)p.a + p.b) >> 1; q = q < 24 ? 24 : q > 65511 ? 65511 : q; b = raw(b, q); if (b) p.a += (65535 - p.a) >> 4, p.b += (65535 - p.b) >> 7; else p.a -= p.a >> 4, p.b -= p.b >> 7; return b; }
    void finish() { for (int i = 0; i < 4; i++) buf.push_back((uint8_t)(low >> 24)), low <<= 8; }
};
static int len(u128 v) { u64 h = (u64)(v >> 64), l = (u64)v; return h ? 128 - __builtin_clzll(h) : l ? 64 - __builtin_clzll(l) : 0; }
static u128 mag(i128 v) { return v < 0 ? (u128)(-v) : (u128)v; }
enum { LEV = 64, KIND = 8 };
struct Model { std::vector<Pr> tree, m1, m2, fine; Model() : tree(KIND * 3 * LEV * 128), m1(KIND * 128), m2(KIND * 128 * 2), fine(KIND * 3) {} };
static Coder CO; static Model* MO;
static i128 number(i128 q, int kind, int deg, int lev) {      // length of |q|, then the sign, then the digits below the first one
    Pr* t = &MO->tree[((kind * 3 + deg) * LEV + lev) * 128]; int n = len(mag(q)), k = 1; for (int i = 6; i >= 0; i--) k = 2 * k + CO.bit(t[k], n >> i & 1); n = k - 128; if (!n) return 0;
    u128 u = mag(q); int neg = CO.raw(q < 0, 32768); u128 r = 1;
    for (int i = n - 2; i >= 0; i--) { int b = (int)(u >> i & 1), h = n - 2 - i; b = h == 0 ? CO.bit(MO->m1[kind * 128 + n], b) : h == 1 ? CO.bit(MO->m2[(kind * 128 + n) * 2 + (int)(r & 1)], b) : CO.raw(b, 32768); r = r << 1 | (u128)b; }
    return neg ? -(i128)r : (i128)r;
}
// the numbers of one list of polynomials (each: 84 or 10 places, real and imaginary part); m = computed, s = saved (read or written)
typedef std::vector<i128> Vec;      // 168 numbers: real parts, then imaginary parts, places by total degree
static void polys(std::vector<Vec>& s, const std::vector<S>& m, int kind, int deg) {
    u128 run = 0; int last = 0; const int N = ST[deg + 1];
    for (size_t j = 0; j < m.size(); j++) {
        i128 c[2][M]; u128 top = 0; for (int i = 0; i < N; i++) { c[0][i] = whole(m[j].a[i]), c[1][i] = whole(m[j].b[i]); top = std::max(top, std::max(mag(c[0][i]), mag(c[1][i]))); }
        int A = len(top); if (j) { int d = A - last; if (d > 0) run <<= std::min(d, 60); else run >>= std::min(-d, 100); if (len(run) > 100) run >>= len(run) - 100; } last = A;
        for (int i = N - 1; i >= 0; i--) for (int h = 0; h < 2; h++) {
            i128 v = c[h][i]; int sh = std::max(0, len(mag(v)) - 53); if (sh) { i128 half = (i128)1 << (sh - 1); v = ((v + half) >> sh) << sh; }
            int dc = i == 0 ? 0 : i < ST[3] ? 1 : 2; u128 z = run >> sh; int n = len(z), lev = std::min(LEV - 1, 2 * n + (n > 1 ? (int)(z >> (n - 2) & 1) : 0));
            i128 d = 0; bool odd = false; if (CO.w) { d = s[j][h * M + i] - v; odd = sh && (d & (((i128)1 << sh) - 1)); }
            if (sh) odd = CO.bit(MO->fine[kind * 3 + dc], odd); if (odd) d = number(d, kind, dc, LEV - 1); else d = number(sh ? d >> sh : d, kind, dc, lev) << sh;
            if (!CO.w) s[j][h * M + i] = v + d;
            u128 e = mag(d) << 4; if (e >= run) run += (e - run) >> 2; else run -= (run - e) >> 2;
        }
        if (!CO.w) for (int h = 0; h < 2; h++) for (int i = N; i < M; i++) s[j][h * M + i] = 0;
    }
}
static int degree(const std::vector<Vec>& s) { for (auto& v : s) for (int h = 0; h < 2; h++) for (int i = ST[3]; i < M; i++) if (v[h * M + i]) return 6; return 2; }
// one tube: start of the root (20 binary places), then centre and inverse. x: the computed series, for the next system
static void tube(const Prog& P, const std::vector<S>& par, const double* ex, std::vector<Vec>& cen, std::vector<Vec>& inver, bool with, int kind, std::vector<S>& x, std::vector<S>& Y) {
    const int n = P.n; int yd = with && CO.w ? degree(inver) : 2; if (with) yd = number(yd == 6, 6, 0, kind) ? 6 : 2; x.resize(n);
    for (int j = 0; j < n; j++) { clear(x[j], M); x[j].k = 1; for (int h = 0; h < 2; h++) { i128 v = CO.w ? cen[j][h * M] >> 40 : 0; v = number(v, 7, 0, std::min(LEV - 1, 2 * j + h + (kind ? 8 : 0))); from(h ? x[j].b[0] : x[j].a[0], (v << 40) + ((i128)1 << 39)); } }
    solve(P, par, ex, x, Y, 4, yd); polys(cen, x, kind, G); if (with) polys(inver, Y, kind + 1, yd);
}

// ---- whole numbers of any length, as the texts write them
struct Big {
    std::vector<u64> w; int n = 0;      // n = number of bits used
    void put(u128 v, int b) { for (int d = 0; d < b;) { int i = (n + d) >> 6, o = (n + d) & 63, k = std::min(64 - o, b - d); if ((int)w.size() <= i) w.resize(i + 1, 0); u64 q = (u64)(v >> d); if (k < 64) q &= ((u64)1 << k) - 1; w[i] |= q << o; d += k; } n += b; }
    u128 get(int at, int b) const { u128 r = 0; for (int d = 0; d < b;) { int i = (at + d) >> 6, o = (at + d) & 63, k = std::min(64 - o, b - d); u64 q = i < (int)w.size() ? w[i] >> o : 0; if (k < 64) q &= ((u64)1 << k) - 1; r |= (u128)q << d; d += k; } return r; }
    int size() const { for (int i = (int)w.size(); i-- > 0;) if (w[i]) return 64 * i + 64 - __builtin_clzll(w[i]); return 0; }
};
static bool hexin(const char*& p, Big& b) { if (p[0] != '0' || p[1] != 'x') return false; p += 2; const char* q = p; while ((*q >= '0' && *q <= '9') || (*q >= 'a' && *q <= 'f')) q++; int k = (int)(q - p); if (!k) return false; b.w.assign((k + 15) / 16, 0); for (int i = 0; i < k; i++) { char c = q[-1 - i]; b.w[i >> 4] |= (u64)(c <= '9' ? c - '0' : c - 'a' + 10) << (4 * (i & 15)); } p = q; return true; }
static void hexout(std::string& o, const Big& b) { o += "0x"; int k = (b.size() + 3) / 4; if (!k) { o += '0'; return; } for (int i = k; i-- > 0;) o += "0123456789abcdef"[b.w[i >> 4] >> (4 * (i & 15)) & 15]; }
static void stream_out(std::string& o, const i128* v) {      // digit width w (7 bits), length of the count, count c, then c digits of w bits (order LEX)
    int c = 0, w = 0; for (int i = 0; i < M; i++) if (v[LEX[i]]) c = i + 1; Big b; if (!c) { b.put(1, 7); hexout(o, b); return; }
    for (int i = 0; i < c; i++) { i128 q = v[LEX[i]]; w = std::max(w, len(q >= 0 ? (u128)q : (u128)(-q - 1)) + 1); } int L = len((u128)c); b.put(w, 7); b.put(L, 7); b.put(c, L);
    for (int i = 0; i < c; i++) b.put((u128)(v[LEX[i]] + ((i128)1 << (w - 1))), w); hexout(o, b);
}
static bool stream_in(const char*& p, i128* v) {
    Big b; if (!hexin(p, b)) return false; for (int i = 0; i < M; i++) v[i] = 0; int w = (int)b.get(0, 7), L = (int)b.get(7, 7); if (!L) return true; if (L > 8 || w > 126 || !w) return false; int c = (int)b.get(14, L); if (c > M) return false;
    for (int i = 0; i < c; i++) v[LEX[i]] = (i128)b.get(14 + L + w * i, w) - ((i128)1 << (w - 1)); return true;
}
static void pack_out(std::string& o, const i128* v) {      // common power of two e, digit width w, count m, then m digits with the sign below (order PK)
    int m = 0, e = 255, w = 0; for (int i = 0; i < M; i++) if (v[PK[i]]) m = i + 1; bool any = m; for (int i = 0; i < m; i++) if (i128 q = v[PK[i]]) { int z = 0; while (!(q >> z & 1)) z++; e = std::min(e, z); } if (!any) e = 0;
    for (int i = 0; i < m; i++) w = std::max(w, len(mag(v[PK[i]]) >> e)); w++; Big b; b.put(e, 8); b.put(w, 8); b.put(m, 10); for (int i = 0; i < m; i++) { i128 q = v[PK[i]]; b.put((mag(q) >> e) << 1 | (q < 0), w); } hexout(o, b);
}
static bool pack_in(const char*& p, i128* v) {
    Big b; if (!hexin(p, b)) return false; for (int i = 0; i < M; i++) v[i] = 0; int e = (int)b.get(0, 8), w = (int)b.get(8, 8), m = (int)b.get(16, 10); if (m > M || w > 120 || e + w > 124) return false;
    for (int i = 0; i < m; i++) { u128 f = b.get(26 + w * i, w); i128 q = (i128)(f >> 1) << e; v[PK[i]] = f & 1 ? -q : q; } return true;
}

// ---- the lines of a text
static bool lit(const char*& p, const char* s) { size_t n = strlen(s); if (strncmp(p, s, n)) return false; p += n; return true; }
static const char *RL = "noncomputable def rl : List Nat := [", *TQ = "noncomputable def tq : TubeC := ⟨0, [", *BX = "noncomputable def bx : List Int := [", *ER = "noncomputable def er : List Nat := [", *EC = "noncomputable def ec : List Nat := [", *KP = "noncomputable def kp : Nat := ";
static std::vector<Vec> none(int n) { return std::vector<Vec>(n, Vec(2 * M)); }
struct State {
    i128 bx[6]; int ex[10], kp = 0, got = 0; std::vector<S> par, ux, uy, x, Y; std::vector<Vec> cen, iv; std::vector<std::string> rad;
    static bool ints(const char* p, i128* v, int n) { for (int i = 0; i < n; i++) { bool m = *p == '-'; if (m) p++; if (*p < '0' || *p > '9') return false; i128 q = 0; while (*p >= '0' && *p <= '9') q = q * 10 + (*p++ - '0'); v[i] = m ? -q : q; if (i + 1 < n && !lit(p, ", ")) return false; } return *p == ']' || !*p; }
    void see(const std::string& l) {      // the lines a tube depends on
        const char* p = l.c_str(); i128 t[6];
        if (lit(p, "namespace ")) got = 0;
        else if (lit(p, BX)) { if (ints(p, bx, 6)) got |= 1; }
        else if (lit(p, ER)) { if (ints(p, t, 5)) { for (int i = 0; i < 5; i++) ex[i] = (int)t[i] - 60; got |= 2; } }
        else if (lit(p, EC)) { if (ints(p, t, 5)) { for (int i = 0; i < 5; i++) ex[5 + i] = (int)t[i] - 60; got |= 4; } }
        else if (lit(p, KP)) { if (ints(p, t, 1) && t[0] >= 0 && t[0] < 5) kp = (int)t[0], got |= 8; }
    }
    void box() { par.resize(5); for (int t = 0; t < 3; t++) { clear(par[t], M); par[t].k = 2; from(par[t].a[0], bx[2 * t]); from(par[t].a[1 + t], bx[2 * t + 1]); } }
    std::string root_line(bool own) { std::string o = RL; for (int j = 0; j < 2; j++) for (int h = 0; h < 2; h++) { pack_out(o, &cen[j][h * M]); o += ", "; } o += rad[0] + ", " + rad[1]; if (own) for (int j = 0; j < 4; j++) for (int h = 0; h < 2; h++) { o += ", "; pack_out(o, &iv[j][h * M]); } return o + "]"; }
    bool root_read(const std::string& l, bool& own) {
        const char* p = l.c_str(); if (!lit(p, RL)) return false; cen = none(2); iv = none(4); rad.assign(2, "");
        for (int j = 0; j < 2; j++) for (int h = 0; h < 2; h++) { if (!pack_in(p, &cen[j][h * M]) || !lit(p, ", ")) return false; }
        for (int j = 0; j < 2; j++) { while (*p && *p != ',' && *p != ']') rad[j] += *p++; if (!j && !lit(p, ", ")) return false; }
        own = *p == ','; if (own) for (int j = 0; j < 4; j++) for (int h = 0; h < 2; h++) if (!lit(p, ", ") || !pack_in(p, &iv[j][h * M])) return false; return !strcmp(p, "]");
    }
    std::string tube_line() {
        std::string o = TQ; for (int j = 0; j < 10; j++) { o += j ? ", (" : "("; stream_out(o, &cen[j][0]); o += ", "; stream_out(o, &cen[j][M]); o += ")"; } o += "], ["; for (int j = 0; j < 10; j++) o += (j ? ", " : "") + rad[j]; o += "], [";
        for (int j = 0; j < 100; j++) { o += j % 10 ? ", (" : j ? "], [(" : "[("; stream_out(o, &iv[j][0]); o += ", "; stream_out(o, &iv[j][M]); o += ")"; } return o + "]], [], [], []⟩";
    }
    bool tube_read(const std::string& l) {
        const char* p = l.c_str(); if (!lit(p, TQ)) return false; cen = none(10); iv = none(100); rad.assign(10, "");
        for (int j = 0; j < 10; j++) if (!lit(p, j ? ", (" : "(") || !stream_in(p, &cen[j][0]) || !lit(p, ", ") || !stream_in(p, &cen[j][M]) || !lit(p, ")")) return false;
        if (!lit(p, "], [")) return false; for (int j = 0; j < 10; j++) { while (*p >= '0' && *p <= '9') rad[j] += *p++; if (j < 9 && !lit(p, ", ")) return false; } if (!lit(p, "], [")) return false;
        for (int j = 0; j < 100; j++) if (!lit(p, j % 10 ? ", (" : j ? "], [(" : "[(") || !stream_in(p, &iv[j][0]) || !lit(p, ", ") || !stream_in(p, &iv[j][M]) || !lit(p, ")")) return false; return !strcmp(p, "]], [], [], []⟩");
    }
    void root(bool own) { box(); tube(SYS["root"], par, nullptr, cen, iv, own, own ? 0 : 4, ux, uy); par[3] = ux[0]; par[4] = ux[1]; got |= 16; }
    void pair() { char nm[8]; snprintf(nm, 8, "pair%d", kp); double e[10]; for (int i = 0; i < 10; i++) e[i] = std::ldexp(1.0, ex[i]); tube(SYS[nm], par, e, cen, iv, true, 2, x, Y); }
};
static long NT = 0, NR = 0, NP = 0, NL = 0; static size_t BR = 0, BP = 0;
static std::string SK;      // the skeleton
static void pack_text(const std::string& name, const std::string& t) {
    static State Q; Q.got = 0; bool nl = !t.empty() && t.back() == '\n'; std::string o = (nl ? "== " : "=! ") + name + "\n"; NT++;
    for (size_t a = 0; a < t.size();) {
        size_t b = t.find('\n', a); if (b == std::string::npos) b = t.size(); std::string l = t.substr(a, b - a); a = b + 1; Q.see(l); bool own = false; size_t z = CO.buf.size();
        if (!l.compare(0, strlen(RL), RL) && (Q.got & 1) && Q.root_read(l, own) && Q.root_line(own) == l) { Q.root(own); l = std::string(own ? "@R " : "@r ") + Q.rad[0] + " " + Q.rad[1]; NR++; BR += CO.buf.size() - z; }
        else if (!l.compare(0, strlen(TQ), TQ) && Q.got == 31 && Q.tube_read(l) && Q.tube_line() == l) { Q.pair(); l = "@t"; for (auto& r : Q.rad) l += " " + r; NP++; BP += CO.buf.size() - z; }
        else if (l.size() > 3000) NL++;
        if (l.compare(0, 2, "==") == 0 || l.compare(0, 2, "=!") == 0 || (l[0] == '@' && l[1] != 'R' && l[1] != 'r' && l[1] != 't')) { fprintf(stderr, "a line of %s begins like a mark\n", name.c_str()); exit(6); }
        o += l; o += '\n';
    }
    SK += o;
}
static void words(const std::string& l, std::vector<std::string>& r) { r.clear(); size_t a = l.find(' '); while (a != std::string::npos) { size_t b = l.find(' ', a + 1); r.push_back(l.substr(a + 1, b == std::string::npos ? b : b - a - 1)); a = b; } }
// the code in bytes of 7 bits with the highest bit set, and back: so no byte of it looks like a letter
static void seven(const std::vector<uint8_t>& b, std::string& o) { unsigned a = 0; int n = 0; for (uint8_t q : b) { a |= (unsigned)q << n; n += 8; while (n >= 7) o += (char)(128 | (a & 127)), a >>= 7, n -= 7; } if (n) o += (char)(128 | a); }
static void eight(const std::string& o, std::vector<uint8_t>& b) { unsigned a = 0; int n = 0; for (char q : o) { a |= ((unsigned)(unsigned char)q & 127) << n; n += 7; if (n >= 8) b.push_back((uint8_t)a), a >>= 8, n -= 8; } }
static void tar_out(const std::string& n, const std::string& t) {
    char h[512]; memset(h, 0, 512); if (n.size() > 99) { fprintf(stderr, "name too long\n"); exit(7); } memcpy(h, n.data(), n.size()); strcpy(h + 100, "0000644"); strcpy(h + 108, "0000000"); strcpy(h + 116, "0000000"); snprintf(h + 124, 12, "%011lo", (unsigned long)t.size()); strcpy(h + 136, "00000000000"); memset(h + 148, ' ', 8); h[156] = '0'; memcpy(h + 257, "ustar\00000", 8);
    unsigned s = 0; for (int i = 0; i < 512; i++) s += (unsigned char)h[i]; snprintf(h + 148, 8, "%06o", s); fwrite(h, 1, 512, stdout); fwrite(t.data(), 1, t.size(), stdout); static const char z[512] = {0}; if (t.size() % 512) fwrite(z, 1, 512 - t.size() % 512, stdout);
}
int main(int c, char** v) {
    if (c < 3) { fprintf(stderr, "pair_texts pack|unpack SYSTEMS\n"); return 2; } init(); bool pk = !strcmp(v[1], "pack");
    { FILE* f = fopen(v[2], "r"); if (!f) return 2; char t[64], nm[64]; int k, n; while (fscanf(f, " %63s %63s %d %d", t, nm, &k, &n) == 4) { Prog& P = SYS[nm]; P.n = n; for (int i = 0; i < k; i++) { Ins q; if (fscanf(f, " %c %d %d %lf %lf", &q.o, &q.x, &q.y, &q.c, &q.d) != 5) return 2; P.p.push_back(q); } char o; if (fscanf(f, " %c", &o) != 1 || o != 'O') return 2; P.out.resize(n); for (int& q : P.out) if (fscanf(f, "%d", &q) != 1) return 2; study(P); } fclose(f); }
    MO = new Model; setvbuf(stdout, nullptr, _IOFBF, 1 << 20);
    if (pk) {
        CO.start(true); char h[512]; std::string lname;
        while (fread(h, 1, 512, stdin) == 512) {
            if (!h[0]) continue; size_t n = strtoul(std::string(h + 124, 12).c_str(), nullptr, 8); std::string d(n, 0), nm(h, strnlen(h, 100)); if (n && fread(&d[0], 1, n, stdin) != n) return 5; char z[512]; if (n % 512 && fread(z, 1, 512 - n % 512, stdin) != 512 - n % 512) return 5;
            if (h[156] == 'L') { lname = d.c_str(); continue; } if (!memcmp(h + 257, "ustar\0", 6) && h[345]) nm = std::string(h + 345, strnlen(h + 345, 155)) + "/" + nm; if (!lname.empty()) nm = lname, lname.clear(); if (h[156] != '0' && h[156] != 0) continue; if (!nm.compare(0, 2, "./")) nm = nm.substr(2); pack_text(nm, d);
        }
        CO.finish(); std::string o; seven(CO.buf, o); printf("@@ %zu\n", o.size()); fwrite(o.data(), 1, o.size(), stdout); fwrite(SK.data(), 1, SK.size(), stdout);
        fprintf(stderr, "PACKED texts %ld roots %ld (%zu bytes) pair tubes %ld (%zu bytes) long lines kept %ld numbers %zu bytes\n", NT, NR, BR, NP, BP, NL, CO.buf.size());
    } else {
        size_t k = 0; if (scanf("@@ %zu", &k) != 1 || getchar() != '\n') { fprintf(stderr, "this is no block\n"); return 5; } std::string o(k, 0); if (fread(&o[0], 1, k, stdin) != k) return 5; eight(o, CO.buf); CO.start(false);
        State Q; std::string name, text; bool nl = true; char* l = nullptr; size_t z = 0; ssize_t n; auto done = [&]() { if (!name.empty()) { if (!nl && !text.empty()) text.pop_back(); tar_out(name, text); NT++; } };
        while ((n = getline(&l, &z, stdin)) > 0) {
            std::string s(l, n); if (s.back() == '\n') s.pop_back(); if (!s.compare(0, 3, "== ") || !s.compare(0, 3, "=! ")) { done(); nl = s[1] == '='; name = s.substr(3); text.clear(); Q.got = 0; continue; }
            if (s[0] == '@') { bool own = s[1] == 'R'; if (s[1] == 't') { Q.cen = none(10); Q.iv = none(100); words(s, Q.rad); if (Q.rad.size() != 10 || Q.got != 31) return 6; Q.pair(); s = Q.tube_line(); } else { Q.cen = none(2); Q.iv = none(4); words(s, Q.rad); if (Q.rad.size() != 2) return 6; Q.root(own); s = Q.root_line(own); } } else Q.see(s);
            text += s; text += '\n';
        }
        done(); if (CO.at != CO.buf.size()) { fprintf(stderr, "the numbers do not end where the skeleton ends\n"); return 5; } static const char e[1024] = {0}; fwrite(e, 1, 1024, stdout); fprintf(stderr, "UNPACKED texts %ld\n", NT);
    }
    return fflush(stdout) ? 5 : 0;
}
