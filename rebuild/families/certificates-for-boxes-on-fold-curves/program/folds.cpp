// folds.cpp : writes the files F<n> (packed certificates for small boxes on a fold curve) out of a small table.
//
// A file holds at most 128 certificates; a certificate is 219 whole numbers, packed into one number N: the lowest 8 bits are the width w, then come w bits for every number, its sign in the lowest bit.
// The 219 numbers are in units of 2^-80:
//     0 ..   3   centre and half width of the box in x2, centre and half width in x3
//     4          which of the two unknowns W2, W3 serves as the parameter (0: W2, 1: W3)
//     5 ..  11   the parameter over the box, w = w0 + w0u u + w0v v + rT tau with |u|, |v|, |tau| <= 1 (w0, w0u, w0v complex, rT real)
//    12 .. 125   the other unknown W and v02, v12, v03, v13, v23 as polynomials in u, v, tau (1, u, v, tau, tau^2, tau^3, tau^4, u tau, v tau): nine complex coefficients and an error each
//   126 .. 197   approximate inverse of the 6 x 6 derivative at the centre of the box
//   198, 199     radius of the enclosure and radius of the tube
//   200 .. 205   six weights
//   206          the kind of the last test
//   207 .. 218   six complex multipliers
// Box, parameter map and kind are given (table). Everything else follows: the six equations F0 .. F5 = 0 are solved at 21 points of the box, a least squares fit gives the polynomials, the inverse
// and the multipliers come from the derivative, and the weights and radii come from the residual in exact whole numbers. The first computation was done in ordinary floating point numbers, so
// its results carry rounding errors. Here all is computed to about 30 digits, and the table keeps, for every number, the rounding error of the first computation in units of its last place.
//
// All floating point operations below are plain IEEE double operations in the written order (compile with -ffp-contract=off), so the result is the same on every machine.
//
//   folds write MODULE < group        the text of one file on standard output
//   folds all DIR < group             every file of a group under DIR
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <string>
#include <vector>
#include <algorithm>
#include <sys/stat.h>
typedef __int128 I; typedef unsigned __int128 U; typedef uint64_t u64; typedef uint8_t u8;

// ---------------------------------------------------------------- numbers of twice the length of a double
struct D { double h, l; D() : h(0), l(0) {} D(double a) : h(a), l(0) {} D(double a, double b) : h(a), l(b) {} };
static inline D quick(double a, double b) { double s = a + b; return D(s, b - (s - a)); }
static inline D two(double a, double b) { double s = a + b, t = s - a; return D(s, (a - (s - t)) + (b - t)); }
static inline D prod(double a, double b) { double p = a * b; return D(p, std::fma(a, b, -p)); }
static inline D operator-(D a) { return D(-a.h, -a.l); }
static inline D operator+(D a, D b) { D s = two(a.h, b.h), t = two(a.l, b.l); s.l += t.h; s = quick(s.h, s.l); s.l += t.l; return quick(s.h, s.l); }
static inline D operator-(D a, D b) { return a + (-b); }
static inline D operator*(D a, D b) { D p = prod(a.h, b.h); p.l += a.h * b.l + a.l * b.h; return quick(p.h, p.l); }
static inline D operator/(D a, D b) { double q = a.h / b.h; D r = a - b * D(q); double q2 = r.h / b.h; r = r - b * D(q2); double q3 = r.h / b.h; D s = quick(q, q2); return s + D(q3); }
template <class T> struct Cx { T r, i; };
typedef Cx<double> Z; typedef Cx<D> C;
template <class T> static inline Cx<T> operator+(Cx<T> a, Cx<T> b) { return {a.r + b.r, a.i + b.i}; }
template <class T> static inline Cx<T> operator-(Cx<T> a, Cx<T> b) { return {a.r - b.r, a.i - b.i}; }
template <class T> static inline Cx<T> operator*(Cx<T> a, Cx<T> b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
template <class T> static inline Cx<T> neg(Cx<T> a) { return {-a.r, -a.i}; }
template <class T> static inline Cx<T> scale(T k, Cx<T> a) { return {k * a.r, k * a.i}; }
static inline Z over(Z a, Z b) { double n = b.r * b.r + b.i * b.i; return {(a.r * b.r + a.i * b.i) / n, (a.i * b.r - a.r * b.i) / n}; }
static inline double size1(Z a) { return std::fabs(a.r) + std::fabs(a.i); }
static inline Z low(C a) { return {a.r.h, a.i.h}; }
static inline C up(Z a) { return {D(a.r), D(a.i)}; }

// ---------------------------------------------------------------- the equations F0 .. F5 and their derivatives by W2, W3, v02, v12, v03, v13, v23
template <class T> static void equations(Cx<T> W2, Cx<T> W3, const Cx<T> *v, T x2, T x3, Cx<T> *F, Cx<T> (*J)[7]) {
    Cx<T> i1 = {T(0.0), T(1.0)}, m1 = {T(0.0), T(-1.0)}, a2 = {-x2, T(1.0)}, b2 = {-x2, T(-1.0)}, a3 = {-x3, T(1.0)}, b3 = {-x3, T(-1.0)}; T x23 = x2 - x3, half = T(0.5), four = T(4.0);
    Cx<T> L02 = a2 * (i1 - W2), L12 = b2 * (m1 - W2), L03 = a3 * (i1 - W3), L13 = b3 * (m1 - W3), L23 = scale(x23, W2 - W3);
    Cx<T> s02 = v[0] * v[0], s12 = v[1] * v[1], s03 = v[2] * v[2], s13 = v[3] * v[3], s23 = v[4] * v[4], a = s02 * v[0], b = s12 * v[1], c = s03 * v[2], d = s13 * v[3];
    Cx<T> A = W2 - W3; A.r = A.r - x2 + x3; Cx<T> B = scale(x3, W2) - scale(x2, W3), iB = {-B.i, B.r}, d0 = scale(half, A - iB), d1 = scale(half, A + iB);
    F[0] = s02 * L02; F[1] = s12 * L12; F[2] = s03 * L03; F[3] = s13 * L13; F[4] = s23 * L23; for (int k = 0; k < 5; k++) F[k].r = F[k].r + four;
    F[5] = d1 * (a - c) - d0 * (b - d);
    if (!J) return;
    Cx<T> z = {T(0.0), T(0.0)}; for (int p = 0; p < 6; p++) for (int q = 0; q < 7; q++) J[p][q] = z;
    T h2 = half * x2, h3 = half * x3, two_ = T(2.0), three = T(3.0); Cx<T> e02 = {half, -h3}, e03 = {-half, h2}, e12 = {half, h3}, e13 = {-half, -h2};
    J[0][0] = neg(s02 * a2); J[0][2] = scale(two_, v[0] * L02); J[1][0] = neg(s12 * b2); J[1][3] = scale(two_, v[1] * L12); J[2][1] = neg(s03 * a3); J[2][4] = scale(two_, v[2] * L03);
    J[3][1] = neg(s13 * b3); J[3][5] = scale(two_, v[3] * L13); J[4][0] = scale(x23, s23); J[4][1] = neg(J[4][0]); J[4][6] = scale(two_, v[4] * L23);
    J[5][0] = e12 * (a - c) - e02 * (b - d); J[5][1] = e13 * (a - c) - e03 * (b - d); J[5][2] = scale(three, d1 * s02); J[5][3] = neg(scale(three, d0 * s12)); J[5][4] = neg(scale(three, d1 * s03)); J[5][5] = scale(three, d0 * s13);
}
struct Lin {   // a 6 x 6 system with complex coefficients, largest pivot of every column
    Z a[6][6]; int p[6];
    bool factor() {
        for (int k = 0; k < 6; k++) {
            int q = k; for (int r = k + 1; r < 6; r++) if (size1(a[r][k]) > size1(a[q][k])) q = r;
            p[k] = q; if (!(size1(a[q][k]) > 0)) return false;
            if (q != k) for (int c = 0; c < 6; c++) std::swap(a[q][c], a[k][c]);
            for (int r = k + 1; r < 6; r++) { a[r][k] = over(a[r][k], a[k][k]); for (int c = k + 1; c < 6; c++) a[r][c] = a[r][c] - a[r][k] * a[k][c]; }
        }
        return true;
    }
    void solve(Z *b) const {
        for (int k = 0; k < 6; k++) if (p[k] != k) std::swap(b[k], b[p[k]]);
        for (int k = 0; k < 6; k++) for (int c = 0; c < k; c++) b[k] = b[k] - a[k][c] * b[c];
        for (int k = 5; k >= 0; k--) { for (int c = k + 1; c < 6; c++) b[k] = b[k] - a[k][c] * b[c]; b[k] = over(b[k], a[k][k]); }
    }
};
static const int COL[2][6] = {{1, 2, 3, 4, 5, 6}, {0, 2, 3, 4, 5, 6}};
template <class T> static void at(bool par3, Cx<T> w, const Cx<T> *u, double x2, double x3, Cx<T> *F, Cx<T> (*J)[7]) { equations<T>(par3 ? u[0] : w, par3 ? w : u[0], u + 1, T(x2), T(x3), F, J); }
static bool root(bool par3, Z w, double x2, double x3, const Z *start, C *out) {   // the zero near start: Newton steps, the last two with residuals of double length
    Z u[6], F[6], J[6][7]; Lin L; for (int k = 0; k < 6; k++) u[k] = start[k];
    int it = 0; double m = 1;
    for (; it < 60 && m > 1e-11; it++) {
        at<double>(par3, w, u, x2, x3, F, J); for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++) L.a[r][c] = J[r][COL[par3][c]];
        if (!L.factor()) return false;
        L.solve(F); m = 0; for (int k = 0; k < 6; k++) { u[k] = u[k] - F[k]; m = std::max(m, size1(F[k])); }
        if (!(m < 10)) return false;
    }
    if (!(m <= 1e-11)) return false;
    for (int k = 0; k < 6; k++) out[k] = up(u[k]);
    for (int s = 0; s < 3; s++) {
        C G[6]; Z g[6]; for (int k = 0; k < 6; k++) u[k] = low(out[k]);
        if (s < 2) { at<double>(par3, w, u, x2, x3, F, J); for (int r = 0; r < 6; r++) for (int c = 0; c < 6; c++) L.a[r][c] = J[r][COL[par3][c]]; if (!L.factor()) return false; }
        at<D>(par3, up(w), out, x2, x3, G, nullptr); for (int k = 0; k < 6; k++) g[k] = low(G[k]);
        L.solve(g); for (int k = 0; k < 6; k++) out[k] = out[k] - up(g[k]);
    }
    return true;
}

// ---------------------------------------------------------------- the 21 points and the fit
static double PT[21][4]; static C FIT[9][21];
static void prepare() {
    static const double c1 = 0x1.33bb9d71f593bp-1, c2 = 0x1.33bb9d71f593ap-1, c3 = 0x1.33bb9d71f593cp-1, c4 = 0x1.33bb9d71f5939p-1, one = 0x1.b333333333333p-1;
    static const double ring[8][2] = {{one, 0}, {c1, c2}, {0x1.e00da8a0902d8p-55, one}, {-c2, c1}, {-one, 0x1.e00da8a0902d8p-54}, {-c3, -c2}, {-0x1.680a3e786c222p-53, -one}, {c4, -c3}};
    int n = 0; auto put = [&](double u, double v, double r, double i) { PT[n][0] = u; PT[n][1] = v; PT[n][2] = r; PT[n][3] = i; n++; };
    put(0, 0, 0, 0); for (int k = 0; k < 8; k++) put(0, 0, ring[k][0], ring[k][1]);
    for (int s = -1; s <= 1; s += 2) { put(s, 0, 0, 0); put(s, 0, 0.5, 0); put(s, 0, -0.5, 0); }
    for (int s = -1; s <= 1; s += 2) { put(0, s, 0, 0); put(0, s, 0.5, 0); put(0, s, -0.5, 0); }
    C V[21][9];
    for (int p = 0; p < 21; p++) {
        Z t = {PT[p][2], PT[p][3]}, t2 = t * t, t3 = t * t2, t4 = t2 * t2, u = {PT[p][0], 0}, v = {PT[p][1], 0}, o = {1, 0}; Z row[9] = {o, u, v, t, t2, t3, t4, scale(PT[p][0], t), scale(PT[p][1], t)};
        for (int k = 0; k < 9; k++) V[p][k] = up(row[k]);
    }
    C M[9][9 + 21];   // normal equations: (V* V) FIT = V*
    for (int a = 0; a < 9; a++) {
        for (int b = 0; b < 9; b++) { C s = up({0, 0}); for (int p = 0; p < 21; p++) { C q = V[p][a]; q.i = -q.i; s = s + q * V[p][b]; } M[a][b] = s; }
        for (int p = 0; p < 21; p++) { C q = V[p][a]; q.i = -q.i; M[a][9 + p] = q; }
    }
    for (int k = 0; k < 9; k++) {
        int q = k; for (int r = k + 1; r < 9; r++) if (size1(low(M[r][k])) > size1(low(M[q][k]))) q = r;
        if (q != k) for (int c = 0; c < 30; c++) std::swap(M[q][c], M[k][c]);
        D nn = M[k][k].r * M[k][k].r + M[k][k].i * M[k][k].i; C inv = {M[k][k].r / nn, -(M[k][k].i / nn)};
        for (int c = 0; c < 30; c++) M[k][c] = M[k][c] * inv;
        for (int r = 0; r < 9; r++) if (r != k) { C f = M[r][k]; for (int c = 0; c < 30; c++) M[r][c] = M[r][c] - f * M[k][c]; }
    }
    for (int k = 0; k < 9; k++) for (int p = 0; p < 21; p++) FIT[k][p] = M[k][9 + p];
}

// ---------------------------------------------------------------- whole numbers in units of 2^-80
static inline int bits(U a) { u64 h = (u64)(a >> 64), l = (u64)a; return h ? 128 - __builtin_clzll(h) : l ? 64 - __builtin_clzll(l) : 0; }
static double real(I a) {   // a / 2^80, rounded once to the nearest double (ties to even)
    bool n = a < 0; U x = n ? -(U)a : (U)a; int L = bits(x); double r;
    if (L <= 53) r = (double)(u64)x; else { int s = L - 53; U q = x >> s, rest = x & (((U)1 << s) - 1), h = (U)1 << (s - 1); if (rest > h || (rest == h && (q & 1))) q++; r = std::ldexp((double)(u64)q, s); }
    r = std::ldexp(r, -80); return n ? -r : r;
}
static I whole(double a) { return (I)std::nearbyint(a); }
static I nearest(D x) { double a = std::ldexp(x.h, 80), b = std::ldexp(x.l, 80); if (std::fabs(a) >= 9007199254740992.0) return (I)a + whole(b); double r = std::nearbyint(a); return (I)r + whole((a - r) + b); }
static bool usable(D x) { return std::fabs(x.h) < 1e12; }
struct Wide { U lo; I hi; Wide() : lo(0), hi(0) {} };   // 256 bits, signed
static inline void addmul(Wide &w, I a, I b, bool minus = false) {
    bool n = ((a < 0) != (b < 0)) != minus; U x = a < 0 ? -(U)a : (U)a, y = b < 0 ? -(U)b : (U)b; u64 x0 = (u64)x, x1 = (u64)(x >> 64), y0 = (u64)y, y1 = (u64)(y >> 64);
    U p = (U)x0 * y0, q = (U)x0 * y1, r = (U)x1 * y0, s = (U)x1 * y1, m = (p >> 64) + (u64)q + (u64)r, lo = (m << 64) | (u64)p, hi = s + (q >> 64) + (r >> 64) + (m >> 64);
    if (n) { lo = ~lo + 1; hi = ~hi + (lo == 0); }
    U t = w.lo + lo; w.hi = (I)((U)w.hi + hi + (t < lo)); w.lo = t;
}
static inline I down(const Wide &w) { return (I)(((U)w.hi << 48) | (w.lo >> 80)); }                       // floor(w / 2^80)
static inline I roof(const Wide &w) { I d = down(w); return (w.lo & (((U)1 << 80) - 1)) ? d + 1 : d; }     // ceiling
struct K { I r, i; };
static inline K operator+(K a, K b) { return {a.r + b.r, a.i + b.i}; }
static inline K operator-(K a, K b) { return {a.r - b.r, a.i - b.i}; }
static inline K operator-(K a) { return {-a.r, -a.i}; }
static inline K operator*(K a, K b) { Wide x, y; addmul(x, a.r, b.r); addmul(x, a.i, b.i, true); addmul(y, a.r, b.i); addmul(y, a.i, b.r); return {down(x), down(y)}; }
static inline K times(int k, K a) { return {k * a.r, k * a.i}; }
static inline K turn(K a) { return {-a.i, a.r}; }                  // times i
static inline K halve(K a) { return {a.r >> 1, a.i >> 1}; }        // floor
static inline I norm(K a) { return (a.r < 0 ? -a.r : a.r) + (a.i < 0 ? -a.i : a.i); }
static const I ONE = (I)1 << 80; static const K KI = {0, ONE}, KM = {0, -ONE}, K0 = {0, 0};
// polynomials 1, u, v, tau, tau^2, tau^3, tau^4, u tau, v tau with an error
struct Pol { K a[9]; I e; };
static Pol pol(K c0, K c1, K c2, K c3) { Pol p; for (int k = 0; k < 9; k++) p.a[k] = K0; p.a[0] = c0; p.a[1] = c1; p.a[2] = c2; p.a[3] = c3; p.e = 0; return p; }
static Pol operator+(const Pol &p, const Pol &q) { Pol r; for (int k = 0; k < 9; k++) r.a[k] = p.a[k] + q.a[k]; r.e = p.e + q.e; return r; }
static Pol operator-(const Pol &p, const Pol &q) { Pol r; for (int k = 0; k < 9; k++) r.a[k] = p.a[k] - q.a[k]; r.e = p.e + q.e; return r; }
static Pol from(K c, const Pol &p) { Pol r; for (int k = 0; k < 9; k++) r.a[k] = -p.a[k]; r.a[0] = c - p.a[0]; r.e = p.e; return r; }
static Pol plus(const Pol &p, K c) { Pol r = p; r.a[0] = r.a[0] + c; return r; }
static Pol turn(const Pol &p) { Pol r; for (int k = 0; k < 9; k++) r.a[k] = turn(p.a[k]); r.e = p.e; return r; }
static Pol halve(const Pol &p) { Pol r; for (int k = 0; k < 9; k++) r.a[k] = halve(p.a[k]); r.e = ((p.e + 1) >> 1) + 9; return r; }
static Pol operator*(const Pol &p, const Pol &q) {
    static const int T[9][5][2] = {{{0, 0}}, {{0, 1}, {1, 0}}, {{0, 2}, {2, 0}}, {{0, 3}, {3, 0}}, {{0, 4}, {3, 3}, {4, 0}}, {{0, 5}, {3, 4}, {4, 3}, {5, 0}}, {{0, 6}, {3, 5}, {4, 4}, {5, 3}, {6, 0}}, {{0, 7}, {1, 3}, {3, 1}, {7, 0}}, {{0, 8}, {2, 3}, {3, 2}, {8, 0}}};
    static const int N[9] = {1, 2, 2, 2, 3, 4, 5, 4, 4}; Pol r;
    for (int k = 0; k < 9; k++) { Wide x, y; for (int t = 0; t < N[k]; t++) { K a = p.a[T[k][t][0]], b = q.a[T[k][t][1]]; addmul(x, a.r, b.r); addmul(x, a.i, b.i, true); addmul(y, a.r, b.i); addmul(y, a.i, b.r); } r.a[k] = {down(x), down(y)}; }
    I n[9], m[9], bp = 0, bq = 0; for (int k = 0; k < 9; k++) { n[k] = norm(p.a[k]); m[k] = norm(q.a[k]); bp += n[k]; bq += m[k]; }
    I s7 = m[1] + m[2] + m[4] + m[5] + m[6] + m[7] + m[8], s8 = s7 + m[3]; Wide w;
    addmul(w, n[1] + n[2] + n[5], s7); addmul(w, n[3], m[6] + m[7] + m[8]); addmul(w, n[4], m[1] + m[2] + m[5] + m[6] + m[7] + m[8]); addmul(w, n[6] + n[7] + n[8], s8);
    addmul(w, bp, q.e); addmul(w, bq, p.e); addmul(w, p.e, q.e); r.e = roof(w) + 18; return r;
}
static Pol times(K c, const Pol &p) { Pol r; for (int k = 0; k < 9; k++) r.a[k] = c * p.a[k]; Wide w; addmul(w, norm(c), p.e); r.e = roof(w) + 18; return r; }

// ---------------------------------------------------------------- the parts of a certificate f[0 .. 218]
static inline K at2(const I *f, int k) { return {f[k], f[k + 1]}; }
static bool fitted(const I *f, const Z *start, D (*c)[9][2], D (*Y)[6][2]) {   // the polynomials and the inverse
    double x2 = real(f[0]), h2 = real(f[1]), x3 = real(f[2]), h3 = real(f[3]), rT = real(f[11]); bool par3 = f[4] != 0; Z w0 = {real(f[5]), real(f[6])}, wu = {real(f[7]), real(f[8])}, wv = {real(f[9]), real(f[10])};
    C g[21][6]; if (!root(par3, w0, x2, x3, start, g[0])) return false;
    Z s[6]; for (int k = 0; k < 6; k++) s[k] = low(g[0][k]);
    for (int p = 1; p < 21; p++) {
        double u = PT[p][0], v = PT[p][1]; Z t = {PT[p][2], PT[p][3]}, b = {w0.r + wu.r * u + wv.r * v, w0.i + wu.i * u + wv.i * v}, w = {b.r + rT * t.r, b.i + rT * t.i}, m = {b.r + 0.5 * rT * t.r, b.i + 0.5 * rT * t.i}, q[6]; for (int k = 0; k < 6; k++) q[k] = s[k];
        double a = x2 + h2 * u, e = x3 + h3 * v;
        if (t.r != 0 || t.i != 0) { C mid[6]; if (root(par3, m, a, e, s, mid)) for (int k = 0; k < 6; k++) q[k] = low(mid[k]); }
        if (!root(par3, w, a, e, q, g[p])) return false;
    }
    for (int j = 0; j < 6; j++) for (int k = 0; k < 9; k++) { C z = up({0, 0}); for (int p = 0; p < 21; p++) z = z + FIT[k][p] * g[p][j]; c[j][k][0] = z.r; c[j][k][1] = z.i; }
    C F[6], J[6][7]; at<D>(par3, up(w0), g[0], x2, x3, F, J); Lin L; for (int r = 0; r < 6; r++) for (int k = 0; k < 6; k++) L.a[r][k] = low(J[r][COL[par3][k]]);
    if (!L.factor()) return false;
    for (int k = 0; k < 6; k++) {   // column k of the inverse, refined twice
        Z b[6]; for (int r = 0; r < 6; r++) b[r] = {r == k ? 1.0 : 0.0, 0.0};
        L.solve(b); C x[6]; for (int r = 0; r < 6; r++) x[r] = up(b[r]);
        for (int n = 0; n < 2; n++) { for (int r = 0; r < 6; r++) { C z = up({r == k ? 1.0 : 0.0, 0.0}); for (int q = 0; q < 6; q++) z = z - J[r][COL[par3][q]] * x[q]; b[r] = low(z); } L.solve(b); for (int r = 0; r < 6; r++) x[r] = x[r] + up(b[r]); }
        for (int r = 0; r < 6; r++) { Y[r][k][0] = x[r].r; Y[r][k][1] = x[r].i; }
    }
    for (int j = 0; j < 6; j++) for (int k = 0; k < 9; k++) if (!usable(c[j][k][0]) || !usable(c[j][k][1])) return false;
    for (int j = 0; j < 6; j++) for (int k = 0; k < 6; k++) if (!usable(Y[j][k][0]) || !usable(Y[j][k][1])) return false;
    return true;
}
static bool multipliers(const I *f, D (*lam)[2]) {   // the row of the seventh equation through the inverse, at the centre values of the polynomials
    K x2 = {f[0], 0}, x3 = {f[2], 0}, w = at2(f, 5), v[7]; bool par3 = f[4] != 0; v[par3 ? 1 : 0] = w; v[par3 ? 0 : 1] = at2(f, 12); for (int k = 1; k < 6; k++) v[k + 1] = at2(f, 12 + 19 * k);
    K W2 = v[0], W3 = v[1], a2 = KI - x2, b2 = KM - x2, a3 = KI - x3, b3 = KM - x3, x23 = x2 - x3, L02 = a2 * (KI - W2), L12 = b2 * (KM - W2), L03 = a3 * (KI - W3), L13 = b3 * (KM - W3), L23 = x23 * (W2 - W3);
    K s02 = v[2] * v[2], s12 = v[3] * v[3], s03 = v[4] * v[4], s13 = v[5] * v[5], s23 = v[6] * v[6], a = s02 * v[2], b = s12 * v[3], c = s03 * v[4], d = s13 * v[5], e = s23 * v[6];
    K A = W2 - W3 - x2 + x3, iB = turn(x3 * W2 - x2 * W3), d0 = halve(A - iB), d1 = halve(A + iB), one = {ONE, 0}, e12 = halve(turn(x3) + one), e02 = halve(one - turn(x3)), e13 = halve(-one - turn(x2)), e03 = halve(turn(x2) - one);
    K J[7][7]; for (auto &r : J) for (auto &q : r) q = K0;
    J[0][0] = -(s02 * a2); J[0][2] = times(2, v[2]) * L02; J[1][0] = -(s12 * b2); J[1][3] = times(2, v[3]) * L12; J[2][1] = -(s03 * a3); J[2][4] = times(2, v[4]) * L03; J[3][1] = -(s13 * b3); J[3][5] = times(2, v[5]) * L13;
    J[4][0] = s23 * x23; J[4][1] = -J[4][0]; J[4][6] = times(2, v[6]) * L23; J[5][0] = e12 * (a - c) - e02 * (b - d); J[5][1] = e13 * (a - c) - e03 * (b - d);
    J[5][2] = d1 * times(3, s02); J[5][3] = -(d0 * times(3, s12)); J[5][4] = -(d1 * times(3, s03)); J[5][5] = d0 * times(3, s13);
    K N = d1 * a - d0 * b, S = a + d - e - one, q = a * d - e, n2 = e12 * a - e02 * b, n3 = e13 * a - e03 * b;
    J[6][0] = turn(x3) * q - n2 * S; J[6][1] = (-turn(x2)) * q - n3 * S; J[6][2] = (iB * d - d1 * S - N) * times(3, s02); J[6][3] = (d0 * S) * times(3, s12); J[6][5] = (iB * a - N) * times(3, s13); J[6][6] = (N - iB) * times(3, s23);
    Z M[6][6], j6[6]; Lin L; for (int i = 0; i < 6; i++) { for (int j = 0; j < 6; j++) { K z = J[j][COL[par3][i]]; M[i][j] = {real(z.r), real(z.i)}; L.a[i][j] = M[i][j]; } K z = J[6][COL[par3][i]]; j6[i] = {real(z.r), real(z.i)}; }
    if (!L.factor()) return false;
    Z t[6]; for (int i = 0; i < 6; i++) t[i] = j6[i];
    L.solve(t); C x[6]; for (int i = 0; i < 6; i++) x[i] = up(t[i]);
    for (int n = 0; n < 2; n++) { for (int i = 0; i < 6; i++) { C z = up(j6[i]); for (int j = 0; j < 6; j++) z = z - up(M[i][j]) * x[j]; t[i] = low(z); } L.solve(t); for (int i = 0; i < 6; i++) x[i] = x[i] + up(t[i]); }
    for (int i = 0; i < 6; i++) { lam[i][0] = x[i].r; lam[i][1] = x[i].i; if (!usable(x[i].r) || !usable(x[i].i)) return false; }
    return true;
}
static void residual(const I *f, I *y) {   // norms of the six rows of (inverse times equations), exact with bounds for all rounding
    Pol u[6]; for (int j = 0; j < 6; j++) { for (int k = 0; k < 9; k++) u[j].a[k] = at2(f, 12 + 19 * j + 2 * k); u[j].e = f[12 + 19 * j + 18]; }
    Pol x2 = pol({f[0], 0}, {f[1], 0}, K0, K0), x3 = pol({f[2], 0}, K0, {f[3], 0}, K0), w = pol(at2(f, 5), at2(f, 7), at2(f, 9), {f[11], 0}); bool par3 = f[4] != 0; const Pol &W2 = par3 ? u[0] : w, &W3 = par3 ? w : u[0], &v02 = u[1], &v12 = u[2], &v03 = u[3], &v13 = u[4], &v23 = u[5];
    Pol s02 = v02 * v02, s12 = v12 * v12, s03 = v03 * v03, s13 = v13 * v13, s23 = v23 * v23, a = s02 * v02, b = s12 * v12, c = s03 * v03, d = s13 * v13, F[6]; K four = {4 * ONE, 0};
    F[0] = plus(s02 * (from(KI, x2) * from(KI, W2)), four); F[1] = plus(s12 * (from(KM, x2) * from(KM, W2)), four); F[2] = plus(s03 * (from(KI, x3) * from(KI, W3)), four); F[3] = plus(s13 * (from(KM, x3) * from(KM, W3)), four); F[4] = plus(s23 * ((x2 - x3) * (W2 - W3)), four);
    Pol A = W2 - W3 - x2 + x3, iB = turn(x3 * W2 - x2 * W3), d0 = halve(A - iB), d1 = halve(A + iB); F[5] = d1 * (a - c) - d0 * (b - d);
    for (int i = 0; i < 6; i++) { Pol s = times(at2(f, 126 + 12 * i), F[0]); for (int j = 1; j < 6; j++) s = s + times(at2(f, 126 + 12 * i + 2 * j), F[j]); y[i] = s.e; for (int k = 0; k < 9; k++) y[i] += norm(s.a[k]); }
}
static double ratio(I a, I b) {   // a / b for 0 < a <= b, rounded once
    I q = 0, r = a; int s = 0; if (a == b) return 1.0;
    while (bits((U)q) < 55) { r <<= 1; q <<= 1; if (r >= b) { r -= b; q |= 1; } s++; }
    I low2 = q & 3; q >>= 2; if (low2 > 2 || (low2 == 2 && (r != 0 || (q & 1)))) q++;
    return std::ldexp((double)(u64)q, 2 - s);
}
static I ceildiv(I a, I b) { I q = a / b, r = a % b; for (int k = 0; k < 80; k++) { r <<= 1; q <<= 1; if (r >= b) { r -= b; q |= 1; } } return r ? q + 1 : q; }   // ceiling of a 2^80 / b
static double plain(I a) { return std::ldexp(real(a), 80); }
static void weights(const I *f, const I *y, I *sc) {
    I n[6], top = 1; for (int k = 0; k < 6; k++) { n[k] = y[k] > 1 ? y[k] : 1; if (n[k] > top) top = n[k]; }
    for (int k = 0; k < 6; k++) { I t = whole(std::ldexp(ratio(n[k], top), 80)); sc[k] = t > ((I)1 << 40) ? t : (I)1 << 40; }
    if (f[206] == 1 || f[206] == 2) { sc[1] = sc[2] = std::max(sc[1], sc[2]); sc[3] = sc[4] = std::max(sc[3], sc[4]); }
}
static const double CM[4][2] = {{1.30, 2.2}, {1.55, 2.2}, {2.10, 2.2}, {1.30, 3.2}}; static const int FAC[8] = {1, 2, 4, 16, 64, 256, 1024, 4096};
static void radii(const I *y, const I *sc, int step, I *r) {
    I q = 0; for (int k = 0; k < 6; k++) q = std::max(q, ceildiv(y[k], sc[k]));
    I c = (I)(plain(q) * CM[step & 3][0]) + ((I)1 << 24); if (c < ((I)1 << 28)) c = (I)1 << 28;
    I t = (I)(plain(c) * CM[step & 3][1]), m = (c * 16) / 10 + 64; r[0] = c; r[1] = std::max(t, m) * FAC[step >> 2];
}

// ---------------------------------------------------------------- the table: what a certificate needs beside the computation
static const int NR = 192;
struct Item { int kind = 0, step = 0; bool par3 = false, coarse = false, rawsc = false, rawr = false; I head[11]; int64_t d[NR]; int32_t st[12]; I sc[6], r[2]; std::vector<std::pair<int, I>> ex; };
static inline int unit(I p, int extra) { int s = bits(p < 0 ? -(U)p : (U)p) - 53 - extra; return s > 0 ? s : 0; }
static inline I cut(I p, int s) { return s ? (p + ((I)1 << (s - 1))) >> s : p; }
struct Coder { bool make; Item *t; I *f; int n = 0;   // make: table from the numbers; otherwise numbers from the table
    void one(int k, I p, int extra) {
        int s = unit(p, extra); I q = cut(p, s);
        if (make) { I g = f[k]; if (!(g & (((I)1 << s) - 1))) { I d = (g >> s) - q; if (d < ((I)1 << 38) && d > -((I)1 << 38)) { t->d[n++] = (int64_t)d; return; } } t->d[n++] = 0; t->ex.push_back({k, g}); return; }
        f[k] = (q + t->d[n++]) << s; for (auto &e : t->ex) if (e.first == k) f[k] = e.second;
    } };
static bool pass(Item &t, I *f, const Z *before, bool make) {   // one certificate; before: the centre values of the certificate before it
    Coder K_{make, &t, f}; Z st[6]; for (int k = 0; k < 6; k++) st[k] = t.coarse ? Z{std::ldexp((double)t.st[2 * k], -20), std::ldexp((double)t.st[2 * k + 1], -20)} : before[k];
    D c[6][9][2], Y[6][6][2], lam[6][2]; if (!fitted(f, st, c, Y)) return false;
    bool sym = f[206] == 1 || f[206] == 2;
    for (int j = 0; j < 6; j++) {
        for (int k = 0; k < 9; k++) for (int z = 0; z < 2; z++) {
            int at = 12 + 19 * j + 2 * k + z; I p = nearest(c[j][k][z]); int extra = 0;
            if (sym) { if (j == 0 || j == 5) { if (z) p = 0; } else if (j == 1 || j == 3) extra = 1; else { p = f[at - 19]; if (z) p = -p; extra = 1; } }
            K_.one(at, p, extra);
        }
        int at = 12 + 19 * j + 18; if (make) { if (f[at] != 0) t.ex.push_back({at, f[at]}); } else { f[at] = 0; for (auto &e : t.ex) if (e.first == at) f[at] = e.second; }
    }
    for (int r = 0; r < 6; r++) for (int k = 0; k < 6; k++) for (int z = 0; z < 2; z++) K_.one(126 + 12 * r + 2 * k + z, nearest(Y[r][k][z]), 0);
    if (!multipliers(f, lam)) return false;
    for (int k = 0; k < 6; k++) for (int z = 0; z < 2; z++) K_.one(207 + 2 * k + z, nearest(lam[k][z]), 0);
    I y[6], sc[6], r[2]; residual(f, y); weights(f, y, sc);
    if (make) {
        t.rawsc = false; for (int k = 0; k < 6; k++) if (sc[k] != f[200 + k]) t.rawsc = true;
        for (int k = 0; k < 6; k++) t.sc[k] = f[200 + k];
        t.rawr = true; for (int s = 0; s < 32 && t.rawr; s++) { radii(y, f + 200, s, r); if (r[0] == f[198] && r[1] == f[199]) { t.step = s; t.rawr = false; } }
        t.r[0] = f[198]; t.r[1] = f[199];
    } else {
        for (int k = 0; k < 6; k++) f[200 + k] = t.rawsc ? t.sc[k] : sc[k];
        if (t.rawr) { f[198] = t.r[0]; f[199] = t.r[1]; } else { radii(y, f + 200, t.step, r); f[198] = r[0]; f[199] = r[1]; }
    }
    return true;
}
static void centres(const I *f, Z *z) { for (int k = 0; k < 6; k++) z[k] = {real(f[12 + 19 * k]), real(f[12 + 19 * k + 1])}; }

// ---------------------------------------------------------------- the packed number and the text
static std::string packed(const I *f) {
    U z[219]; int w = 1; for (int k = 0; k < 219; k++) { z[k] = f[k] >= 0 ? (U)f[k] << 1 : ((U)(-f[k]) << 1) - 1; w = std::max(w, bits(z[k])); }
    std::vector<u8> b((8 + 219 * w + 7) / 8 + 24, 0); b[0] = (u8)w;
    for (int k = 0; k < 219; k++) { size_t p = 8 + (size_t)w * k; U v = z[k]; int s = p & 7; size_t q = p >> 3; b[q] |= (u8)(v << s); v >>= 8 - s; for (q++; v; q++, v >>= 8) b[q] |= (u8)v; }
    size_t n = b.size(); while (n > 1 && !b[n - 1]) n--;
    static const char *H = "0123456789abcdef"; std::string s = "0x"; if (b[n - 1] >> 4) s += H[b[n - 1] >> 4];
    s += H[b[n - 1] & 15]; for (size_t k = n - 1; k-- > 0;) { s += H[b[k] >> 4]; s += H[b[k] & 15]; }
    return s;
}
static std::string text(const std::string &m, int form, const std::vector<std::string> &N) {
    static const char *HEAD[3] = {"import HpG354L.PackFPCV1\n", "import K4P2S.FastChkV1\nimport K4P2S.FoldLPackV1\n", "import K4P2S.FastChkV1\nimport HpG354L.PackFPCV1\n"}, *BY[3] = {"by decide +kernel", "K4P2S.FastChk.fpc_ok (by decide +kernel)", "K4P2S.FastChk.fpcO_ok (by decide +kernel)"};   // three forms of the text
    int n = (int)N.size(); bool L = form == 1; std::string ok = L ? "fpcOkL" : "fpcOk", by = BY[form], st = L ? "all_stepFL" : "all_stepF", s = HEAD[form]; s += "\nset_option Elab.async false\n\nnamespace " + m + "\nopen HpG354L.PackV1 HpG354L.PackV3 HpG354L.PackFPCV1" + (L ? " K4P2S.FoldLPack" : "") + "\n\nnoncomputable def D : List Nat := [";
    for (int k = 0; k < n; k++) { if (k) s += ",\n  "; s += N[k]; }
    s += "]\n\n"; for (int k = 0; k < n; k++) { std::string i = std::to_string(k); s += "theorem c" + i + " : " + ok + " (nthD D " + i + ") = true := " + by + "\n"; }
    s += "theorem e : (D.drop " + std::to_string(n) + ").all " + ok + " = true := by decide +kernel\nset_option maxRecDepth 100000 in\ntheorem ok : D.all " + ok + " = true :=\n  ";
    for (int k = 0; k < n; k++) { std::string i = std::to_string(k); s += st + " (D := D) (k := " + i + ") c" + i + " ("; }
    s += "e"; s += std::string(n, ')'); s += "\n\nend " + m + "\n"; return s;
}

// ---------------------------------------------------------------- a group: some files, as text (standard input, already unpacked)
//   file NAME ROWS FORM                      one line a file, in order
//   flags / steps / singles HEX              two digits a certificate: 1 par3 + 2 kind + 16 rough start + 32 own weights + 64 own radii; which radii passed; how many single numbers
//   box COLUMN PLACE HEX                     one digit a certificate: digit PLACE (0 the lowest) of column 0 .. 10: x2c, hw2, x3c, hw3 - hw2, w0, w0u, w0v, rT, all but the fourth as differences to the certificate before
//   rest COLUMN PLACE HEX                    the same for the 192 rounding errors: 108 of the polynomials, 72 of the inverse, 12 of the multipliers.  The sign is the lowest bit; lines of zeros are left out
//   starts / weights / radii / numbers HEX   12 numbers of 8 digits; 6 of 32; 2 of 32; the place (2 digits) and the number (32), in the order of the certificates that have them
struct File { std::string name; int rows, form; size_t first; };
static inline int digit(char c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
static U hexnum(const char *p, int n) { U z = 0; for (int k = 0; k < n; k++) z = z << 4 | (U)digit(p[k]); return z; }
static inline I unsign(U z) { return (z & 1) ? -(I)(z >> 1) - 1 : (I)(z >> 1); }
struct Group {
    std::vector<File> files; size_t n = 0; std::string flag, step, nex, sa, sc, sr, sx; std::vector<U> box; std::vector<u64> rest; std::vector<size_t> a, c, r, x;
    bool open(const std::vector<char> &d) {
        size_t p = 0, end = d.size();
        while (p < end) {
            size_t q = p; while (q < end && d[q] != '\n') q++;
            std::string w[4]; size_t i = p; int k = 0; bool plane = false;
            for (; k < 4 && i < q; k++) { size_t j = i; while (j < q && d[j] != ' ') j++; if (k == 3 && plane) { w[3].clear(); break; } if (k == 1 && !plane && w[0] != "file") { w[1].assign(&d[i], q - i); k = 2; break; } w[k].assign(&d[i], j - i); if (k == 0) plane = w[0] == "box" || w[0] == "rest"; i = j + 1; }
            if (w[0] == "file") { File f; f.name = w[1]; f.rows = atoi(w[2].c_str()); f.form = atoi(w[3].c_str()); f.first = n; n += f.rows; files.push_back(f); }
            else if (plane) {
                if (box.empty()) { box.assign(11 * n, 0); rest.assign((size_t)NR * n, 0); }
                size_t h = atoi(w[1].c_str()), s = 4 * atoi(w[2].c_str()); if (q - i != n) return false;
                if (w[0] == "box") { if (h >= 11 || s >= 128) return false; for (size_t t = 0; t < n; t++) box[t * 11 + h] |= (U)digit(d[i + t]) << s; } else { if (h >= (size_t)NR || s >= 64) return false; for (size_t t = 0; t < n; t++) rest[t * NR + h] |= (u64)digit(d[i + t]) << s; }
            } else { std::string *t = w[0] == "flags" ? &flag : w[0] == "steps" ? &step : w[0] == "singles" ? &nex : w[0] == "starts" ? &sa : w[0] == "weights" ? &sc : w[0] == "radii" ? &sr : w[0] == "numbers" ? &sx : nullptr; if (!t) return false; *t = w[1]; }
            p = q + 1;
        }
        if (flag.size() != 2 * n || step.size() != 2 * n || nex.size() != 2 * n || box.size() != 11 * n) return false;
        size_t na = 0, nc = 0, nr = 0, nx = 0;
        for (size_t k = 0; k < n; k++) { int f = (int)hexnum(&flag[2 * k], 2); a.push_back(na); c.push_back(nc); r.push_back(nr); x.push_back(nx); na += f >> 4 & 1; nc += f >> 5 & 1; nr += f >> 6 & 1; nx += (size_t)hexnum(&nex[2 * k], 2); }
        return sa.size() == 96 * na && sc.size() == 192 * nc && sr.size() == 64 * nr && sx.size() == 34 * nx;
    }
    void item(size_t k, Item &t) const {
        int f = (int)hexnum(&flag[2 * k], 2); t.par3 = f & 1; t.kind = f >> 1 & 7; t.coarse = f >> 4 & 1; t.rawsc = f >> 5 & 1; t.rawr = f >> 6 & 1; t.step = (int)hexnum(&step[2 * k], 2);
        for (int h = 0; h < 11; h++) t.head[h] = unsign(box[k * 11 + h]);
        for (int h = 0; h < NR; h++) t.d[h] = (int64_t)unsign(rest[k * NR + h]);
        if (t.coarse) for (int h = 0; h < 12; h++) t.st[h] = (int32_t)(uint32_t)hexnum(&sa[96 * a[k] + 8 * h], 8);
        if (t.rawsc) for (int h = 0; h < 6; h++) t.sc[h] = (I)hexnum(&sc[192 * c[k] + 32 * h], 32);
        if (t.rawr) for (int h = 0; h < 2; h++) t.r[h] = (I)hexnum(&sr[64 * r[k] + 32 * h], 32);
        t.ex.clear(); int m = (int)hexnum(&nex[2 * k], 2); for (int q = 0; q < m; q++) { const char *p = &sx[34 * (x[k] + q)]; t.ex.push_back({(int)hexnum(p, 2), (I)hexnum(p + 2, 32)}); }
    }
    bool write(const File &F, std::string &out) const {
        std::vector<std::string> N; Z before[6] = {}; I last[11] = {0}, f[219]; Item t;
        for (int q = 0; q < F.rows; q++) {
            item(F.first + q, t); for (int h = 0; h < 11; h++) last[h] = h == 3 ? t.head[3] : last[h] + t.head[h];   // differences to the certificate before; 3: the two half widths against each other
            f[0] = last[0]; f[1] = last[1]; f[2] = last[2]; f[3] = last[1] + last[3]; f[4] = t.par3; for (int h = 0; h < 7; h++) f[5 + h] = last[4 + h];
            f[206] = t.kind; if (!pass(t, f, before, false)) return false;
            centres(f, before); N.push_back(packed(f));
        }
        out = text(F.name, F.form, N); return true;
    }
};
#ifndef FOLDS_TABLE
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "folds write MODULE < group   |   folds all DIR < group\n"); return 2; }
    std::vector<char> d; static char buf[1 << 16]; size_t k; while ((k = fread(buf, 1, sizeof buf, stdin)) > 0) d.insert(d.end(), buf, buf + k);
    Group g; if (!g.open(d)) { fprintf(stderr, "folds: the group is not complete\n"); return 1; }
    prepare(); std::string s; int done = 0;
    for (auto &f : g.files) {
        if (!strcmp(argv[1], "write")) { if (f.name != argv[2]) continue; if (!g.write(f, s)) return 1; fwrite(s.data(), 1, s.size(), stdout); return fflush(stdout) ? 1 : 0; }
        if (!g.write(f, s)) { fprintf(stderr, "folds: %s fails\n", f.name.c_str()); return 1; }
        std::string p = argv[2]; for (size_t i = 0, j; i < f.name.size(); i = j + 1) { j = f.name.find('.', i); if (j == std::string::npos) j = f.name.size(); mkdir(p.c_str(), 0777); p += "/" + f.name.substr(i, j - i); }
        p += ".lean"; FILE *o = fopen(p.c_str(), "wb"); if (!o || fwrite(s.data(), 1, s.size(), o) != s.size() || fclose(o)) { fprintf(stderr, "folds: cannot write %s\n", p.c_str()); return 1; } done++;
    }
    if (!done) { fprintf(stderr, "folds: no such file in this group\n"); return 1; }
    return 0;
}
#endif
