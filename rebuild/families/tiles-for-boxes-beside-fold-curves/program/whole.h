// whole.h: the check of a tile certificate in whole numbers (unit 2^-80), as far as it fixes the two radii: polynomials in the two scaled parameters with an error term, every product rounded downwards.
#pragma once
#include "tile.h"
struct Wide { u128 lo; i128 hi; };                       // a 256-bit whole number
static inline void add_product(Wide& s, i128 x, i128 y) {
    const bool neg = (x < 0) != (y < 0); const u128 X = x < 0 ? -(u128)x : (u128)x, Y = y < 0 ? -(u128)y : (u128)y; const u64 x0 = (u64)X, x1 = (u64)(X >> 64), y0 = (u64)Y, y1 = (u64)(Y >> 64);
    const u128 p = (u128)x0 * y0, m = (u128)x0 * y1 + (u128)x1 * y0; u128 lo = p + (m << 64); u128 hi = (u128)x1 * y1 + (m >> 64) + (lo < p);
    if (neg) { lo = -lo; hi = ~hi + (lo == 0); }
    s.lo += lo; s.hi = (i128)((u128)s.hi + hi + (s.lo < lo));
}
static inline i128 down80(const Wide& s) { return (i128)(((u128)s.hi << 48) | (s.lo >> 80)); }
static inline i128 up80(Wide s) { const u128 a = ((u128)1 << 80) - 1; s.lo += a; s.hi += s.lo < a; return down80(s); }
static inline i128 mag(i128 x) { return x < 0 ? -x : x; }
// ceil(x y / z), floor(x y / z) for x, y >= 0, z > 0 with a quotient below 2^126
static i128 quotient(i128 x, i128 y, i128 z, bool up) {
    Wide n{0, 0}; add_product(n, x, y); i128 q = 0;
    for (int it = 0; it < 8; it++) {
        const long double v = std::ldexp((long double)n.hi, 128) + (long double)n.lo, t = std::floor(v / (long double)z); if (t == 0) break;
        const i128 d = (i128)t; q += d; add_product(n, -d, z);
    }
    for (int it = 0; it < 64 && n.hi < 0; it++) { q--; const u128 o = n.lo; n.lo += (u128)z; n.hi += n.lo < o; }
    for (int it = 0; it < 64 && (n.hi > 0 || (n.hi == 0 && n.lo >= (u128)z)); it++) { q++; const u128 o = n.lo; n.lo -= (u128)z; n.hi -= n.lo > o; }
    return up && n.lo ? q + 1 : q;
}
static inline i128 up_div(i128 x, i128 y, i128 z) { return quotient(x, y, z, true); }
static inline i128 down_div(i128 x, i128 y, i128 z) { return quotient(x, y, z, false); }

static const int N2 = 6, N3 = 10, N5 = 21;
struct Pairs { int n; uint8_t i[130], j[130], k[130]; };
static Pairs pairs(int np, int nq, int top) {            // products of monomials i < np, j < nq with total degree <= top, sorted by the monomial of the product
    static int deg[N5], b[N5]; int m = 0; for (int d = 0; d < 6; d++) for (int v = 0; v <= d; v++) deg[m] = d, b[m] = v, m++;
    Pairs P; P.n = 0; for (int i = 0; i < np; i++) for (int j = 0; j < nq; j++) { const int d = deg[i] + deg[j]; if (d <= top) { P.i[P.n] = i; P.j[P.n] = j; P.k[P.n] = d * (d + 1) / 2 + b[i] + b[j]; P.n++; } }
    return P;
}
static const Pairs P22 = pairs(6, 6, 2), P33 = pairs(10, 10, 3), P35 = pairs(10, 10, 5), P53 = pairs(21, 10, 5), P55 = pairs(21, 21, 5), L2 = pairs(3, 6, 2), L3 = pairs(3, 10, 3), L5 = pairs(3, 21, 5);
struct Poly { i128 r[N5], i[N5], e; int n; };            // n = 6, 10 or 21 coefficients
static inline i128 one(const Poly& p, int k) { return mag(p.r[k]) + mag(p.i[k]); }
static i128 size_of_degree(const Poly& p, int d) { i128 s = 0; for (int k = d * (d + 1) / 2; k < (d + 1) * (d + 2) / 2; k++) if (k < p.n) s += one(p, k); return s; }
static i128 upper(const Poly& p) { i128 s = p.e; for (int k = 0; k < p.n; k++) s += one(p, k); return s; }
static Poly add(const Poly& p, const Poly& q, int s = 1) { Poly r; r.n = p.n; for (int k = 0; k < p.n; k++) r.r[k] = p.r[k] + s * q.r[k], r.i[k] = p.i[k] + s * q.i[k]; r.e = p.e + q.e; return r; }
static Poly sub(const Poly& p, const Poly& q) { return add(p, q, -1); }
static Poly scaled(int s, const Poly& p) { Poly r = p; for (int k = 0; k < p.n; k++) r.r[k] *= s, r.i[k] *= s; r.e *= s < 0 ? -s : s; return r; }
static Poly turned(const Poly& p) { Poly r = p; for (int k = 0; k < p.n; k++) r.r[k] = -p.i[k], r.i[k] = p.r[k]; return r; }
static Poly plus(Poly p, i128 a, i128 b) { p.r[0] += a; p.i[0] += b; return p; }
static Poly from(i128 a, i128 b, const Poly& p) { return plus(scaled(-1, p), a, b); }
static Poly halved(const Poly& p) { Poly r = p; for (int k = 0; k < p.n; k++) r.r[k] = p.r[k] >> 1, r.i[k] = p.i[k] >> 1; r.e = -((-p.e) >> 1) + p.n; return r; }
static Poly longer(const Poly& p) { Poly r = p; for (int k = p.n; k < N5; k++) r.r[k] = r.i[k] = 0; r.n = N5; return r; }
static Poly shorter(const Poly& p, i128 more) { Poly r; r.n = N2; for (int k = 0; k < N2; k++) r.r[k] = p.r[k], r.i[k] = p.i[k]; r.e = size_of_degree(p, 3) + p.e + more; return r; }
static Poly parameter(i128 c, i128 h, int which, int n) { Poly r; r.n = n; for (int k = 0; k < n; k++) r.r[k] = r.i[k] = 0; r.r[0] = c; r.r[which] = h; r.e = 0; return r; }
static void products_wide(const Pairs& T, const Poly& p, const Poly& q, Poly& r) {
    Wide a[N5], b[N5]; for (int k = 0; k < r.n; k++) a[k] = b[k] = {0, 0};
    for (int t = 0; t < T.n; t++) { const int i = T.i[t], j = T.j[t], k = T.k[t]; add_product(a[k], p.r[i], q.r[j]); add_product(a[k], -p.i[i], q.i[j]); add_product(b[k], p.r[i], q.i[j]); add_product(b[k], p.i[i], q.r[j]); }
    for (int k = 0; k < r.n; k++) r.r[k] = down80(a[k]), r.i[k] = down80(b[k]);
}
// the same for numbers below 2^100, faster: every number is taken apart as high 2^45 + low, so that sums of products need no carries
struct Parts { int64_t rh[N5], rl[N5], ih[N5], il[N5]; };
static inline bool parts(const Poly& p, Parts& o) { u128 all = 0; const int64_t m = ((int64_t)1 << 45) - 1; for (int k = 0; k < p.n; k++) { const i128 r = p.r[k], i = p.i[k]; all |= (u128)(r ^ (r >> 127)) | (u128)(i ^ (i >> 127)); o.rh[k] = (int64_t)(r >> 45); o.rl[k] = (int64_t)r & m; o.ih[k] = (int64_t)(i >> 45); o.il[k] = (int64_t)i & m; } return !(all >> 100); }
static inline i128 joined(i128 hh, i128 hl, i128 ll) { const i128 q = hl >> 35, r = hl - (q << 35); return (hh << 10) + q + (((r << 45) + ll) >> 80); }      // floor((hh 2^90 + hl 2^45 + ll) / 2^80)
static void products(const Pairs& T, const Poly& p, const Poly& q, Poly& r) {
    Parts x, y; if (!parts(p, x) || !parts(q, y)) { products_wide(T, p, q, r); return; }
    i128 A[N5][3], B[N5][3]; for (int k = 0; k < r.n; k++) for (int c = 0; c < 3; c++) A[k][c] = B[k][c] = 0;
    for (int t = 0; t < T.n; t++) {
        const int i = T.i[t], j = T.j[t]; i128 *a = A[T.k[t]], *b = B[T.k[t]]; const int64_t rh = x.rh[i], rl = x.rl[i], ih = x.ih[i], il = x.il[i], sh = y.rh[j], sl = y.rl[j], jh = y.ih[j], jl = y.il[j];
        a[0] += (i128)rh * sh - (i128)ih * jh; a[1] += (i128)rh * sl + (i128)rl * sh - (i128)ih * jl - (i128)il * jh; a[2] += (i128)rl * sl - (i128)il * jl;
        b[0] += (i128)rh * jh + (i128)ih * sh; b[1] += (i128)rh * jl + (i128)rl * jh + (i128)ih * sl + (i128)il * sh; b[2] += (i128)rl * jl + (i128)il * sl;
    }
    for (int k = 0; k < r.n; k++) r.r[k] = joined(A[k][0], A[k][1], A[k][2]), r.i[k] = joined(B[k][0], B[k][1], B[k][2]);
}
static Poly mul(const Poly& p, const Poly& q) {          // lengths (6,6), (10,10) -> 10, (21,10), (21,21)
    Poly r; r.n = p.n; products(p.n == N2 ? P22 : p.n == N3 ? P33 : q.n == N3 ? P53 : P55, p, q, r); Wide e{0, 0}; i128 a[6], b[6]; for (int d = 0; d < 6; d++) a[d] = size_of_degree(p, d), b[d] = size_of_degree(q, d);
    const int top = p.n == N2 ? 2 : p.n == N3 ? 3 : 5; for (int d = 1; d <= top; d++) { i128 s = 0; for (int c = top + 1 - d; c <= top; c++) s += b[c]; add_product(e, a[d], s); }
    add_product(e, upper(p) - p.e, q.e); add_product(e, upper(q) - q.e, p.e); add_product(e, p.e, q.e); r.e = up80(e) + (p.n == N2 ? 12 : p.n == N3 ? 20 : 42); return r;
}
static Poly mul335(const Poly& p, const Poly& q) {       // degree 3 times degree 3, kept to degree 5
    Poly r; r.n = N5; products(P35, p, q, r); Wide e{0, 0}; add_product(e, size_of_degree(p, 3), size_of_degree(q, 3)); add_product(e, upper(p) - p.e, q.e); add_product(e, upper(q) - q.e, p.e); add_product(e, p.e, q.e); r.e = up80(e) + 42; return r;
}
struct Line { i128 r[3], i[3]; };
static Poly mul_line(const Line& l, const Poly& q) {
    Poly p, r; p.n = 3; for (int k = 0; k < 3; k++) p.r[k] = l.r[k], p.i[k] = l.i[k]; r.n = q.n; products(q.n == N2 ? L2 : q.n == N3 ? L3 : L5, p, q, r); const i128 r1 = one(p, 1) + one(p, 2); Wide e{0, 0};
    add_product(e, r1, size_of_degree(q, q.n == N2 ? 2 : q.n == N3 ? 3 : 5)); add_product(e, one(p, 0) + r1, q.e); r.e = up80(e) + (q.n == N2 ? 12 : q.n == N3 ? 20 : 42); return r;
}
static const i128 FOUR80 = (i128)4 << 80;
struct Checked { Poly z[7]; Line Y[7][7]; i128 x2c, x3c, h2, h3, yf[7]; };
static void residual_bounds(Checked& c) {
    const Poly x2 = parameter(c.x2c, c.h2, 1, N3), x3 = parameter(c.x3c, c.h3, 2, N3), &W2 = c.z[0], &W3 = c.z[1]; Poly f[7]; const auto I = [](const Poly& p) { return from(0, ONE80, p); }; const auto mI = [](const Poly& p) { return from(0, -ONE80, p); };
    f[0] = plus(mul(mul(c.z[2], c.z[2]), mul(I(x2), I(W2))), FOUR80, 0); f[1] = plus(mul(mul(c.z[3], c.z[3]), mul(mI(x2), mI(W2))), FOUR80, 0); f[2] = plus(mul(mul(c.z[4], c.z[4]), mul(I(x3), I(W3))), FOUR80, 0);
    f[3] = plus(mul(mul(c.z[5], c.z[5]), mul(mI(x3), mI(W3))), FOUR80, 0); f[4] = plus(mul(mul(c.z[6], c.z[6]), mul(sub(x2, x3), sub(W2, W3))), FOUR80, 0);
    Poly t[5]; for (int k = 0; k < 5; k++) t[k] = mul(mul335(c.z[2 + k], c.z[2 + k]), c.z[2 + k]); const Poly &a = t[0], &b = t[1], &g = t[2], &d = t[3], &e = t[4];
    const Poly A = longer(add(sub(sub(W2, W3), x2), x3)), iB = turned(sub(mul335(x3, W2), mul335(x2, W3))), d0 = halved(sub(A, iB)), d1 = halved(add(A, iB)), N = sub(mul(d1, a), mul(d0, b));
    f[5] = sub(mul(d1, sub(a, g)), mul(d0, sub(b, d))); f[6] = sub(mul(iB, sub(mul(a, d), e)), mul(N, plus(sub(add(a, d), e), -ONE80, 0)));
    for (int i = 0; i < 7; i++) {
        const Line* r = c.Y[i]; const Poly s = add(add(mul_line(r[0], f[0]), mul_line(r[1], f[1])), add(add(mul_line(r[2], f[2]), mul_line(r[3], f[3])), mul_line(r[4], f[4])));
        c.yf[i] = upper(add(longer(s), add(mul_line(r[5], f[5]), mul_line(r[6], f[6]))));
    }
}
static void jacobian2(const Poly z[7], const Poly& x2, const Poly& x3, Poly J[7][7]) {
    const Poly &W2 = z[0], &W3 = z[1], &v02 = z[2], &v12 = z[3], &v03 = z[4], &v13 = z[5], &v23 = z[6]; const Poly Ix2 = from(0, ONE80, x2), mIx2 = from(0, -ONE80, x2), Ix3 = from(0, ONE80, x3), mIx3 = from(0, -ONE80, x3), x23 = sub(x2, x3);
    const Poly L02 = mul(Ix2, from(0, ONE80, W2)), L12 = mul(mIx2, from(0, -ONE80, W2)), L03 = mul(Ix3, from(0, ONE80, W3)), L13 = mul(mIx3, from(0, -ONE80, W3)), L23 = mul(x23, sub(W2, W3));
    const Poly v02_2 = mul(v02, v02), v12_2 = mul(v12, v12), v03_2 = mul(v03, v03), v13_2 = mul(v13, v13), v23_2 = mul(v23, v23), a = mul(v02_2, v02), b = mul(v12_2, v12), c = mul(v03_2, v03), d = mul(v13_2, v13), e = mul(v23_2, v23);
    const Poly A = add(sub(sub(W2, W3), x2), x3), iB = turned(sub(mul(x3, W2), mul(x2, W3))), d0 = halved(sub(A, iB)), d1 = halved(add(A, iB)), N = sub(mul(d1, a), mul(d0, b)), S = plus(sub(add(a, d), e), -ONE80, 0);
    const Poly dd02 = halved(from(ONE80, 0, turned(x3))), dd03 = halved(plus(turned(x2), -ONE80, 0)), dd12 = halved(plus(turned(x3), ONE80, 0)), dd13 = halved(from(-ONE80, 0, turned(x2))), dd102 = turned(x3), dd103 = scaled(-1, turned(x2));
    const Poly dN2 = sub(mul(dd12, a), mul(dd02, b)), dN3 = sub(mul(dd13, a), mul(dd03, b)), adme = sub(mul(a, d), e), t02 = scaled(3, v02_2), t12 = scaled(3, v12_2), t03 = scaled(3, v03_2), t13 = scaled(3, v13_2), t23 = scaled(3, v23_2), j40 = mul(v23_2, x23);
    J[0][0] = scaled(-1, mul(v02_2, Ix2)); J[0][2] = mul(scaled(2, v02), L02); J[1][0] = scaled(-1, mul(v12_2, mIx2)); J[1][3] = mul(scaled(2, v12), L12); J[2][1] = scaled(-1, mul(v03_2, Ix3)); J[2][4] = mul(scaled(2, v03), L03);
    J[3][1] = scaled(-1, mul(v13_2, mIx3)); J[3][5] = mul(scaled(2, v13), L13); J[4][0] = j40; J[4][1] = scaled(-1, j40); J[4][6] = mul(scaled(2, v23), L23);
    J[5][0] = sub(mul(dd12, sub(a, c)), mul(dd02, sub(b, d))); J[5][1] = sub(mul(dd13, sub(a, c)), mul(dd03, sub(b, d))); J[5][2] = mul(d1, t02); J[5][3] = scaled(-1, mul(d0, t12)); J[5][4] = scaled(-1, mul(d1, t03)); J[5][5] = mul(d0, t13);
    J[6][0] = sub(mul(dd102, adme), mul(dN2, S)); J[6][1] = sub(mul(dd103, adme), mul(dN3, S)); J[6][2] = mul(sub(sub(mul(iB, d), mul(d1, S)), N), t02); J[6][3] = mul(mul(d0, S), t12); J[6][5] = mul(sub(mul(iB, a), N), t13); J[6][6] = mul(sub(N, iB), t23);
}
static i128 tube(const Checked& c, const i128 sc[7], int mult) { i128 al = 0; for (int i = 0; i < 7; i++) al = std::max(al, up_div(c.yf[i], ONE80, sc[i])); return std::max(al * mult / 10 + ((i128)1 << 24), (i128)1 << 28); }
// rows of the contraction number for the tube of this multiplier; M = the matrix behind them as doubles
static void contraction(const Checked& c, const i128 sc[7], i128 rT, i128 rho[7], double M[7][7]) {
    static const int NR[7] = {5, 5, 3, 3, 2, 3, 2}, ROW[7][5] = {{0, 1, 4, 5, 6}, {2, 3, 4, 5, 6}, {0, 5, 6}, {1, 5, 6}, {2, 5}, {3, 5, 6}, {4, 6}};
    Poly u[7], J[7][7]; for (int i = 0; i < 7; i++) u[i] = shorter(c.z[i], down_div(rT, sc[i], ONE80)); jacobian2(u, parameter(c.x2c, c.h2, 1, N2), parameter(c.x3c, c.h3, 2, N2), J);
    for (int i = 0; i < 7; i++) { rho[i] = 0; for (int k = 0; k < 7; k++) { Poly s = mul_line(c.Y[i][ROW[k][0]], J[ROW[k][0]][k]); for (int m = 1; m < NR[k]; m++) s = add(s, mul_line(c.Y[i][ROW[k][m]], J[ROW[k][m]][k])); if (k == i) s = from(ONE80, 0, s); const i128 u = upper(s); M[i][k] = std::ldexp((double)u, -80) + 1e-18; rho[i] += up_div(u, sc[k], sc[i]); } }
}
// one multiplier: 0 = passes (radii set), 1 = the contraction is too weak, 2 = one of the inequalities fails
static int attempt(const Checked& c, const i128 sc[7], int mult, i128& rC, i128& rT, double M[7][7]) {
    const i128 t = tube(c, sc, mult); i128 rho[7]; contraction(c, sc, t, rho, M); for (int i = 0; i < 7; i++) if (100 * rho[i] >= 60 * ONE80) return 1;
    i128 need = (i128)1 << 22; for (int i = 0; i < 7; i++) { const i128 lo = up_div(c.yf[i] + 2, ONE80, ONE80 - rho[i]) + 4; need = std::max(need, up_div(lo + 2, ONE80, sc[i])); }
    const i128 r = std::max(need + need / 20 + 64, (i128)1 << 24);
    for (int i = 0; i < 7; i++) {
        const i128 T = down_div(t, sc[i], ONE80), L = down_div(r, sc[i], ONE80), U = up_div(r, sc[i], ONE80);
        if (!(10 < T && 0 < L && 100 * U < 70 * T && 100 * (c.yf[i] + up_div(rho[i], T, ONE80)) < 85 * T && c.yf[i] + up_div(rho[i], L, ONE80) < L)) return 2;
    }
    rC = r; rT = t; return 0;
}
// the largest multiplier of the list that passes, going upwards until the first one that does not; begins behind entry "from0" that passed already; -1 = the first one fails (M = its matrix)
static int radii(const Checked& c, const i128 sc[7], const int* mults, int from0, int n, i128& rC, i128& rT, double M[7][7]) { int best = from0 - 1; double N[7][7]; for (int k = from0; k < n; k++) { if (attempt(c, sc, mults[k], rC, rT, k ? N : M)) break; best = k; } return best; }
